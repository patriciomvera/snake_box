import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s37877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 15033761888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 680003) (lf 9297978767246163886132) (lf 680003) (lf 680003)) (node (lf 15101272273) (lf 9076626821371245559816) (lf 15101272273) (lf 15101272273))) (node (node (lf 1188989884648439812) (lf 3539285) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1130481581190922252) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 8560027923010472411158) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026924173) (lf 11677319203) (lf 14026924173) (lf 14026924173)) (node (lf 134702859460773) (lf 6641602572536254922782) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368595) (lf 891797948437413910) (lf 14564368595) (lf 14564368595)) (node (lf 7986896979) (lf 7969930297422576746566) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551422750854) (lf 954862087988478004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 1008916278968844360) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 1130522267014070342) (lf 1007709) (lf 1007709)) (lf 1040507))) (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 8265096213702441074752) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 7674512144379207122956) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 139654889193596) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480269) (lf 1130522263121756172) (lf 15906480269) (lf 15906480269)) (node (lf 13429720636300764741676) (lf 9076545771971115532324) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 7527091324072197799966) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003799) (lf 936838892849070116) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 9076843033735778336848) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 1144026466477916236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 7379481350381815316524) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1130531063778312272) (lf 2056395) (lf 2056395)) (lf 14093884496544365527102))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962452104) (lf 117659824472116) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 129752774959212) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 6051207674188580175886) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3309935) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 7527046286976412385308) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130494775464869902) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 9002947946860493013028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626117) (lf 17046683683) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 9298122870339612098590) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1130512369261789222) (lf 135804653068487) (lf 135804653068487)) (lf 7986667575)) (node (node (lf 123158188507292) (lf 109961632350236) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091053) (lf 9298059827641410191404) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1130538760896692312) (lf 16980353237) (lf 16980353237)) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 116561118134336) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 1130512367248523272) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 8560181040999756775438) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789794827) (lf 3383707) (lf 43432789794827) (lf 43432789794827)) (node (lf 93089501971846011145191444) (lf 7822338307344378200092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151123) (lf 1130493676355878932) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 9076861025044543668262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 100066833752118) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 963865989043896366) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401673) (lf 1130512370469748792) (lf 5973401673) (lf 5973401673)) (lf 9372058511608756486326)) (node (node (lf 99517413531813) (lf 10603839518) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 8264961095818015064110) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1130538762238869612) (lf 15101321431) (lf 15101321431)) (lf 3227913)))) (node (node (node (node (lf 548869) (lf 3490077) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 98967589650476) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369674953) (lf 8265006136212335362102) (lf 15369674953) (lf 15369674953)) (node (lf 876645) (lf 8707754990291166740488) (lf 876645) (lf 876645))) (node (node (lf 13490004103) (lf 3490135) (lf 13490004103) (lf 13490004103)) (node (lf 3154436111) (lf 15033172046) (lf 3154436111) (lf 3154436111)) (node (lf 12249124504285802504266) (lf 1130485979237498892) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1925227) (lf 9076626829067826954262) (lf 1925227) (lf 1925227))) (node (node (lf 1155209) (lf 12080930868) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424759956) (lf 774706002561171486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449557) (lf 1044920335768289302) (lf 16443449557) (lf 16443449557)) (node (lf 16577880275) (lf 9002947965552190685254) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 1135007172595253302) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 1135019267558703180) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1130533262130511942) (lf 1827037) (lf 1827037)) (lf 2056427))) (node (node (node (lf 729663413244969092) (lf 3309863) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 101716168335497) (lf 11677581358) (lf 101716168335497) (lf 101716168335497)) (node (lf 98530627489893313900199942) (lf 9371909865326282195008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1089999768121016482) (lf 7674584201973245181964) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 24740957888523) (lf 3309923) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 7526983236581629083676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806791) (lf 1130533258238197772) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639757) (lf 8560118002699601379364) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 639043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 864777995108745246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1044925283906158628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664330421) (lf 9076843038133824847960) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095703) (lf 138546787237955) (lf 12819095703) (lf 12819095703)) (node (lf 4094074925) (lf 810742496161595436) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130534362313244752) (lf 6510321749) (lf 6510321749)) (lf 2089213))) (node (node (node (lf 1220741) (lf 3359035) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 1130481580922486792) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 7674584203072756809742) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 3424633) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 6641611578635998052380) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060552) (lf 936833944174329870) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438291535) (lf 8781623046772594769956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 810733704834072708) (lf 774708756574732316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 810742502201393196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 1130522264866586662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310421719)) (node (node (lf 352291) (lf 117658213859356) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 9371864818334892130348) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 1130534363923857512) (lf 16980353181) (lf 16980353181)) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 139650862661696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 1130522262853320712) (lf 14564335817) (lf 14564335817)) (node (lf 15638257831) (lf 8781623034677966864398) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 9298113862040845713436) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 936833944576983060) (lf 14295916691) (lf 14295916691)) (node (lf 16040960209) (lf 7969930289725995352120) (lf 16040960209) (lf 16040960209))) (node (node (lf 100615985488019) (lf 810742501865848876) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717040857256) (lf 819754099502661684) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288969) (lf 1044936279022436408) (lf 6510288969) (lf 6510288969)) (lf 7986815065)) (node (node (lf 125906229469349) (lf 138549069316126) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 900815588220796974) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 1130538762373087342) (lf 17114587295) (lf 17114587295)) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3440927) (lf 286739) (lf 286739)) (node (lf 127004935774343) (lf 112161729380396) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295867525) (lf 9371954895824997842998) (lf 14295867525) (lf 14295867525)) (node (lf 843811) (lf 8707800026287440527368) (lf 843811) (lf 843811))) (node (node (lf 900812293645844612) (lf 3490139) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049810447) (lf 123159530176596) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906480331) (lf 1130494775330652172) (lf 15906480331) (lf 15906480331)) (node (lf 16040943819) (lf 8781587010278994346006) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358739894408) (lf 12214362166) (lf 114358739894408) (lf 114358739894408)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 1130534358420930582) (lf 14832803989) (lf 14832803989)) (node (lf 8389566579) (lf 8781623065464292442182) (lf 8389566579) (lf 8389566579))) (node (node (lf 1286173) (lf 1144019869408149568) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 138549740404814) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (lf 114852565098911132447113276))) (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 138550143057966) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 1008922871206674510) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 7674737324360576057356) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652997285959254020) (lf 3309929) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167130062766124) (lf 783718704608559132) (lf 167130062766124) (lf 167130062766124)) (node (lf 61028197556239) (lf 1130537656284774412) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906676909) (lf 8707755005684329529380) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505339063) (lf 7896107270340352737310) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653084887) (lf 1071946881670430756) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041812513849524) (lf 9076897090125446414440) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12953313437) (lf 1135030262339436640) (lf 12953313437) (lf 12953313437)) (node (lf 8389107757) (lf 9371765739143089799212) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1130538760359821392) (lf 8389369941) (lf 8389369941)) (lf 2089153))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 116560447045686) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 1130485978969063432) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 8781388847497343172622) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 31339638579237) (lf 9297942725255005323292) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 1130531059349127182) (lf 15101206733) (lf 15101206733)) (node (lf 13503516619794991923246) (lf 9003056033251550101540) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230220957683957892) (lf 1008895937332641822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 94569274916908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1130533259983028262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310323383)) (node (node (lf 1400995) (lf 11275583518) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 1144008871808450604) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 1130538761970434152) (lf 6510338127) (lf 6510338127)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 117661166649416) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270217) (lf 1130533257969762312) (lf 14564270217) (lf 14564270217)) (node (lf 16577781959) (lf 8560027921910960783380) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 774711505488019486) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 1062934734143586324) (lf 1744981) (lf 1744981)) (node (lf 1941737) (lf 9076734934150581715000) (lf 1941737) (lf 1941737))) (node (node (lf 118208171532423) (lf 1135001675037114412) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 1135006073419169844) (lf 499739) (lf 499739)) (node (lf 123709622493385) (lf 1071957876786708536) (lf 123709622493385) (lf 123709622493385)) (lf 7852597305)) (node (node (lf 6641602578041397330052) (lf 12080971828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575929) (lf 918829986730311726) (lf 4362575929) (lf 4362575929)) (node (lf 1585320401457348696) (lf 7674485120582419595272) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 123156845821996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125358017413252) (lf 963875879145553984) (lf 125358017413252) (lf 125358017413252)) (node (lf 1990885) (lf 8781623031379431981064) (lf 1990885) (lf 1990885))) (node (node (lf 5033287691) (lf 3408225) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971431) (lf 138552827412566) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432077) (lf 1130512367516958732) (lf 14027432077) (lf 14027432077)) (node (lf 68726792478797) (lf 7674593222366639472676) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5570207763) (lf 13422362659) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 8264925058224903012382) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 1130494776941264932) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 8781623070961850581072) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861581) (lf 1144024267454660680) (lf 12684861581) (lf 12684861581)) (node (lf 2056363) (lf 1135030262674980960) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 972891879123910736) (lf 1826971) (lf 1826971)) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468516) (lf 109963242962996) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117661167575174) (lf 9298122900026426048596) (lf 117661167575174) (lf 117661167575174)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121271134789636) (lf 3162479) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1466419) (lf 963862689703706652) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1130485979371716622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 7969930278730879074340) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981059645083369476) (lf 15033172035) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 9371864810638310735902) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1107975678689460260) (lf 135804250415255) (lf 135804250415255)) (lf 8523800691)) (node (node (lf 15101075615) (lf 95667980976156) (lf 15101075615) (lf 15101075615)) (node (lf 12685058221) (lf 9298023798844391161900) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1130533263338471512) (lf 8389369885) (lf 8389369885)) (lf 1843393))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 3020251173) (lf 139650191573046) (lf 3020251173) (lf 3020251173)) (node (lf 14564270279) (lf 1130494775062216712) (lf 14564270279) (lf 14564270279)) (node (lf 7449927751) (lf 7969741115451901263886) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 9297978754052024352796) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843409) (lf 1098963530759962638) (lf 1843409) (lf 1843409)) (node (lf 16040943791) (lf 7674737338654227218470) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371475) (lf 95668787241006) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543159) (lf 819750800967778350) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 1130537658029604902) (lf 48934106603593) (lf 48934106603593)) (lf 1144050111280365750)) (node (node (lf 55528894341157) (lf 100066161770526) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 7084369475098456277038) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 1130537662727225452) (lf 6376054815) (lf 6376054815)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 13690847308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 1130537656016338952) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 6789140491931134230550) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 1376323) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 918826693564137502) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262711230546) (lf 738675561106538518) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 130857723298000) (lf 9003056044246666379320) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 963857191810515078) (lf 95668451000366) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007679) (lf 1008911880922333248) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 1130538758749208632) (lf 123159866687688) (lf 123159866687688)) (lf 1693418338862694456)) (node (node (lf 1368103) (lf 13691584588) (lf 1368103) (lf 1368103)) (node (lf 1581245) (lf 1144009971320078382) (lf 1581245) (lf 1581245)) (node (lf 15101321433) (lf 7969732104954111623176) (lf 15101321433) (lf 15101321433)) (lf 3293461))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 16912810108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295867593) (lf 8265006135112823734324) (lf 14295867593) (lf 14295867593)) (node (lf 1843417) (lf 7674737322161552801800) (lf 1843417) (lf 1843417))) (node (node (lf 145140366778374) (lf 3359063) (lf 145140366778374) (lf 145140366778374)) (node (lf 3154468903) (lf 139651667968076) (lf 3154468903) (lf 3154468903)) (node (lf 128656552321162) (lf 698139315498287116) (lf 128656552321162) (lf 128656552321162)) (node (lf 15638241449) (lf 7305739397988488773654) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171593) (lf 11678277678) (lf 1171593) (lf 1171593)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416787) (lf 1130512368188047382) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 8560226107782356140102) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 963869287243235380) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 1135017068535447624) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 1044943975603830854) (lf 778323) (lf 778323)) (lf 2072827))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 101716168335525) (lf 105564793733166) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435608825863) (lf 9298113881832055013440) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990891) (lf 6789077436038792790028) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 756691609286066204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 1044920335097200652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484331) (lf 7305739405685070168100) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 819741998834958366) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1130517866685792292) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 8781713142954398154832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399822) (lf 116553870327875) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1062963871671484496) (lf 1663131) (lf 1663131)) (lf 115457101795695841518534718))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 698134917183275016) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 6125057700878335901710) (lf 1941733) (lf 1941733))) (node (node (lf 112710479093899) (lf 3342703) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 1513254010252525640) (lf 1130504671069667342) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1957999) (lf 9076734923155465437220) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 17046986878) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 9371909846634584522782) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 936839992360697894) (lf 122609976533143) (lf 122609976533143)) (lf 65428660084791)) (node (node (lf 1335331) (lf 112160655638556) (lf 1335331) (lf 1335331)) (node (lf 16980091037) (lf 9371846803936382615596) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 1062977065811017832) (lf 14832803997) (lf 14832803997)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (node (lf 4094009357) (lf 117660629778496) (lf 4094009357) (lf 4094009357)) (node (lf 128107668906183) (lf 936833943771676680) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 7969930266636251168782) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 3408255) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337380) (lf 954848888547295260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102158438002440724053245970) (lf 1130494775867523092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144045712696983726) (lf 7674737348549831868472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256632915856606773254) (lf 138549740724348) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288703145) (lf 1008901985317683246) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287332425) (lf 936849887965347896) (lf 53332287332425) (lf 53332287332425)) (lf 7986913385)) (node (node (lf 95119098552453) (lf 116558836432926) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 9371765740242601426990) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 1099009161364930670) (lf 17114603743) (lf 17114603743)) (lf 3260681)))) (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 100067101294636) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295834757) (lf 9371810780636921724982) (lf 14295834757) (lf 14295834757)) (node (lf 942181) (lf 8781541966586139164680) (lf 942181) (lf 942181))) (node (node (lf 11342520453) (lf 3359067) (lf 11342520453) (lf 11342520453)) (node (lf 7449468967) (lf 16912449614) (lf 7449468967) (lf 7449468967)) (node (lf 12249052440094493458444) (lf 738675560435449868) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449976939) (lf 7969885235038023893014) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026907785) (lf 12080144436) (lf 14026907785) (lf 14026907785)) (node (lf 9002839869819446395028) (lf 7895981169550786134046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368533) (lf 1130531059885998102) (lf 14564368533) (lf 14564368533)) (node (lf 16577880243) (lf 9076734941847163109446) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 1144014371850010678) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 1144026466813460556) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1071965573368102982) (lf 1810643) (lf 1810643)) (lf 2072701))) (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 116559910174766) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 963880277192065096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 3178857) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 711654508266242076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523106831) (lf 1071941932861472780) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 7674737337554715590692) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 14227767331) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 7822284265248361283614) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 1130531060825522212) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 9076861052532334362712) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105014031999119) (lf 1135024764781297750) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 8264952087519248678956) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1098992668690514000) (lf 6510321741) (lf 6510321741)) (lf 17114833121))) (node (node (node (lf 1351813) (lf 3391803) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 109963377180726) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 698139315229851656) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876133) (lf 7969732108252646506510) (lf 1876133) (lf 1876133))) (node (node (lf 13758472325) (lf 3449251) (lf 13758472325) (lf 13758472325)) (node (lf 16308920467) (lf 7379481341585722294300) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 1130517865209397262) (lf 14027432137) (lf 14027432137)) (node (lf 69826438291503) (lf 9002983975657512042532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954848892909928580) (lf 819744752982736926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 864785697729937452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1044926383417786406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310421687)) (node (node (lf 417827) (lf 123155772080156) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 954857684640317484) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976408625308) (lf 1099005862830047336) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3293515) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 112163608428616) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 1044920334828765192) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 9076861011850404134926) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593105863866925062) (lf 3539327) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740181) (lf 9371900838335818137628) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1130522263658627092) (lf 16309215443) (lf 16309215443)) (node (lf 1958121) (lf 8560226100085774745656) (lf 1958121) (lf 1958121))) (node (node (lf 118208171532435) (lf 810742495423397932) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897448) (lf 900818892795478068) (lf 105565532897448) (lf 105565532897448)) (node (lf 123709622509781) (lf 1130531062167699512) (lf 123709622509781) (lf 123709622509781)) (lf 7986815033)) (node (node (lf 125905424130181) (lf 139648580960286) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588483047582) (lf 7896107279136445759534) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843297) (lf 1130538762775740532) (lf 1843297) (lf 1843297)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 11543363628) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369609349) (lf 7896107289032050409536) (lf 15369609349) (lf 15369609349)) (node (lf 106994141370981130044981282) (lf 8781587002582412951560) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3539291) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 138552693194836) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980237) (lf 828747552983023628) (lf 13758980237) (lf 13758980237)) (node (lf 16040943787) (lf 9076861016248450646038) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 6641611579735509680158) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416725) (lf 1130537656955863062) (lf 16443416725) (lf 16443416725)) (node (lf 68727329415221) (lf 9076861042636729712710) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478164998020038606868) (lf 109962102161480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 139649252048974) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1107994370387132486) (lf 1827027) (lf 1827027)) (lf 16980549869))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 139649654702126) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 1008923970718318670) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 7969885229540465754124) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797112474035109892) (lf 3342697) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 20401471532) (lf 810740302372831260) (lf 20401471532) (lf 20401471532)) (node (lf 61028197523471) (lf 1107970729880502284) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484301) (lf 8781541981979301953572) (lf 16980484301) (lf 16980484301))) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 9298059819944828796958) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1130534359360454692) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 9076870070726705397868) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15100797085) (lf 86871887822876) (lf 15100797085) (lf 15100797085)) (node (lf 8389107741) (lf 864785691690139692) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1044953871208480856) (lf 6241820701) (lf 6241820701)) (lf 17114603713))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 117659958689846) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 738675560167014408) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 9002749776382260445198) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579221) (lf 810733700068573212) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712333) (lf 1062934733740933134) (lf 1712333) (lf 1712333)) (node (lf 13503584176538449985582) (lf 9076843009546522525732) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 954862087519248516) (lf 1134996726899245086) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 963864889532268588) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1071947981182058534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310192311)) (node (node (lf 1466531) (lf 94568603549726) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 8265096202707324796972) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1071986464089030764) (lf 8523620447) (lf 8523620447)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 3457359) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 1071941932593037320) (lf 15638012041) (lf 15638012041)) (node (lf 16577781927) (lf 7674737328758622568468) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 10940039198) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 783718704742776862) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158293) (lf 1130533258775068692) (lf 64327135158293) (lf 64327135158293)) (node (lf 15906709713) (lf 8560262128882793775160) (lf 15906709713) (lf 15906709713))) (node (node (lf 118209782210711) (lf 864786796906020910) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007677) (lf 1144013272673927220) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638600) (lf 1130534360702631992) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 7852466233)) (node (node (lf 8412490009117514285188) (lf 12215189558) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9298077843139431333934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 7969669054559328321544) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 138550008840236) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125358554284164) (lf 1135012667535769664) (lf 125358554284164) (lf 125358554284164)) (node (lf 1876131) (lf 9076861008551869251592) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 139652339056726) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 936833944040112140) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 7969741127546529169444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422740499) (lf 13423108168) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508503) (lf 9297942726354516951070) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 1130504672546062372) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329300533) (lf 9002983999846767853648) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 121506572181645) (lf 112155421147203) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 1144037461929738336) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 972891876976427088) (lf 1728715) (lf 1728715)) (lf 14093884496544902529118))) (node (node (node (lf 10000343173) (lf 3195187) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 112162266251316) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 126457260597382) (lf 9371954912317672259668) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443580645) (lf 8560262104693537964044) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246859) (lf 3211631) (lf 10537246859) (lf 10537246859)) (node (lf 3691421747) (lf 1008898685977493532) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 738675560569667598) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 8560226089090658467876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 16912449571) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 1008893184392675358) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1130538757407031332) (lf 135804116164807) (lf 135804116164807)) (lf 8523800679)) (node (node (lf 1581213) (lf 98966515908636) (lf 1581213) (lf 1581213)) (node (lf 12685058205) (lf 7527172396562072010796) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 1071975468972752984) (lf 15101305045) (lf 15101305045)) (lf 139654889996480))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 3020251149) (lf 109964048269376) (lf 3020251149) (lf 3020251149)) (node (lf 15638012103) (lf 828747552714588168) (lf 15638012103) (lf 15638012103)) (node (lf 7449927719) (lf 7674674275065304383502) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 9371765730346996776988) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1107970730014720014) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 7969885243834116915238) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 98967321215011) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543157) (lf 900815594260594734) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 1107976778201088038) (lf 5973401685) (lf 5973401685)) (lf 1144050111280234678)) (node (node (lf 10773132750418740527108) (lf 105563719991326) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 8523604047) (lf 1108015258624950299) (lf 8523604047) (lf 8523604047)) (lf 3383707))) (node (node (node (lf 145136138895364) (lf 3342675) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062952877763674252) (lf 116561923440716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302231115) (lf 1107970729612066824) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059760200) (lf 7305649325995941199894) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206178758790) (lf 11543085091) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 92369580572702) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672429731860) (lf 747682760361295894) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1990771) (lf 9076843020541638803512) (lf 1990771) (lf 1990771))) (node (node (lf 963870386419851410) (lf 1008901984982138926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 1135012670488936512) (lf 417835) (lf 417835)) (node (lf 123159866671304) (lf 936857584546742342) (lf 123159866671304) (lf 123159866671304)) (lf 1693418338057388088)) (node (node (lf 30239724199943) (lf 1376334) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581241) (lf 8265096203806836424750) (lf 1581241) (lf 1581241)) (node (lf 1843423) (lf 7305658325498614562824) (lf 1843423) (lf 1843423)) (lf 3326229))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 17047027838) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369609417) (lf 1144013269854961716) (lf 15369609417) (lf 15369609417)) (node (lf 1843409) (lf 7969885227341442498568) (lf 1843409) (lf 1843409))) (node (node (lf 145140366778372) (lf 3408215) (lf 145140366778372) (lf 145140366778372)) (node (lf 3154468879) (lf 14227767374) (lf 3154468879) (lf 3154468879)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 7674674279463350894614) (lf 15638012073) (lf 15638012073))) (node (node (lf 14026924169) (lf 11677491246) (lf 14026924169) (lf 14026924169)) (node (lf 6936804533563976614036) (lf 7379472335485979164702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 936833944711200790) (lf 14295916693) (lf 14295916693)) (node (lf 16443662547) (lf 8707800060372300988486) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 100060793167926) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 1144024267790205000) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 1130531063107223622) (lf 778267) (lf 778267)) (lf 2089211))) (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 109962840309806) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687948871) (lf 9371900858127027437632) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 6789140486433576091660) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 6420178592157042720796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523139655) (lf 1130531059214909452) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726093) (lf 7674674287159932289060) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 639011) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 8264961087021922041886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 972867689868099620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461525) (lf 9076861048134287851600) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 117658683621454) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 783720898397323308) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 1130533262801600592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114783983))) (node (node (node (lf 1155205) (lf 3408183) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 1130480481410842632) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 6789140487533087719438) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791076940) (lf 891797947900542990) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 69826438324303) (lf 8560262117887677497380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136348821) (lf 17046683715) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 9372080983420424912926) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 1130517866820010022) (lf 135804653068439) (lf 135804653068439)) (lf 69826975162455)) (node (node (lf 303139) (lf 10469621788) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130533264412213352) (lf 16980353229) (lf 16980353229)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 123158187999296) (lf 7315234829) (lf 7315234829)) (node (lf 119310502125705) (lf 1130517864806744072) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 8560226076996030562318) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794823) (lf 3441023) (lf 43432789794823) (lf 43432789794823)) (node (lf 93091568025198314593337364) (lf 963856087936253980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130504671472320532) (lf 14430150867) (lf 14430150867)) (node (lf 16040960233) (lf 7969885253729721565240) (lf 16040960233) (lf 16040960233))) (node (node (lf 10256777031044682629126) (lf 139649252352126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864792845495992488) (lf 1135002774884286510) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288981) (lf 1130517868027969592) (lf 6510288981) (lf 6510288981)) (lf 7986913369)) (node (node (lf 125905692598437) (lf 117658348077086) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 7379562416274619760686) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 1130537662861443182) (lf 17114587351) (lf 17114587351)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3359007) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 105564659515436) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369576581) (lf 1008906378532208694) (lf 15369576581) (lf 15369576581)) (node (lf 876647) (lf 7969930263337716285448) (lf 876647) (lf 876647))) (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 7449468943) (lf 17046683726) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947084) (lf 1130493675819008012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 7969930271034297679894) (lf 7449960523) (lf 7449960523))) (node (node (lf 1712269) (lf 12214255651) (lf 1712269) (lf 1712269)) (node (lf 9002857884217955877012) (lf 8264916051025648255006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1062934734277804054) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 8560262136579375169606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 105564055650368) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 117659019165774) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1130534361642156102) (lf 1810635) (lf 1810635)) (lf 14020088513050675216444))) (node (node (node (lf 872488965) (lf 3244331) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 117659421818926) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 9298122893429356281928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 8560027917512914272268) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932933) (lf 3211625) (lf 42333143932933) (lf 42333143932933)) (node (lf 8781505959233624260750) (lf 9297870667660967264284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784527) (lf 1130534357749841932) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 7969885242734605287460) (lf 16980484325) (lf 16980484325))) (node (node (lf 29139004465171) (lf 14228414548) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091751) (lf 7896071241543333707806) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1062939682415673380) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980628) (lf 9076897081329353392216) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140077751713934) (lf 1135024762163740739) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130537660848177232) (lf 8389402717) (lf 8389402717)) (lf 17114833089))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 112162400469046) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1130484879457419272) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455))) (node (node (lf 11611119757) (lf 3539321) (lf 11611119757) (lf 11611119757)) (node (lf 8929043885775664726162) (lf 783712102304301084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 972862741193359374) (lf 14027432137) (lf 14027432137)) (node (lf 69826438094895) (lf 9076770951952484466724) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519248530) (lf 864780749256523806) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 900814494748966956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1130531060959739942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805995245751)) (node (node (lf 1351843) (lf 138548935098396) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 963864884029276204) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 1130537662458789992) (lf 1826911) (lf 1826911)) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 13422411848) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399305) (lf 1130531058946473992) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 7305649324896429572116) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961593105864873598986) (lf 1335363) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 99517816152213) (lf 9298122869240100470812) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1044920335634071572) (lf 14430134419) (lf 14430134419)) (node (lf 16040927441) (lf 8707800052675719594040) (lf 16040927441) (lf 16040927441))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532881064) (lf 918833291304992820) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311441764553) (lf 1062950677531951160) (lf 119311441764553) (lf 119311441764553)) (lf 7986683961)) (node (node (lf 99517413499013) (lf 11544100908) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9298059828740921819182) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 7969624018563054534664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358554317000) (lf 8265042170506912530496) (lf 125358554317000) (lf 125358554317000)) (node (lf 1892581) (lf 8560262102494514708488) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 139652204838996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832771277) (lf 1130504670935449612) (lf 14832771277) (lf 14832771277)) (node (lf 9224444023324234301610) (lf 6789149506826970382372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508531) (lf 6715398556030482104350) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 1130538756467507222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 8560262142076933308496) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478164998020038606860) (lf 963880282359513160) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 1008923975550238806) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (lf 16980549821))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 100067638165556) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 1135024762163740750) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 8707754992490189996044) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3195245) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 20401618990) (lf 900812294920405020) (lf 20401618990) (lf 20401618990)) (node (lf 100949364644900102929465414) (lf 1130538755796418572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 9002902910864219226148) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836931262867980292) (lf 15033172003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 7822338308443889827870) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1098968479434702884) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041811574325428) (lf 9076897092324469669996) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1581215) (lf 11275567132) (lf 1581215) (lf 1581215)) (node (lf 12953559221) (lf 7896071249239915102252) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 1130531064315183192) (lf 8389369933) (lf 8389369933)) (lf 2072801))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 123157516910646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1130493675550572552) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 9076536752677232869390) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 9297969746852769595420) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 1071941932995690510) (lf 15101206729) (lf 15101206729)) (node (lf 13503584176538181550126) (lf 9076861023945032040484) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1008900885806055468) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (lf 135805189939383)) (node (node (lf 1351717) (lf 95668115193886) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 9371900847131911159852) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1130534364192292972) (lf 6510338079) (lf 6510338079)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 138551887888456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906121) (lf 1130534357481406472) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 9076861015148939018260) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 10603749406) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447573) (lf 864783498035593246) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 1130534358286712852) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941713) (lf 9002983986652628320312) (lf 1941713) (lf 1941713))) (node (node (lf 118209782145159) (lf 900815587817930787) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 900819992307105846) (lf 516147) (lf 516147)) (node (lf 123159866687700) (lf 1098979474550980664) (lf 123159866687700) (lf 123159866687700)) (lf 7047159865)) (node (node (lf 8412526037914533249156) (lf 12886278208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581247) (lf 9371864819434403758126) (lf 1581247) (lf 1581247)) (node (lf 1585320401457315920) (lf 7305649318299359805448) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195157)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 139649520484396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358554316932) (lf 1144019866924728384) (lf 125358554316932) (lf 125358554316932)) (node (lf 1925351) (lf 6051171644292049518604) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 131404458746023) (lf 138553498501216) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906611405) (lf 1130517865075179532) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429645) (lf 8560036937906308562980) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5570224147) (lf 13422362691) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 9371729702649489375262) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 891802896575283236) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 9076770976141740277840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414155484147122316) (lf 1008918477656555596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 1144052855092527228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1130522267685158992) (lf 2056403) (lf 2056403)) (lf 14093884496544902529086))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 12080234548) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789254) (lf 9371954913417183887446) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908965) (lf 8707836057283482812428) (lf 1908965) (lf 1908965))) (node (node (lf 11610988683) (lf 3244399) (lf 11610988683) (lf 11610988683)) (node (lf 3557187603) (lf 1134999475544096796) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412365) (lf 1130493675953225742) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 8707800041680603316260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 1134993975838097438) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1130504672680280102) (lf 118211661586583) (lf 118211661586583)) (lf 8523800663)) (node (node (lf 1843357) (lf 100066027552796) (lf 1843357) (lf 1843357)) (node (lf 16980091061) (lf 900814488709169196) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130534362850115672) (lf 15101305037) (lf 15101305037)) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 7315234859) (lf 112163071557696) (lf 7315234859) (lf 7315234859)) (node (lf 13490512009) (lf 1130504670667014152) (lf 13490512009) (lf 13490512009)) (node (lf 7986798663) (lf 7674737325460087685134) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 7896071240443822080028) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1130538755930636302) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 7969930279830390702118) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327047) (lf 98967321337908) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288719541) (lf 918829992770109486) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 1130538757541249062) (lf 53332287348809) (lf 53332287348809)) (lf 1112522164304265398)) (node (node (lf 10773348923200854310916) (lf 109961766567966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 819750794927980590) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 1108015261108060268) (lf 6375989279) (lf 6375989279)) (lf 3178761))) (node (node (node (lf 1188989884648439812) (lf 3391829) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 117661435084876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 1130538755527983112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 7674584207470803320854) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722761) (lf 11544059948) (lf 9597722761) (lf 9597722761)) (node (lf 134702591025301) (lf 963862689837924382) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 1130494776001740822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 9076861034940148318264) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 1135002774548742190) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 109962437705800) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1130517868967493702) (lf 778333) (lf 778333)) (lf 1693417238545760312)) (node (node (lf 10846928735012479320070) (lf 14228455508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 7822239241346715402292) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 7674593206973476683784) (lf 1843421) (lf 1843421)) (lf 3162391))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 95669054717996) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758963845) (lf 9371954894725486215220) (lf 13758963845) (lf 13758963845)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877))) (node (node (lf 11342520455) (lf 3424599) (lf 11342520455) (lf 11342520455)) (node (lf 7449468971) (lf 14362001486) (lf 7449468971) (lf 7449468971)) (node (lf 59928820162573) (lf 698140415009931276) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 7969822184643240591382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1712271) (lf 12080021539) (lf 1712271) (lf 1712271)) (node (lf 9002857885867424759972) (lf 7527046288075924013086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836821) (lf 1130522263792844822) (lf 14832836821) (lf 14832836821)) (node (lf 16443662515) (lf 8781587036667273412678) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 963870386754863158) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 963882481718313036) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 1062958374113345606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056435))) (node (node (node (lf 1335443) (lf 3260711) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 112161863598126) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834057990151) (lf 9298122889031309770816) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 7305649320498383061004) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 6641539521041959993372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232238784583) (lf 1062934733606715404) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906726061) (lf 7969822192339821985828) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 1335374) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 9297978755151535980574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1130522264732368932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 9003056061838852423768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 117653516173379) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 9297942734051098345516) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 1071971070926241872) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 139650057355316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 698136016694919176) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 7305649321597894688782) (lf 2007269) (lf 2007269))) (node (node (lf 10537246853) (lf 3252619) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 9297933718055750565916) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076936) (lf 1130512367651176462) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826438324271) (lf 8707836070477622345764) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283269) (lf 92369916755996) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 783720904437121068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 972868789379727398) (lf 135804116066455) (lf 135804116066455)) (lf 69826975031351)) (node (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 8265060173910305767468) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1071984265065775208) (lf 14832738461) (lf 14832738461)) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 972862740790706184) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 8560262105793049591822) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3473791) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 1144000075715428380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 1130512368053829652) (lf 16309199059) (lf 16309199059)) (node (lf 1958125) (lf 9076689898154307928120) (lf 1958125) (lf 1958125))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565532897460) (lf 1144009974139043886) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 1130522266074546232) (lf 5973385289) (lf 5973385289)) (lf 7986913337)) (node (node (lf 99517145063557) (lf 123155906297886) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 9371810776238875213870) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 1108016360619688046) (lf 14967038111) (lf 14967038111)) (lf 3326217)))) (node (node (node (node (lf 286731) (lf 3408159) (lf 286731) (lf 286731)) (node (lf 127005875314855) (lf 109962706092076) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369674957) (lf 8265105215404137693238) (lf 15369674957) (lf 15369674957)) (node (lf 843843) (lf 8560226073697495678984) (lf 843843) (lf 843843))) (node (node (lf 13490266249) (lf 3440987) (lf 13490266249) (lf 13490266249)) (node (lf 61026049810471) (lf 117661971955796) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432139) (lf 747682759690207244) (lf 14027432139) (lf 14027432139)) (node (lf 16040960235) (lf 8707800033984021921814) (lf 16040960235) (lf 16040960235))) (node (node (lf 1712265) (lf 12215148598) (lf 1712265) (lf 1712265)) (node (lf 9002857885867424645268) (lf 9297933719155262193694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482325) (lf 1071941933532561430) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 8707836089169320017990) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 105558351306816) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 123156577386574) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1098987171132375110) (lf 2056413) (lf 2056413)) (lf 14020088513050138345532))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 123156980039726) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768159698950) (lf 963886874261880910) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 9076536751577721241612) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3228009) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461229) (lf 9371657643955939688476) (lf 4362461229) (lf 4362461229)) (node (lf 61028331806735) (lf 1098963530625744908) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 8560181053094384680996) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 9371810767442782191646) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 1130533259848810532) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 9076861061328427384936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302685) (lf 1144031964036055126) (lf 1302685) (lf 1302685)) (node (lf 4094009373) (lf 9371756731943835041836) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1107999867945271376) (lf 6510321693) (lf 6510321693)) (lf 2089185))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 12214452278) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 698140414741495816) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 8707601871202370748430) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758603405) (lf 3187075) (lf 13758603405) (lf 13758603405)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 1044920335231418382) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538450182190) (lf 8781695104366632828964) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954862087049461892) (lf 918823944785068062) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 918828893258481708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1062940781927301158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310323415)) (node (node (lf 1368227) (lf 139648446742556) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 1135001672419491884) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1108013062084804712) (lf 6510338135) (lf 6510338135)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3457357) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 116561655005256) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 1062934733338279944) (lf 15638143177) (lf 15638143177)) (node (lf 16040911015) (lf 7674584206371291693076) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105864873598982) (lf 10940022812) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702322573477) (lf 9371954881531346681884) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 1130531059751780372) (lf 16309182611) (lf 16309182611)) (node (lf 1958097) (lf 9002947957855609290808) (lf 1958097) (lf 1958097))) (node (node (lf 100615985488007) (lf 1008900885470511148) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 1008905283852566580) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 1130533261190987832) (lf 123709622509769) (lf 123709622509769)) (lf 7852597337)) (node (node (lf 125906229502117) (lf 11678318638) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592313) (lf 9371846805035894243374) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 6124958618387998687240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211535)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 117659287601196) (lf 127005338427527) (lf 127005338427527)) (node (lf 116561924391044) (lf 954868679756595264) (lf 116561924391044) (lf 116561924391044)) (node (lf 1925349) (lf 8707836055084459556872) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906513101) (lf 891797947766325260) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 7379481342685233922078) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 8707836094666878156880) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312397) (lf 1135017065582231619) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 1144031964371599446) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 972891874627551259) (lf 2056415) (lf 2056415)) (lf 9335178535360133824700))) (node (node (node (lf 2483200005) (lf 3244337) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 105565196386356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126458200129735) (lf 1144052852273938510) (lf 126458200129735) (lf 126458200129735)) (node (lf 7852564517) (lf 7969930265536739541004) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3244397) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 20401618988) (lf 92369446354972) (lf 20401618988) (lf 20401618988)) (node (lf 100948774286038799349235726) (lf 698140415144149006) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906480301) (lf 9076689887159191650340) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981046450943836164) (lf 15033720928) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669463) (lf 9298077834343338311710) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1130537657895387172) (lf 119311441649815) (lf 119311441649815)) (lf 2023543)) (node (node (lf 1843359) (lf 94568469331996) (lf 1843359) (lf 1843359)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1062968269717995608) (lf 6241755165) (lf 6241755165)) (lf 2072769))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 747682759421771784) (lf 14027399367) (lf 14027399367)) (node (lf 7986864231) (lf 7674593210272011567118) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 7084369465202851627036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712329) (lf 1130534357884059662) (lf 1712329) (lf 1712329)) (node (lf 17114718443) (lf 9076870031144286797860) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327059) (lf 94569275613228) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 810743601713020974) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1098969578946330662) (lf 53332287348821) (lf 53332287348821)) (lf 1144050111280365782)) (node (node (lf 29140078338053) (lf 98966650126366) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1099008061853302892) (lf 8523604055) (lf 8523604055)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 139651399532616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 1098963530357309448) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 6125057705276382412822) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222791) (lf 1376419) (lf 11745222791) (lf 11745222791)) (node (lf 134702859493557) (lf 900812295054622750) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045589) (lf 1130537656821645332) (lf 64327672045589) (lf 64327672045589)) (node (lf 1908945) (lf 9076770962947600744504) (lf 1908945) (lf 1908945))) (node (node (lf 819742003734659206) (lf 900815593925050414) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516123) (lf 1008906383364194358) (lf 516123) (lf 516123)) (node (lf 119311374647496) (lf 1130537659237564472) (lf 119311374647496) (lf 119311374647496)) (lf 1693418338862825528)) (node (node (lf 8412526040113556504708) (lf 13423149128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 963865983540903982) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401323098192) (lf 7674584199774221926408) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 98967723868206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7674485122781442850828) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 139653010145376) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 972862741059141644) (lf 14832738445) (lf 14832738445)) (node (lf 68726792233005) (lf 8781397866791225835556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 13690830883) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258007) (lf 9371756724247253647390) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 1130512369127571492) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 9003056057440805912656) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 6641611587432091074604) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667)) (lf 14093884496544902398014))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 116560312827956) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 126458200121478) (lf 9372081014206750490710) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 3285391) (lf 13758472331) (lf 13758472331)) (node (lf 92487031301390908245950482) (lf 1144006674798854172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 747682759824424974) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 8781587017975575740452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 9298113863140357341214) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (lf 8523800631)) (node (node (lf 1843393) (lf 105563585773596) (lf 1843393) (lf 1843393)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1130537661385048152) (lf 14832804045) (lf 14832804045)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 3020201997) (lf 12885540928) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013063) (lf 891797947497889800) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 7969885230639977381902) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 3359103) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 9298023790048298139676) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 738675560972320788) (lf 7718232147) (lf 7718232147)) (node (lf 17114718383) (lf 8781623047872106397734) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836371463) (lf 100066832859171) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107974313) (lf 95668786544686) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288983) (lf 891813891691561016) (lf 6510288983) (lf 6510288983)) (lf 1144050110474928310)) (node (node (lf 10773348927598900822020) (lf 112160789856286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1108015258960576620) (lf 8523603999) (lf 8523603999)) (lf 3211529))) (node (node (node (lf 1188989884648439812) (lf 3424597) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763625100) (lf 123158993305676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 698136016963354636) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 7969732112650693017622) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171597) (lf 11543273516) (lf 1171597) (lf 1171597)) (node (lf 103915996881045) (lf 1144006674933071902) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262711230484) (lf 1130504671606538262) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7852679219) (lf 9076897063737167347768) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870386419851398) (lf 918833285130903604) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 963880282695057480) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 972886381565771846) (lf 761939) (lf 761939)) (lf 1024123)) (node (node (lf 10847144912193109418018) (lf 14362673238) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 15101272273) (lf 7969741112153366380552) (lf 15101272273) (lf 15101272273)) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p37877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147421690b98cb242de3758ebea16b0ff43ae90370a2e3afc32c842ca1670ff40e38661040610b418885170eb942c614080faa05b3b0c81690aaa15f233c3ee8082a15b219c84b8200a1570ff432e851b085942a608a8162a14f005432385090835429611e89f6a147005400f90a18a16052a84fc6030ae9427629c909b8c0615e284cc50d05fa053a84bc8951051425633587612127188c37145338a6614b42d240099fea22aa003c0711d3201cc755866100d639240018001000e0024144906f0402067c415885110d210b428b851b02f60cdc761509185160802847c1a702f5423616e8138a1171e943ad455188ba3fea2a7c54f0b261542844c0751f39421e272854ca10b1c0c3238628a107191c2848ffca1030c8c830507f806200b4714507da0b6219283dc51d14e141e632e8523085941de44a87e4a0eb0194048434f8ce201a421e434d869a0e241a750738c761a1a838c057012a004a830c1c720c141be0e38289040203a4836c82520d7231c3f850698a6e10f2833c019002a05da832c01502f1418e0e3820120360202830c65500ba080a82fc1c7022a0c5c101905d82ce209c82dc8bf10014166037843a861f079c0a3830b861e0e041854f89830e1e042e983d90f3e3cfc0d04bad80ea3e220bfc3a707420e8c5d6417b82fe007c0bd4735823e0522398c7350c321cc282bc64b03ed41561a283370471414e28285a4a0a31c0c323872e9e3f0f841f282209ddf0f7c1a34eeb9dde3bac78f8f14a09f047c0bc4eeb9dde3baa78fc7731e3d413642888b29e37194c32a8ed883bb071401a826703b93bbe7778f1b0ee23ba2777c7750ede3bba825c703206d412608f814ea08f05141845045823e026c014475f8f0a1e0c3dd475b8eb6187c3af5043839e41063398220a07f0f743ed503d8b7616f420e503b91d6213e1be885d109d211e4658846a0731d0439e8a58a06f19ac3d28758a06b1d643ab83450a9540ce273870ca06307441258028a05f10ac816d009010540ae02a900ca0530c641015027804218a2796c66108570ff42154eff9dfe1dc43b78ef69dff3bfc3ba8f2ca04b0ff4030842ca0470b041ce4ef38ece1d947795021870a0e5c13a501f8092052a80ec1cf0cde18a280dc85b0fb9235622388d4a03308a433780670439405e03f8819903223443ef5015915e20de4638836a02719ec100901190b622aa803c8cf1065235646a900700fd403e7fa8874a01b0ff4215900b80fe402642f9007919e1f72802c453088a3182801c249054540066bb82d919ed3ffe27c88d910ff232c43f4ffd88e23fee01f841a9ff318a43c387090b4923561fe81c71042217c101874108591f4646a87d1113217c2464c3a507e51de646c87790fa71f4c4644ff7902e3fd6467885e9fe70c645ba4ff1838a07727f6c7871fd93fbe3f5881a9fdb1c142d24feb823e052a245c47b0b56122a7f4c18707aa039c0d147258e4a1c7c3144fe787621a7c3c74811913a227c42c45278a4e3e144084153830a17c427a8192829b053400c81529fcb073401e864905f608bc0fa4fe38092105a3e1c0130f861f027f0c5f30f423f7e46f88969fbb0f9c3d34fdb8c7a10527ecc1cf066608ac10f4fd78c6207723fcc50d0ae91f2e3e587f89fab140c28785a49fa719a410f4fd185920e727e7c5bf09453f3616083489e433c847748eeb0ed23bc2790cfcd1e2a1db47904fcd8eea1dac78e4fcb8a6e10fa7e4c02302f13e8e0c48fa29f8f047c0be47a78f0a1e9a7e2c1cd009600a27e1c4e50b493f06177830107393efe22d8fa89f7b23443fa48b9919e22e27ddccd719aa16927dccfb311593ede325804b08313ed6336843e9f67234440c4fb18e061d727d7c35513e13eb629b845f08713eae2308fa98cce10ea7d3c53708be10f27d2c12107391fee0238303029d1f3e3e787fa814b063c0524fa38b4a0e1c0ce4f958cea0a92406cf9510193e8636182a89f3f1e14110866f0ce61e9a7cec67508753e6e339821e9f33073c1104f97823e05da7cac8e1112d21c60a1813d00511f6e12482a8896f17442d784b70fb621c27c9cf870be53e4633a843e9f1f073c33a82209f1b092435a827a8fd7231c3f54f8b91c221c23fbc8bf0fed22de46388b69f1319d410f488391c2220a439c80511311f563ea8872905f235c41747db8fb6225c2f94f879e8a2262444c89f11113e163e988869f070edc7b64f818e2e0eb43c64f7f9082232c46c4f7d84920a927bdc6150eb13de63eb88da9eef029c34b8f6c9eeb19ac3ac4f7391be234a7b3c3ab1ecd3dc61a8839105593dbe0e881d307393db6124827a9ed712042d24f698f060f0435f87969e971dfc7a54f678efe16e438b878c9e9b0f1c7a64f659ea60fca7b1c855100b235c4024f6183c20ee413a4f5f90aa20fe46b883e9ebb04ac38785149eb701cc21d4f5985823d5e12483b907393d560c285b903253d4e7a288549ea30d6c51c4f4f877209ea7a6c2bb06513d2e2dc878c9147191c20d485b919e20823ecc7d910b51efe3df88a30c2520c646288309e93047c0144f4789ca14527a2c8d711a93d0e4298f4191c2203279fc8e9102b227c40a48df91c2237a79ec0a704f53cee1dc82769013237c47088528faf1f5c4044f39830a16bc1d281928bef061c2ea83cb034117d62fb857d0be93cde34a83970b49) (ReplayFast.packedGroup 6 0x43240228e290f820c4411082810de241c415947c19cfa39bc08a80070882439c0b3401189e2142c2848e6f1d82045484640079d760044003806f1c9201a46fb80751d32013404187e5112a20a4867902882cb071c1448083203607f2003c0111d763aac3e0800700ce3a640318e49051201340328e7d0cc2071c11a83fd02ca3ae428e842d10ce2254414820506463b0c878c66521bd05960338e9900c63924144804d00ca39f433081c7046a11d40848e2902ca39bc896820521770c44430c3fb06d50bae315850b1ff9059608a803310c1001e75d801105d601ac7248eab02ca3a643308df70f82013485d8eb900d639240268007226542ee89b8eaaa053071c85d42eb82ca39f47558e990cc20ff402682eb1d721474216885f119e1f740418df69fb3233c3ee808285eb1c0c3ab42eb9bee42fc0b280771cfa3aac74c866107fa013403e87e70fca214444a8869105210b4175804d218e058407a89d085d7013473e8eab07fa059474c8661085a01dc86381610d0a03d44ee41659bee01c473e90f11d7201b472487c1045619a4755804d004214746918d211fb205940018e6f20520da41b5821b05d60bd41ee8281073a0a6475f84b322522192814c311066a40a476150f18f8242fc0368e4900e239f411586691d5601340108fd987fa348c690807d0fce2144434907910ca3b0c75f833506d20dac10d83b507ba0a641ce82eb058a39bc3ae851702cb00bc08a816500f91f0675587c100ce3a643308ea500ca39f41fe804d21e23ae428e8fd8a1e3019c031806508ea3a647528e7d062e39245258289223e28923e0ceab21e201347528df70f823ae474c91171cfa01ac72490f32269445e28e9116a1e33aac6fb87c11d723a9400a801f227200bc83f8e6f032e43c40a551399d5637dc0368e49009a01f43f3885110d2219485b47c1809a1f04038806b1d32392489bd0bf226b1984899c28920c51f0685f8ea5009a39f48978e991cfa005400f87c10a16052c23781bd0af51f0685f804d0f8201f2432c659096610aa3e0c3fd009a1f7c3f387dd11a2214446787c110d21ff483c8ec308de21920b2c7dd119e1ff43f3885110d21f7c46887c107fa10b40b284290c22038400948659cde04540368e490cd2013448c8865002641cc381820d04121d74512851701be0592898c0e72055445e1fe9116a25f020480d902ca22f19847ec502d862e431a008d02d1bee3aec008866708ce10ea884c1cf175943ee83680ea9fa7073c7e950d780c24422860c03f01213f6618b90fa90cb39bc7528ec106160b7451c40119d7640b46fb91171d5611cc11a80111d32219473e8091007238a40818e49051228947ec832f05460aac12486e5141e41c61328ebc9fb3435c8334865846a004474c81091c520244015803b1cde04540818e4910c3198403081c707fa025414490710f9a1f243e08851112a234443488290fde10b4102816101d100461fe81cf0cd23f6410f868720e639f418883350c5618e4760805f1d863af437e865d0a4641e4430886511a222fc452880102ce0044860512d8cc201841fe882b10a221a421685172257142c2bb512981d644868358862a22f3aac08491171cfa448423989f6a24f166c2ca8548a24308b48908e98a24b434475e51219c524484891c1031c9144863308061038e0ff41448095040241bc411882b033e234442887c110d210b428b904f02f239bc08980330025445e7528eab07fa055402f911722263a643308317224211d475c851d21f743ec21651219d32040c724828916ea2d6c88fceef07be44761c882a2a2373fd4216511984ca0aca88bc05f1d4a0ff41168e99038e198418b820310562144434842d0a2e147475c84752135445610082b5200f401c41051138cd208b486fc47321bd444646787fca21f0c5c10150f7808a43da886c539066e05ea885c33706d544268559107a12e02160e38084a20b1a2c35051038a2e1d6a880c11502cd41a6333846320d143fe3108028a1fb0ff4191907921f7431c84bd09710cd43e631c804508b643de2508418a1eb127c24985a48a7714ec2d250f3805e39bc83f819700563fac878c5130ee63b02877c66107fa0c4419b90c71cfa20ac28e885110d210b22fcc5f90af143b63788ebca1d7402404150e980aa42aa1a0c33b06820e72873c5170aed40a632e9028a1cb23444528612a1c7073c10f50e18cce116c86fc63d0d0d437643386d1112a230286dc51305fa1cca814c05507fa1474216885f10ca233c45f87dd100201f40028166810b197c81440838106000404250d9866a087a86bc1b506d5435628b831102f9434e29c8fc6a1a31c0c3c9872ca05b3aec7df902ca19f196c85b50cd88b641ca85cc251073940b675d8eab205a3aec85c80551d7642fc03f87e710a221a41fe842d0a2e180c865c46f0af1432602490b2a18f071c3308202a18b19a47ec50c38cd2073c1a2853904421d6c14087990f4a3afc34586590d9d42fe015802f217d4306309868b216d42fe737850b0c7a42ce237841aa15f071c18b8203215e2082816ceab00aa3ae48598ea5217e3a640e786690456087c19a902ca17f3aac33081c700aa020c85ec7e5112a20a4100828b216d42ee1448200a16701541fe876d0ee6020c7618ec10fce1f94332870310a22254434882921663a6485a83451cfa)) (q (ReplayFast.packedGroup 6 0x348c6908eab07fa194c22680552256066428b856d085a217c46787dd21d639bc08f80491fd600a403f907f0336027c2994199a2560154002844d066601c40e78d231a4205f40bd80230032047c092819f1cde43ac3f387dd0352069c42888cf1c9221a43f688651d7e19bc1108281053203a41ce809507ee38a41b381991eae036c0db912d880615d2895c055000a113432983fd066642fc28b842d10be233c3ee90eb211a39ba875c055000a113486fc02f00fd42fe2bc81b702f542de03a8f90a11b142c8464007800e116400384411bee01440028679048208ec75583fd0ca618e483c842d1d86145c33983350eba3ec43ad86190e123b0431790b70023001432983fd0c7210b428b8d231a42142c0248575083a178c81e85a5092641fc7ad40079bee001433c82410476001c18890bf0021413682687e6a17f014400283fd0ca6113431c9079085a3b0c28b86731f623b04317912b216f39bc0178f5b81023af63f388511d7722cc33d4639800a113487545418c5a19ea003c00700234224755400780a200141fe844d14960cd476190eb20f1001675d80110cce001c2208005114a37da002cebb0022199c0038441000a3d6a280d01b00f50016002850100a63aec0088667000e11046918d2106463b0c31e8639002a01bc20d84191c9216fc1448ebd086e14ee2a0853a9d7b124c2488e2920fe3af403d826520d31f9415988951071417e0399068800b3aec0088667000e110482f8ec3216e3ae40028f5b9eb639f2002c501038e014c32f8203104e22fc4008821119e1f7428f8167000a01ea85bc501038e014c82f8ec30cbe080c41088cf0fba3aec85f807aa0bf001c2208ebb0022199c2808053038e41c473e863900de392414481fd1042209c46788bf0fba200482f507180e6151c21e505f800e14040298ebb0022199c220807b000a059c28b84368a033aec0088667000e11042808e989fc3017482f48b58b7e1452452c06908751f06220843a8c73004400384411f523aea280c0750875087e2e98fe08023087c0268eab07fa3aec0088df700ca019c0318e7d1d3239240e386610a02198c3328ebf1d860a4c259852306461f02280c0111bee140475d823521bd17e60b080ee8a033aac10f80111bee019c74c866100c639240328e7d009a0ff475d8ea5205a20ac42888690a02198c3328ebf1d8612cc291842e8a03087c0268eab002237dc0328e7d00ce3a64752902d1056214446180631c920a243308087000e110475d86870c723af485b84b308471a2c3684011843e013400a8eab000e110475d8d231a42112c75c863d2192106420d8e6f0b7e1404008864d0cd2198c3328e991d7e3b0c0e3828b0ffa080473e882500d6231c72487f1096603ac04a8e29092617e2008ceab000e112c75c821f002a3aec31e84410836140420c85bf219239bc0268d231a421a1c008822b1d3219842118ec30ffa39f40358e49051240a441088cf10660acc2fc8493092241c47144423843e01340038eab08963ae475d84410c7a1a1c008822b1d32198400a841b0a0210642df90a71d8200841fe84228a63234445a4423838e121431e8d230dd61bc475f8ebd05161a2c3198201104620ac4688851116a229446186a10c261b3c13286fb0f3238a43ab8629092614c479b4011800e3aac2258eb9043e0134211807100da004473e47c1840a425c217452d845a024210fceab000e110475d821f0a5a3ae422587c11bed42f646787ec917b231c45e452d800e110475d852d0f8308d4860452d9bee3aec00390c91cde1f043348e990cca3b0c3fe8e7d0c9a01540e386631d7e0a2c1008825118e1fc431e8441217a0114714852d033e069c724809501d114b600384411bee3aec31e87c10cd23a648648e6f0cca3b0c3fe8e7d217a006430e8d231a4205e4296908d002e141c20884830bf11ff602a81150ff91f063e08df6a17b198402a8d231a42106420d85bf0a0217e424984911c523af413290bd1c920a24814911fa00e0aca85ec1a7217a208446788330146445e07d90c385020aca2fcc5330bf2169285ec661038e431c1008311050205dc82ec02301f51ff6191852320ba431a3e0c055000e3aec220863d0d0e08ac74c8661038e42fc85e807a843f3aac3fe821f1d323ae4003844b1bee198403081c72186001c75c844b0f8144560e391148ffb1ff475550f3807602422bbc5090aed43b636890e79056214446150c98c7a4322867c1a702f11ff610f84231bee3a643308061038e1ff4861ce490512080441088cf10663aec37882b31d7a09940848e288ffb087c21187c1820637da211c00708823aec03c82370c7a1a1c33287fd1d85087e752800708823aec0e786690f823ae410f805500be016c2118df71cfa392411690750d0e0874839803b007218e414b8ec11cde0c2c7148ebd04f20b741328ba88f83001c75d844b222637da008cebb1d4a001c2208079217e01ec31e87df11a21fd4008841b008a044210fc7c1043e430c76150c98a164322861c00708821ff63fe908d8c0615ea424c8e110920df23fec7fd1d49087e75d8669039e0d1410f822d1bee42fc03d87e710a2230c86190ec8fc7200445f87e28ffb14243b38ec08f833aec8898e7d1d7619a40e78ea5000e11046fb90bf0c7a01ec3ef87e50fba234444a88cf0fea20e43fe80110836) (q (ReplayFast.packedGroup 6 0x21322fcc11f104d14ce00380050c5e4342101ceab000e00141018eb908921dd43b4876f1d4a3b0c76082eb0e063a6487786ce840717e4400820285d7019c1148198840717e41758eab0a663a6410188cf11560014329867a904321444154203800a080c75288331cfa43f476182eb0ca60ff4410885f085a145c002901320c23afc188908a9067001c01d800500ca047c84c8ec10ec63b0c19b90d284070bac0028653040639f48088df684070bac00380050ca6019408f8203119e22ac33d4533800e17e403385331d4a08a423890f28a6717e417580051d56194c00480050ca60ff421685170a65080e0e383fd1042217c10190d50859209e1a2817c9003110484647f1823e3fac01480cf0b8e1fb624084a285d70bac00345f9800a3aac73790db22163a642fc84490ed21dbc7618ec10e061b3c00284490ca60ff418883371cfa1474880907d08591b3e00290371d7e071c32983fd0516404c10086091056214443488c3085a1fb436745f9a2163a6486d8eab1d723aec2208005000e420c76087631d8639bc84e8e7d022a17e41889061104e22fc40081670a2e426a2fcce6f022a001432990eb223620ac410882510a2233c463886910661fc48878007000a194c15a83ed06ce449475f912307fa12cc2fc842ea24b420c3d290370eb618643858ffd061a15ac1de87ba8fdb145c3f6511b838e0804887c28105163afc33587a5212640da875d061104e22fc40081670a2e1d6c3d785789d77436c75c910b1d323aac8878ebb1cf922ce33588b29d77001432983fd21fa3b0c8758ec10c5e404c75f87a51d762144415906106221d6c33d8517223622aa75dc0050ca63aea809c1c72025443e75c81c7000a194c8878ec10c5e1d8c76183370a721d6c3d28ebf20270a2c8095011a02219ea887c00721063ae283ac03f08e241d2885d0db000a001c033822903323b0c88587691d71442e00390db0452019c0cc8ec3000a441e3b190d0a1d7420c00350dba1b618e631c8eb8a1b70014752800721061dc47604f9b839e0d147cd4009801219ea868d0831d8106660e78198a16b13e4856c89910fb235c43e507b8c8e43443c984f120a20b3c09c505387fa43aa820c673066a3ec27ecc51120a53f2e0e3829304013f1e0e382029bef071c32a910e975b071c4328293215922ce3d287568fdb1e643ad47e580e2073c1a2904087ef190486840079bee001400383f70a2e1fb4755907b11661f9473e854721751f9600285170fda3aac5d68e991f96115404180050caa071c3f2889510524184100908106220a2c7618ebf0ede412c7604bad839e3f1c5d648b3a0f637dc00383f7000a19e411d800508aa020c00290bb0a2e1fb47558075000a11543f388511f8e3e3c14088c3116619d4002876f1d821c0c81b87591d7e1e6432786cf0c1219ea7e3c005066a42ea31cc63900091f8e02890df0fc644023f6c00508aa0ff432980550fd90fde0028df7000e11541fb907b21b63f2c7ec8e7d00e638a474c90b51042233c3ee90df1cde3f1c19b90bb8ed23b0a714c1cf1c513f667e5800508aa441c74c90b51fb2208285ac0050caa42d485d843ea20f073c5d683351d86147c4ff50db87ee001433c90b7047541ee00280070c731dd475243f7800a37dc00385550cf23aac23b90db07ee08ec002845513ed0fde02a80050ca6115483d8e6f005e020431c87e72156214476188b307ed41ee002845520f639f403883331f8d43ae28e842ca1b737dc00280070aaa19e423b845521b309044fb50bb8cea19b474c8ebf2123071c84840118cda10f2003c0111d72001c22090bb0a6a3b0c00287631d82180c284857aa1773ae40038441213542d6002807500de3a643fa8e489f97014c7e581cf1d31001e0088eb9000e11644fb48878a4a161c44388cb111d427e22c843a9f97014c0288e991cfa38a61998bac8feb19548144533800a1dc4760850d213d066e037843e80233ae46fb8eab00aa0014226865307fa001c0088e9903363a942998517085a219c44a88292176431a299c19b1d4a001400385331cfa1d7476187631d82142484f475d87f6442a299c19b1d4a004474c8eab1bee001c002844d00aa43f476185331cde142c4fe85750e123b0438a87b514051c26381864721b514ce00289ff089a0154017811501021f7c3f288d1112a1fd441490c7062205841b4836b13a20b3c09c81b909e215d20cdc0111d3237dc7558055000a113432983fd033639f429985390a2e3b0c883842c8a6700143b8876b1d823b0c38186470a121cb43da857483370154002844d0ca643f4897902d1d8600bc4158e6f10a2142c459819a80230014755865307fa37dc22680551c5200420ccc67321b100462998ea51d5637dc00881991cf900462998ea51d5637dc02a8005089a0ff4003863920f23b0c339833506d20dac3ad8fb10eba0ed476086190e161c24186862f002114ce7558df700aa0014226865307fa14cc714c5170fdb18e421645339d5637dc2998e7d00aa001422686390ee21dac7608ec30e0619cc1a290b48a670154002844d07fa18e483c87711d863b0433987030c8e14243ab87a90e590fde33983351f6219ec3178ec08337001433d87710c5618b48928ec0800f001433c823b000e39f4038819b044319d47e5419b800a19e412080071cfa08ec03881cf1bee) (ReplayFast.packedGroup 6 0x218c835828901dd098e0328005061610e41318091045a08d474a8e451d46198402c828909563892131c0650122019421c830b000a15dc08482630452391475184ad895629b2131c1550fde098c2558e511c3a1b9c72782791fcd098e7578e471d2e389c32a84ad00b20a243fa8095222a209446783cb106e06841598f4104c6214c1f948bf9d5e391c74b86550fea216c455867b0c5a209c758457780ca10e41858005175a41bc7548229021222fc2558eaf1d2e389c32a8095119e15dc0cf8eb5221a1d8c75b4e258402209483580eb012a042471247ef8fde403c84c85eb0af240ca84cd00f211b157c5385035890a130a45fd06f0fde111445f8e9d206a38b2807d08d1c8e390c8078ebaa11b131c43a885b1fea42347578ebb1d3942363fa8e97117e41f6329842a8feb01643fa50798caa0802838c877098d3aa675484451d4541be72684451c8d403e80784c6a0db392c2278e4c8617426c1854ed19d76425c7a5430b800a0c2c0328439012204241168ed120da29b43758e50a0db10e472387ef20af12bc75985738dca15ca768c0050c7a106420d8ed1088622fc7258e2b1d3641562559035851202543308f9e9da300147238e971c4e016414480950fde12bc7598ed1023e413c0be819f062203a483681fc9da33ab43b68eb71da23fa638188b29da316fc28a859b0dca128a738c25b05a620b23f7ce471c4e025474b828900b21fbc075811f20d605f4412831103f90c2e03280911ce23fa40328439061639c47688a6d095639343b58e549da33b447f4d055217d3b46757876b1d6d39c61858065087204245368e710956392c3ba8e4c9ce3391c2578eb31cdb1b9c2b9cfe91c4d0c2e03284390ae60c2c736844509563932736cbad1d5e420c3b88eb48ae72eb482781b70a1615ca185c35300ca10e45d68e6d088a39c4841830b206a3b42736c06508722eb41a98e6d21060c2c75a903585ba28f2819c8bf1c963a6c816c661051220864108ebaa03312142438eb12027190c20c4fe984f23ac47f3c265141d3f5e1ef83488fdf391c74b8e6d1c4e071c14480590066025407587ef20d620940fe82010622183c0be81130f853eb611c843d175902ee05d80289f4f3e3c33082891041394625584a91ca13e7e075906d04012eb65d68ead088a3b12410c869104208027cdc66f04393e062f585789e9b0c440bd4f378fee004a779c68b21d92eb622784431d5d10f633a843c91c3199c21e48d781be1f0a46ac65f11a9054e2d7815291a319cc81a48cf80b241ba465c05320c5231e32a9012918b19645d648a9839e3e7a453c7891e6d17e603885f8913f013c3fa489d80a640a244ac06121f9224e1fe907891230184816488f8ec63bca446c1c51fad222e3bf8fe6891712f42454193830a064a0d1c18703451e463bf879083b707140ed41df838a077a0cac185032921ee1aa8f4c834b061c0d241a1830e0682102c1c7040907f60e381fc885b0ff42164201838e08020ffc1c703fd1e763c0879c8f471e043d1479f8f021e7a3cdc7810f3521763bf8f808f1b1dfc3c6442987fa10a2217c3fd085d1e3e3bf878e8f431e043d0480b90ba202a425c89f1095214644f889c8f9b21443e647e790a21f9a41dc895107511f644a847c8f9322543e44867912a219a437c8c510dd21064658840907b235c41e482d91ae20b2436c8d710d92136470884c908723844214247918e091a43bc8c710ed1f1e46887c68fd323443f447bd919e1ef2309c8a90c2521e645386128b0f224c2c3486b911e161a426c88b0b0d212e4488586907b22342c344e390f6138a41dc87909c511f6435847c86fb21341be482d90960df215fc83d057d1f1e41d82be848f20b412340138f8e004a3e2c7c500251ef63de80128f931f2400947cd8f9a004a7c7c66100c23da6255842a9eb319b421b486580b621927a5c061218d3cb622590e89e3f073c78f4ec3839a415a760c1cf20313afe3c3903283bb18d40ee4ebb80c23cb275cc5dd1fd13aae0398fac9d4b01cc7d34129831a04a2386c7870e1909560e88254843b073c10e421b839e086a0cec189033907de0e681f683eb07340fa41f3839a07ca10cc1cf04311a563c48694859b074c16641f1839a07c20d6c18b03591e5e3c187969d330ecc7a54e7d80e23e6a737c67120e1392603890c49a4701d47c74d218b8a3da245fc05b00c2390a299c4990831080e1c8838b069100160028eab0406016c7248103000d09fe2728548800b14cc003827f00ca10e421d853d0a86185433680048aa303c40144005800e14cc00286791a42348c01f8551083216fc2d2863989221be21a7c3371f6109fe003863900ce39f413f805f1d5619d421d80071cfa09fc02f845d1d5509fe45f80070c72019c101834f0cea1f0213cc279070609fa45fce7d117e18e4003806700be3aac33a88c2917f18e400382290406117445f48c388ba10ea31cce7d1d320174101800708ba18e2367c58706fa1b3c448463980ba080c31c8eb9000e01a421d80050ce242ea45fc203000e01a48604639800e001402e82030686441c761434f869e18e2299c45d000d0d3e0038203000a14cc1a18ec30ca2217c75f834f20263a6242fc465106701a4415c66d08750d3e23280691f390d0e2328535069d06a61a181a902ed209e32190f690030f7c7ac46cf913e)))) (q (q (ReplayFast.packedGroup 6 0x3cbc1198ecd8c7e07ca765c6530856218c43b90351f6d3b260818e6a9d8311cc797881d1daa3cac3b78f350eea3f9477e481d9d6a075479584bb021238fc13c825f103a023c4f6481d9c7e097c0ea827910391fde25587f6903b3c9440e8a0e9d6f042471f4eb5821e3c92757c0610cc24242753c26f03e13a8e24c8f249d431dd477e4e9f9e4a18f42994e9d8a3a110c2164e9b806a097c3188655111a3a5e7d988ad0cf539fe334863f1cab438c10e81f5100207ca725c64b03e9391e1c5827a908b192c0f9481d889e110c79787f79e2601a47d443298fee207216bc7df0fba3ecc42d81df1fe208047e383a905ae09141e7882d108a0ca2720c05321bd20863308061051612a44104e2f8d6e1be2716c653088a10ac4318ff510ee22ac81948bd853e19bc7cc4551823e15448274689853e3e6a198c3e106950c2e167814c85d7017c829420585d60cc4723830b1c821a24725851d040a023c4ff468988e20812185c2eb061639fc73e8e550662391c10284711c96146c4ff42eb85d611cc10242eb861608142208005117a12ac02d868905d604247178ed31c5a197404a842b10c641ac07582811d820a347674e2f917a0814344830b08e20014255805b0882194c215886320d604241758e2f012a3a540758e9705023b02717ce2b0ed238ba74bced70ed23b22344c20508e21a22740c5f1107a2262344c8bd00b60014255830b00ce081422086891d8a023c0848e2d012a3a54767866f043a438c14080eb20d6218c21490ab0a3a3b4c1a28e809d2b016c432828d22511a2645e820506161a2400284ab00b6081422086530856218c43b84c71cef157c5434e5385820c12722c673043922f610288bd0aaa41b245ec30b117a0bac1988eaf1d5a1da475b48bd8616019c0028e451f4e22f4337843f1d4539361648ebe9c8b081404789fa975b0a641ce40ef84a218a2076c0ef001603b245ecf912175218639e8a868fdf1fbc215468980b6001425581cf08823a9c762876b0ee2194c7668ecb085619cc8428fe910c61a2476488bd0ebb0a3436845738a261072198c30b00ce3e4204ec693013a0952185c331040a394c1988e43000a081473f845d1c8e0c2c2398e4c861711042b9830b1ca115ce3308ebb1da23fd418888ab0ae62184722430b8ed21dbc1858e54866308145d6833108e23a6a198c205066200142558bad1cfe1d7480c8e768ebb15542398e9d1d2a1da43ae8ea09cf71b9c74f4bad840a11041988eb300090cc6102833108ba3a5a198ce7f040a001422e8473051201642208eaf175a1fd488a885b07da22ac33d862f20da3ad4751876906d639ec1988fe9055627ba84bc5eb03813e9e75680691f4d3a5674e8e951d353a8e75787751d4541b6238845d1d593a563ba8e94a0af0f8c1ce50198a3a2a1a807c065209d3eb640487a09bef01746fb4fa7895e10fc3368ec89f0321344014eb380b23e9a73fc08f040939ee02c8fa71d6d394e2388e4a919f05643e144ad8636147c529430b9fd2394a131c68f210908161318205061612b472089f700ce10f4723805f045a08a47268e450ca615cc4558ff5085a147472590830ee2394a2b9c67b0c5e1dd472990831c9512b61858067087a081400284ad045a024401c900f0956415a256c30b00ce430413182050616019c21e80050ae608a425688ce9cdb04fc09448cf9d5e3a8c46790bb021239b2467c0570116042471380952032130c43a90bd01d60a343b587711d663adc7f48eb48ae7019c8608e8100ce10f473d865300b612ac215886310ee08a473f8f81098d0c2e1028263061615cc4fb906f1c8e390c3308e4100ba08d472288911052219c467842c8ae7081400284ad000a0814185906f0ae60c2c8378e970512098c73d8057000a08140848e27012a3eb407590bd10ea130a2b9d0bb021215ca185c30b04c63904102909920da391a838cfc7212e10b2836ca71119f147446748bf8a16106a185d099040a098c002830b09563abc74b88bf1c4e19543fa882510b621dc455867b0c5e00fc75a9019210613248468eac861741b402b810921360c2c5385033898619ec24290d08617015c28e903306163a74329842b0af2218c2f5907086173b440b0830aa1373abc74b8e270caa0254470506d9cf612ac863500f840a29b23e2c7c501d53eb62428f71807e3aa631e8418840b426c1024bad8caa198475748e185123e7a102c00511c208148368e4b20de110c72348e1807e019c21e8091045a2eb2102c00504c6238484c8bad1d5218f411a80570212403c04a8fad040a110c2558e9b1d9a1984144852301d6448421742058c7a3eb402b8e9705123dc475b8323040a209483580eb2176434e33186869f5b19943434f718c9a1a1a470c00504c623847548f7100ae042480780951f5a110c2558e9b051243ec4484fad812a015c5d68e97062e0a240fe882520d603ac37590ba91c300fc03488e11f5a0242868c62b083139fe73f8e790eea3a02863ce7700b240b473d42f58cca0bd23e2d06b0f89431608a8033217f02543e150bb895e12ac759509d8a26228a84cc069087141be03488e0a01f389c2218e2a9fcf17a40d64f719d46110c7534ea99cfe110c73d4e4f89020292712cd1d1a3e169270ec3df1ee1233e84d8e4a8fdf218c43b84c284c700fc131457790b63d2a185c05b1f1e) (q (ReplayFast.packedGroup 6 0x113478984551e5600b46f08ddd1f6e123c24a852b00f610e43ee885b0a5d3a960068f2f08ea386c2298f25089a3c4c22a8eab1e55141e4198e3f08ea386c016805100f611d470d800d1e5e1154795844d1e26114c7928441106638fc0168de11bba1f7c3ee8fb310b6077c2978ea50a0e14ac247843b0c2a187420c80170905141e24a8507082a3f8c3238e7505be3cd2297c00d1e5e3ccc03a806f0a5d3a9623a8e1b001a3cbc2268f13088210e2297cee1213e39aa295c52f0a561692419c00d1e5e11d470d88330882114c22684551e4a3c4c7958045093241cc7db84170c5618543238ed509e2142c7528f35006239d474982df022a0ca619481de9067426c23a8e1b01fe39ac027808101fe39ac4198f131e660034797864f0fba41dc45c88b10cf61824315875d20e612bc792509f852641e284dc8331e26003423a8e1b00623b5432590730df14246135839ca0eb427c795507388ae20ba835c8b120ab41dc0414e7f85f20522419cf33001a3cbc32784751c36107c02a8e7f085640ac431802b006200bc43b8ed51cea20cc3258f250012130c716862f090a11dc79a850d083939fe25984a91cd604047924833801a3cbc23a8e1b006200bc76a8e750c961264417841d08d21b4e2898f2b0ede3cd2004c64f09520022134c63d08d620ba006c00d1e6611d470d8de11bba09a478980551cfe1104419844b1c7e3cac01690c91cea41543ef87dd1f66216c0768ee10cd201b47d58ed504be414c0ed863705b23cd43698efca0ab11d470d8e3f005a01ea73fcf3304d23c4c32c84751c36015431e8e7f1dc20a2c41082011e4a20a42359077105e01fc0168e3e9cff3ccc1348f130cb211d470d8055001a37846ee806d1f563b5473f803120ea3c927d5c04b032d39fe31e846b105e38fc23a8e1b1daa00c403f87df1f6609e412f905303b62d3431b822b1e6a3bf416c8e751c93012484e482f808a14ca369c22b20e5183623a8e1b08a243247954269801a01bc7df4197844e39fa076c65b2121003679984751c3639ac027828d001a3bf4230860d10b63fd485e80ed1dc219a411586d301d6024c04a8e3f04d23c4c03a9109043a0cb41548249105e065c02080db090a0434792905500fe130c43b87e0905f39ac0068efd08ea386c799860d10b603b4770822b1fea42f4027828d0da603ac04a8e3f04d23c4c88483110cd201d47248e93222239d408a86d582ce145c21f46d3895e12cc7928f1300ea3eaa306c00d1dfa118423a8e1b009e182e3ee807a88c311d470d802b006200bc76a8e7507df08c431f82d185f207d2006c4751c363ccc8358e3f001a00ac018802f1daa39d431f90c91e560b443ee8083088211442998f2485a311d470d885b1fea03b41348ee11e2601d47df400da0d638fc23a8e1b1e66013c86987dd1fea09a40068f1284d320cc43240ed8cb62272007c2db213500367998ddf1bb60a3423a8e1b20d6013c86987df0fba22e43f0883708c242f407680eb001e003404b8fb305660ad430683a307de177c3cf88e311d220bc416881504d20b440d081df0626182c3e3460d8da6183436a44619e6612bc86884611e4941ae23a8e1b1e660a34027802d012a434c3ee90bd01d612bc25990d120d63c92869c47500f6386a868c4751c36013c79984b31e263ea403a807b1dc21f7432d90cd90b62272863d07700f542ee0398fa89d93199c764500d8cb600b4806509b8c6e077a83ac4a920551a5623f8694a0db0b041a5506b88c23c4a194c329027120ce0228832a0ab11d470d844721c23c4a80cc6672199403614990629f4f406c1004ec988c24162231c66708c61a1a75bc45b08313ad633a821c9d4f196474fc055005a12a4806483388ea386c22084471d3d20761798ea688eb042440e808f103a11d477e82291dc220cc749805d046a3cbc32a822f1daa38fc01a825f111a205c42d90291cd6018c100828b1e663ecc456901910563c4c42f81051e49217e222867a903b3ad471f881d10be00fc238809090bf0134034806700c63c4c77090551cd520ce71f881d20ea11d477e881d045e08d41148ed51e5e3b84318825f0caa414c40b881b1f66216c41b88ad0fea39ac0828f250cf60acc220844505163c4c79985371eb111d623a885f06a6207488990751dc20d3474987f7862e27ca23ac85f045a3b847648fa71e4a207442f847510661fdc02c88e1012a3ada7d3c6f710bf207479787711f4d0026004842a906720744198f2f0c9e194c799885f1e2520ce40e847522263b84330865b1e2620cc7995053806a097c7f8503580ba0c5c7e350338a6e426280cc81d0c5e3e9e8418f349d8319240fa481d9d82117440e4ea18b12153240ecec100d23a8440e8ed51f2300f40484ecf8c2a07ca765c3b91ed93a8640e8ed504663cbc795822f1d413b0640e8ed51e563c4c7678f2f0892042476082251dc23b247598eb49d833b2c40e8ed5007a3e440fa83b91d813e4640e864b1da93b067658f6d1e563c4c7678f2f08923b0440e8ed5007a3e6c7708f911d913e6e03380909f230a245ad4ecf9d823c4c40e8ed51e563b3c2218f251daf134c7db4ecf9d923ad440e8ed5046618fc7608f1302123b3a769c233007a019c73f4ecf895638fc04a8e9521a63cca765cec11e26207476a803d1e56040c0878e6b1e4a016c22184ab1d96) (ReplayFast.packedGroup 6 0x3cac0b0846901ea2bda195c4751c3641dc433808105d600b47958e3f0643192c234882e863b0034059830b1dc23a4c77e834d0fed04d600680b306163b840378f130cc201ac74984751c36014c331863f026a3bf43438441215d04d600a863f03e6095c059806b1d2607d4167800d0cc60c2c770806f1e26198423a8e1b00a6376c6ef8461103a0bec73a8f35022a1a1c37684411e4a020419587df0fba1f8425384a51f7a216c41b8139026a3d2c10082b709ee13cc1d2831d06420a0c367430b80da1a2209bcf250dda3cba059cf69026e3b8423a8e1b1cd6013c0598e3f06163cac864850b1e5e183476a80310fde01fc22084531d463f8a3f7c7dd10b6227a306c1371dc23da4024830b1e56142c0598e3f1cd6192c83481f10836126478984411d663c92185c0b31c7e3da43f78f2f04d23c94306830a8fdf11d470d845506170c2c29745119e6a0c0c289848f83ee10740a6c0d902990c2e09b8ee108ea386c73587dd10b622fc44f8f2e81673da4024848f1e5e144484e8f3501661dbc79540b3891e3cbc7b480490a22427479a862f026e3b8432a84751c3639ac04a850b0836105c32584851daa02cc411889c816711d470d802d0fd23ecc05981df03220c2a288c441026e3b8423a8e1b1cd6123c79786550a0b3a7c86687dc891f39ac23a8e1b005a3da409b8ee1009e432479585051e261984225848f08d63c9480587ee891f3da431e800d014e012420d84190a22432c31e8f69009210648648f2b08ea386c2828f13089639ac01681371dc2013c2478f2520163e3a282c63d1ed2432400686630092116c20d850521a216547d4843700e61532868cf690c7a012422d841b0a223adc00680a721971bb425150c7808607ca46bc7dd2222216c3ef81c7206a0c5c08a860f03fa235c854509f8ee21dd479a8f2b0a12427a83ac2d903b53da673a88bf1ed23cba283c64b0a0d3da609b8ee108ea386c0178e6b009e14043fa4e558dda3c925d6c3ed06cd22fe375800c8e0f18dc16f8706903b011c1f747ef88ea386c027844108b63da478947958c96012c72a470783be14ae863881e8a07011c324830303e9131e022841683e3116445f413788ea386c735804f03e2131c09b8f131e663b541118efd103a11d470d804f1e663b54025864b0ca6113428184850a56106c2348f2509561fba295c5090a1f1dc479a450388ea386c7db906908d2142c7928e75095600bc8154137801a19bc03a90750a56432c71f8045001a19bc03a87c1039e11d470d8de11bba14bc3ef90771f6622c43ba876f1dfa3cd411186471daa10740e280310c622234278850f0a06144c33d82571cea183c09b8113022a00a4749809f0b4a188e2a1843e826f3ef43e181370126064406d452b801a19bc03a87c108ea386c6f08ddd0a56100c20284591e5614bc3ef8fb30eea1dbc77e8f3504463b54018863103be0b3c39887330f521e5431187070dc60a745d650cb801a19bc03a87c108ea386c016807f0fbe3ecc8488ed504463bf43ba9074a12318c482950698c96012c20e452b80ea0034337843a898f0cb400641f19cd600340f8832d8dd63cba195c4751c36111c230807f0fba1f847fa88770852131c28b851d0bd6432c79541f188ea386c006866f009e0cac295821d050207c476a80310c623ccc789843b088201fc3ef87e11f6620dc0ef835b056907c6025800d0cde087414e828121c60d4c0f88381069611d470d832d1e2620ce21f8537103b1dd4795452b88ea386c027800d00ea3c4c226865301061f747fa842b09561bbc79241f1801a37846ee8281053a0a641ce84751c360034337832d1e2601d4884843b058211040f8906901050cb6226865301061f8483b883711620acc33d82570c5607ca195c4751c360034337804f1bc2377477e832b04364424871829d05323c4c00f801500e23ccc7498ed510660e7417482cd0c3207d2195cefd08ea386c006866f009e37846ee8333065a0cac749852b05020a64109839d103a42440258ed4a12300ac23a8e1b0c623ccc789843b0882424240ecefd08ea386c02788331e2610ec220881d1daa00c4318909180fe1f7c3f08fb3106e077c15a82cf07da0db240ec4751c3620741798e3f03e23a7c834c25720d120ce23a8e1b009e3ccc76a881d05e638fc0f8825710653cce329844d1e6514ae1998e9306560cb4006866f08ea386c027821d003a005403a8f13089a194c2958ed51e6700c4755c6311eb514ae6f08ddd0a56095c4198e3f103a4242419c65308ea386c226802d012a3a7c81587df0fba41dc25587e91fea22c479280b505d619ec2428f2b0c5611a420c452b83e207cc179861704aa0e7224ac6230c2e1cca006cf33001a3cbc4198e3f092a14ac76a8ea58c62193c74b90529d3f00b4027807e8a573aac7958ea520ee22c424a88331c7e3ccc0068f2f0c9e11d470d867b0a5618ac3178f2500963cd474f85091e26427e22c841a9d573a943ee885b1e6611d470d8eab1dc2426e02980ec9d573a9483b88b1092a3ccc0068f2f0c9e19ec315862f0eea012c79a8efd05f6088c0fa4e29844638a2752c4950a5f11d40418e1a8a571254799800d1e5e193c33d862b0c5e3cd423485090a0f012c20d4495801a3cbc7528e93092a3b543188506892b11d470d8ea51d2601444198e3f0882003479784531e4a))) (q (ReplayFast.packedGroup 6 0x1e8c86acf3f03493e8606e8fa0a1a7237c3e050d1840e0a92867c5a90aca17b2866c6490c8a1e5a369c5d30da51e4634f85b50f21432e2da888a891b11ec24650b38bc61e9a854c2131ddd427e3e48612a13b1ac43538628a0e30f3476ac5d71da941be1e6879ea0bb2374418471d875a1c743c646898bb20f6439e86891061415606480bd005140260f082369fc70b041844fc18b2a128a7c7c64308353dfe42588da9ed31cdc0aa834c9e93177c3e04f358a2a3cbe2cd84a2891311ec2444f2b83f20c9a45fc3ad117e1e32792c64708313c4e36f83e7054a01b41544efd91be1e82770c4e9025122064058880919b1f644664ed58e7a1e7a751c3b30b721a5c3c74e9383c20c1a73ac4e50a9539ae3878308897311ec25c4e5580da00a271fc8db10a217b2714c22f1f21386e35b8de181a209ea6efc3d90f3e376e79f81a2975b19c421b48cf8d9a1e8245fcf7f05c9224647188899e8a217243fc39104ed21be2d887150f1920ce2ed87c090631c5474c48139ee61e32403c87f09f11fee1ee82a88fef1d1c3cf47c187a61b4e39f879e8d9f0aec42446899ee61e7a306c0f9055114be43788068a23222447444f78ce22292252c4830b49123e024901288eb055439b834a88cf081c151432d80e610e2195c05308961984040900908590a56233906e8357013c03d400d917e00320b1c06b1e9104d633082008167405c829409385020c4428b83ee801b003423a8e1b1e5e06ac76a8093009a014402980551d263b847898e290cde20cc77e409381263c4c00680b302ee116479780931e26058c73a81ab1daa003433680b300de1f0423a8e1b005e0cac3f088370fba216c09a8f2b0ede1dd40258f351dfa088c17d8ee11d8619547e3825706222eb415b41638166024c789800d02ee3cbc0b18efd0eea1164795416381263c4c0b19077001a19b4059806f0f8214ba0b1cf2f026a06ac76a82231dc2195417c8047105220e47e3831106ce0fb47618257056d024e23a8e1b012600ac017802d1cea38fc0d58ed50c963cbc0b182f9091e142c369416383563b543258f2f1dfa1dc4288414d829a07da049c4751c363cbc226865307fa06ac76a81350166003419587df0fba216c7fa9111085a0cb41758f2b052a41e4770806d053e088c2538efd06221dc479a80b30126067c0b14093920203ec4ea8093119d0a560d58ed508ea386c797844d06561f74196885b0166003414a8311094e3b844488efd020e3c9425283fb06cd129e03688bc852b06ac76a84751c363cbc226832b0fba3fd4329832d05d63cac42d842d085644443ef83fd026a02cc00686c31e963b8403682231dfa1dc479a829502c742a40b18e75022614343fd4295850203740cf8eb902b20f5407d8813012620c43e181c905290cb6797865308ea386c226832b0fba3fd4216851710b602cc749832d1dc23d2c83c831105020fbe0d3832f80d641740c0432d816601ac23a8e1b1e5e113419587dd0ca63fd42168517001a22f414f832d004605a407d432d816601ac8674151877e0542195c4750102386a150c031202e42420d5c4751c3606ac78980551e663cba0d5c0b3035603fc71f41ab9e5e003433680b300de1f0423a8e1b0062075409a9091048208ec40f88bd20ee0ccc03f80511d2504de82a881e826b04dc23a8e1b001a02cc1858ee100a604d476a803100fe1f7c7d981ab02ee0cac71f909105410cae07f80b2863b18c433d42a188b63cba0d5cf13001a0cb405981351daa00341858ee108ea386c0298f32826f02cc00684751c3611040bb8f13089a04dc797417780de20aa09bc00d08ea386c2238e54826b003423a8e1b026a05dc220882b1e261134223813682ef04d40bb8f13001a20ac025864b08b611640fa8f2f1e561dbc79a82fb213e3bf20bbc135016637846ee832b1e5e18fc18e82a107de3a4c25382e905e6012c0f99031073a06ac1978176894f0cac797863f094d0fbe15084751c360fbc73a802f001a02cc1858ee107fa04d402981c7022a02043ef87c301263f12150c31d08ea386c1f78e75005e0cac797863f001a198c059830b1dc2198409a81cd00a637846ee801903ea0ba417d82f305423a4c09484e901021f747fa82eb21663caa150c023024e1c343148693073a0a840d580fa863b11d470d83ef1cea00bc00680b306163b843308135063a232c140860d004613da306c00d01660c2c770866108ea386c02983ef1cea00bc04087dd1fea10b428b885b1e960c4418e8135034e06021f7c32b1e5e003409a80b306163b8402383ef063a047c33084751c36014c05981a7219e3e5c28b831120e10cae195860d1cea011c17c8e4a8c1b0cac00680b306163b8433084751c36014c017808120ee22c428782fb1e6a18bc33d450f8c96129e02581f486570034059830b1dc2198409a84751c36014c6f08ddd1dfa0c741958e75005e020446587dd0502216c7fa864b1e9610b418885170ee23cd42878023094e06ac0c0450f816613de0d380fa894f005c0508fc103e90cae281850e826b02cc035806f1e2604d4797831d001a0c2c770832b1e4a129400a8e4a894b11d470d844d0cc2014c17c82fb1cea3cd401784618c5e020483b88b110bd0cae23a8e1b016601bc78981351e5e1134006830b1dc219840358e9300a60cac4148f4b01061f747fa82eb085a) (q (ReplayFast.packedGroup 6 0xfc05886250d422b048808c67178a3a5c4158c5f175e18d40ee8fb3115a1bb46358653089219ea75ec09501693a5e3128ac122022f142208baf0c6a11ac22b8c6b18be194c74b81dc978b09941c2839704f6168c2c884a322ae318a058c385072e09ec31286a11582440413285a30b2200fc05884a318c6121c0888baf178a2eec0bb8c5f088a1bac6354bc58c6a11bc22c8c6b18be194c42f8fb903b902c61c2839704f618943508ac1007e4404132802b175e07540e2804903ba11a44158c5f07fa2f140838c47012a02c25e2c05b0df52c1e3768c6a8163312c1c28393102e206c3de87eb016204bc0968a15141214241864ac18d4218940158ac1178a325c336909b194618b48a68b07103e10ec83b8bc98882020a5e2cac10d4218940158bc719462f14223913c978b00ac02a807f0fbe3ecc8a68c8b0c6a2c1e89c8ff119152b0635086250056426c5608b0700aa2f145e38ccf22820a0414f8d4b0cc208044118fb303ba012c6944bc780aa18b422686531eb52f1602a802b178a012c694852b03b92f16316844d0ca63af474f4b0780562c1c1328bc50fbe20d41598281228206ac6624bc58b4606342cc85910b3e063c7d981dd1f8a3892583c66d08ae10ea560d09b04ca18940158ac1090e367c02580052122206c40f883720ee0acc140914103563322560cac10b461644251909b00f21a84312802b070a0e5c13d818f031604445838d9f1af605dc22080fb053e350c029865520c52c1e1328b071747110422981771b052c1e025818f03162eec58380fb053e450c5a74b079a3a360c09bc13721212b062d185910946426c13280790d4218941c2839704f606240c5841f22a22b04583811101ba45542238bbb081611dc3018bc50aaa2f1c2d985d521fa0f541ec8ba30dbe2f228aac055031a063c6cf8f331f8a00128a8c055090e367c0258f33000944fe02a807aa1371bac35046cb831e062c14f80fa8d431a8414086250d96426c880c03f1885426e13282b3106a3ecc0ee8baf809600fc62946cb872e0e3435082a505520a04312802b229a44e436586351fe225ae40d8837056520e619990668d9700ac2d185990b22167c89c909b056620e483b808300f6110402a91008d4318948a6913922a245543508c530d96401c68b46cba29a455435086cb18a60e141cb827b0c4a454489c802b031e062c5d7909b1f3244fc8ac87e1106e454c4b5515b8baa43f28acd1390056168c2cc85910b3e06ac03d8cbb00aa389476484a3000a455e2438a10a27f00ac629909b048234a41998cf900a201ec327862d0b4616642c8859f0fc241dc41b88b122a619ec65d8441089a440682c8e24a137193433a86691a3a34a402a862d089a3d6a5d7c18f03162d1c146896b81f632ea37dc107188d1a863658625229a454434591390c6a077440d88b70d42121c41b9153056e063c0c586fb01f6332237dc3ed0312062c26cc4d903811b2e8aa8385072e09ec312914d22a244e42c885990b46167c453802b1916310c31a8ff1102e216c89f86cb2136323a365c68b191618d40158ff11f6622b440b91112202328c334822b1f32324c64581c500360e141c980490c7a320c182862905b21bec4b58b9f0f7e195c3658cb30e962eba880c64f0cf611042268455192e327c0248221087a348c6418c870a2e0c440289100a27f0e141cb827b031e062c89f8b46a2ab00fc3125153851a0aca8a8cd31195600ac0ee881f20ee00fc63985a30b3216442cf818f031606ac8a7c0fb1f7545360c6818f1f89452e334821ca2930a2c5a350078516196c02982b3200e0802312c18d031e3f14312513f851a03ec63f5139a29244e465346258c4a0e141cb827b031a0e340c78029039e0a948a091472276452489f8ca6a293097c1328d2ca28f451c14682891aa5451e2d185990b22167c65f914585163eea8a0c18f031603ea89fcc8f18fe322c1448261227542c60c6818f227d1896858818d031e189413082651f8a322a831c18f031603ec1409062a27f0734014513387960fca312c385072e09ec8a0818d031e00a489f8957011e255c31286210c4e06340c79132a27f063c0c680290c36168c2c884190dde128a858c385072e09ec8a085a3031a16440c78ca71a9e00a40e6861b0c4234b412f8957228a361c8a38419094642c44118fb3212244fa8a3c6250c42189c0c6818f011e44ca8a2c43b2287117422d823aa163063c0c5866100c240a410090b119a545060c6818f039e00a289fc6ed1b8544f63768c9aa27706340c78967005144e61308c8aa26f19d403a8794a26b02bc0ca51338d0a08ec0e6802903d618a2897c6a50d5e18a2297c4bd0b5602bc0ca852f091944ae2d68f650f1d0c961e3832507e644a64238856a24b1e2434885a4a24707440e782a2a24305ac0b88028a237174c3c081850b5e20f2889c24f055112362d5848c8d471ab43518628a21f1c843938628a21b174c3698fdf0be1442e30f86150e651b4e1e986d2a20f39240ce40d581aa06722cac59b0b2a153287ec1a321f720342f850f7840e0a9a86ac3d921a90aae32481f6854f0aac1c582a6911716ac71f888aa1e7081c101c203054943be2d6885ca1db13b409447a38bbe0f643a387a2a1d701b410c50e987b2177c3d050db8c8a07ca735c12b1cd540ee3c0873f057640ec3cf47a382c2) (ReplayFast.packedGroup 6 0x230a4abcccf0512352a45ecd17051232ea3f4c6d5071a0e5c151834f070a453413a80110fd218844b3825f118634723f4c0110fc706340c7803f00511b561c6839705460d3c0088c97191e31fc144818d031e00fc35080290fc610ea1a7c34f00220e5c0c6838d031e1b2c15186d5191e31fc255828916be25e404580288dab0e5c3658385229a09d41a7801100f60e341cb82a30daa06340c7803f00521fa43739146907312ac65d47e992ee1f8e04789588dab06340c7803f00521b54372914712ce25e412f8e508dab0e141c98441088a110c7c78d291b661424285825f1b9633b418682df12d11b2e0818010869f00440c6818f069e130e0e6803d00510d3e6a18c9b00220e5c1c2838d04ea001412f8103054633241448b47011644ea05ac18d031e255c014407d85b62d22028c7e9016900460288011069e22f403e42218b460e5c2cc838d0b22167c0c7818b054a453a05cc4a9098501f66518c6b1b3e360c02a8447005a06340c7818b1f8a34a412f807f01661f843038837205612ac88b8cce80a30d3c008807b072e06341c2818f0d96073c014802b117a328c6358d9f0c863f1402482751a5233b412f805100fa02e46d980830fbe1f847d9883720ea0acc6b482811a460c4419983351a12373c28f87e281731164507407d890a063c0c681cf005201246768fc51a520e141c9844108a2130421e84151b6614242b58dcb061a0b7c5d540519946063c0c68fc51a52097c0e78029009233b46cf802b00fa11446d982211a12014439987070fbe372c3f48fb30a1202e40ed8133142901f6651818f031a3f14694825f039e00a40248ced0056062c03e8d0901061f7c7d99075107235a203ec67500fa1ccc18887e11f3220dc861407d80a2045403e87dd22221b5245ec6f100f51bce03f901b01d91406029850101d91b2e7df841f069e00440c6818f194631ac6cf8d4b005a014c3658dc71f8a34a40888ba30166181c83146cb80a606340c7828b01da209441b82b304be3f14694434f869e00443798ca31d92371c1cb818d070a0e340c78457117a0aa4667828d1f8a09d4694825f0d962d1a1a7c0110de63b241cb838d1b0641ec1a74e7f831a06240238e7e869f00443798c6b1d92371c86c81cf194601ec0c6818f0316190c7e2849700520124880834f1b66112c6ba80fb199d0d3e234834ea20333b46948055005a1c1c6e550d99d9200443798dc719460e5c0c68385031e352c7e282751a5208ec12f91488de71bcc03d507f991e354c69f8d75197d41ee08382a8a01734c468e8f9d8cb240aa7cacfef01693b26374807a9b1f00c40168c8a835701548058f2c802301ec6c786e91b1e004422081ab18c6111409b8c5e8357063c0c680111f8a363c2208453089a326c83f80051af642440bb881f199241dc0d54d8f831a063c7e28f33002206240c58d8f1886314c631825f2122113c40d8c67106e0adc1f686030381363e22a8453089a366464d907f1b4e00146bd825f2122206c40f883720ee0acc1458d4304421ccc6824d3985be2d22680c02d0b4616642c8859f1c4a362c6bf825f2122190c24b84151036207c284883720ee363c15987330ec60a041458d011b261f9469f48bd872e0e340c7818b01f63e5482c46cb9f3a08ea1a7c509082904de0bb8110802334e409b818f03163ccc008802d069e4534365865300aa379c8158005095212ac6988cbb20c603ec14f8d168d9719e42d185990b22167c71282a11d4a014c02780511b1634fc6628d01061622f41998240869f34e409b8011031a063c1a786cb1f8a3492365c2a11d4a014c0278dbb1a8e1b2c666434f8cf206240c5914d08b2180c0e083fb21b1004664f907b229a322c31880311d9241dc458867b0c9e194422c8cab069e14d40084ec980fe01447648c86a0f706340c78fc51d293cce37a807a9d2b322c64b8de780aa3cca6f1c10718c5231e03088c69aeb02546adc4b31d2934e6621807b031a063c69c413780f606340c78137188634e67e28c531d4a1b9c639413780f606340c787750ede1da47e2834f026e32bc6ba8d3505423a94029804f1bc6355c66c833511790d3e6598d3905423a94029804f1bce356c3658cda826f0fdc2898703031e06347e28643070a0e4c3c9872f060a1b9c37a81370106193c2d185990b22167c3ef90771f7a22c433d86311916001466f802d1d4e41ec71281150ce233e42a3834e826f32ac09b8d30a1ff43fc337866b1ab543fe6f386731aa5426e02a842ca0331a3c80e4f5b8c862eba764c18d031614dc0bc4e9783da09d25e2c64308d22ebe24b84189583180c1fd81c08d4306340c790fe8c4b1874360440d86322da2205c46f0d0d02c6334868680f718941c2839704f602c4653802b009600fc02491391a5a31bc678840b081a1a846db87331a1a2b046e1808300f611340298d870442353a560c02b0e66343482f913f1b0d1cce028807a8d43020c0d5844b08a211546698d871b463b246e1440d994e1f7c3ee87e11f66216c41b8ff1212241d4303862b0c6e370c6b68dd70d4236dc2068d87203208ac6a782b300a640a4140914119a51a862d185910a12105437b84a2881b112c507440b807e31bc0258d2d005610342058bc90fbe1f747d98ff51fe2076c8488637059e370c6eb845b08de361c6db8f2d0e661c0c6ee40b18c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc3ef87dd0fc23ecc42d883710ee1bb46c384c91546353c15187f520520a246e1860703fa0ad4159845b03be0aec1d183c704b22b2c42485af10060652551c18d031e073c03a80288ddb0594696803111ae334c027807f0fba3fd4255902d205621942148d4f0cba374c28b8ddd09870cd484544638312062c560432fa02e3fc20b2c18d031e3f140b286ed1a1905960b28d8708c60cbc6a7815511ae130c66948d782b603fc65346ed82ca361c231832f1a9e01ac7598cd289870e5c1c680dd09560a2403b82a301122fa20b2c0731a1a01bc669806918de0134231832f1a9e0e5c1c6818b09860a8c1448af316b610cc5b0816102c9130e6698d0d08c60cbc6a7815b194e010c2618dc30caa42bc6b68289113e2094414883720ee0acc03f8257005e3b0c17c8cf0898734346698d4f072e0e341c9845b04620a8c6b6834705120c5c5ed4463865e353c8a6804d098631bc223845308a23ad46c38dc31b6e343403790c919a633c4017846304621ccc46b8d6c88c718fc23144c3a29a11040ad8ca7008601a46c384451b8608cc76680d11ee10cbe1978c6f00ce130a197c32f031a063c2238d8700ea3f12197d14d009a01b4033807519a631bc6c384ab13f6089c6e18653205d056e0538acd19a62fc46f1832f174a31bc5668cd30976029c73f8dc300f600b4029807f0fba3fd442d87df03f2071c2d18591014e128c0c4818b00de01ac6c38d0d0dda0ff43308f4b085a08c40b0815b15f22a8c05587c29cff2e94637802d00a601fc3ee8ff510b61f7c7de81f9065e2b3466984bb0b46164405384a3031a0e140c7818b0cf219547e38fc51f6e41a4037806b09e2361c23b8d0d0dda10b473f850902c2056c6788dd70f2e27a438b8138865f2e946378d2d065e370c2298e9d1a9e014c1504e9d959a334c053806d00f50cbe5668cd3014e0cbc6f1cd4f00da0042197c32f17e32e9463780a71d6d0cbe5d28c6f00a618f40168acd19a612ec2d18591014e128c03f87dd10b63fd41978ec908310cbe0c5845b08de361c6db86611e963a7421682010622343428b8281065d2e965668cd3014e378a261c18d031e130a566c0a71e6631bc56684ab1b0e01a403d4acd9e6e353c06e84bb0b46164405384a3072e0e140c4838d04f60a8c1448acd17e202bc5d24f379e6631bc053806700f53cce06e84bb014e01e40884eb78976168c2c884a3088e114c6c38dc30c7a3adc764c01500f53ad6223845308a2361c6e1905f1b6d3a56149865b095e3e7a307c1c7217a216c10081fd01d2183c0ab87bc9ca3177c0d14de380c601ea6b4c06f228134e64228d2c99db011c8584c7780da03ea195cd8b1a1e354c1958dba98e716e41d9878e98b73ae4621cf4307e52fae5be8b5b01ce2bda5efcccf088a33125d7c4af0956362a5d5c0751d692e8e2dc878e969f168c2cc85910b3e33247dd84a919892c1e2558b5e92f33a5465148e192d642423f4c289168d1f8e2238ea68ddb353c6868d871ada368c3308447215d1366008804d18861364623806d0dda1f8c63782650dd6315c37d8c728fc71bc437646fb8516447c07646ed80221364623806f18be01b462b866100d6313c621804d004231ac376828b18e61bec6318445112a31ec33587e30d1e421463b862f10be22ac42d8ff51e9610b4188851721151f8e00884d9188e01bc62f8c6b0df6318c222806d1886168c1cb8385031216440c5827b18de128c1328487169e2eec11f8ac108ed1bee26c86fa8ddb311c0368c5718d601bc62f866100d6013401080150402209442d88371156446463780f70dda1f8c6f1866110be20843178c7318ee1a3c33590848fc7317c222844918c62f1463346ed989e315c62f8599071a0e4c2cf8c7b06a2154c291832317bd180679b813889b3037426c86f702211366008860118be01d462b8289009a06240c58c6b0caa1f8c88a83ed09b1180606e81110fd218043768c6707fa310c04a8011002a0e5c1c2839311c2088c3258bc508d2106c853827b0a160c240fb48e1802201c46278c43009a005462988e1189625660c681892141238601a825f038a04543de8817212241d4635822b18b522f657880e716a11fa606e81110dda319c6218011002a0e5c1c2818907262f1423490a3214e09ec6378c4b18ee09944228c53061a34e23f1c0dd022118063768c6701ba004402681890316315c3308289022218040e083ed22291bb606e811100221f8c62b8071189e14742aa85990b3e107c2a58c43072e0e140c586ed051a31cc374827b18de099458580e717991bb600887e318ae01c462785550b32167c20f854b0dda1fa428e8c43072e0e1413d8c6f04ca285a3f4c39701ba0e3437482a88ddb00440388c4f0a3a15542cc859f083e152c3768c7309662fda376c01100e2313c28e85550b32167c20f854b0dda31ac22484d717d51f8e008866118860254026902911c220a425584b310ce318c63987e3085a42ac28b8c7b0dda31ac3b78fe918ed1f8e2248b068657147419540119e66004236ac54d213102d6321803f08da2eba008c011016a073c3f146cb84be001205ac6cb01691a8622e8176869f168c2cc85910b3e325c12f8e24816b0d3c1c28397229a09d4008807b0daa1fa48a386e5117a00d412f89572122206c3f58643007e02d40478419090a3af4662803f0d42) (ReplayFast.packedGroup 6 0x32ac64188c7215e18bc6498709195d0846008804d00fe1f7442d907905160044026865500da01ac687832b215e118c6b841c5802201346518d4b1b8e00b437940eb8022005426a80eb0816360a075c44d042103a66518c87191e32cc22688948167183c008804d00f602cc0748d83198a325c04a82111d3e1f7485e81c501d60a342828d8a838b004402680150a0a0712108c453042235ea0e2cc97198a01ec6c58baf1af6084480681c520fd08462208428838b0a3403d86451d3e1f8441b82b304ae07cc5e282231afe1dd46af40e980f602cc3078011009a0054074844d0ca607140388211005a01fc81587dd20ee3fd445884c3196e0bac66682a1178a2d3a150c04d00e232dc4498cdb0ca601ec32286c30d1e0a8480e853310bd130e008807100f612ac25982a11a0a1ba468742a18ca60134216851700f6008444982eb09860a843748dba898707e487f807b1b4e36bc34790851b561dc42618d62854300545e2807a8423194c226807b18fe321c04187dd1fea10ac17584ab193e2f1464d41c5889a0044026807b038a00b463f8c8f118a3acc65586e91935071603c801100ee194c226804d031601fc3ee885b1fea10b428b81c5042232fa0e2c44d0022013403f87dd10b60712108cf4d1e950716329844d205612ac03d87f520fe1ba46a140e980f6333c6518011002a102c6ba86e71b8d02ce3078011009a01ec1cb838d031640846c784d500fe1f7c3ee8fb31fea0a841fe821105020a8c1098071041203a46948ca3199e34240e280b304be02543e1860715e2056421640e987fa00440268d8f00fe1f7485e8ff50ca610b46f38cbb191633e404a80e902b205844af87bc8543360c1a7888d1a39084600882a1009a363c03d860f09aa01fc3ee8ff50422194c815852f1bce1bb2297c07900f61ba46f38839000d0846008807904760844038804d1b1e01ec30784d500fe1f747fa80211a52328c6678d09016635d444986371b8e373c131c2631b951356008801509aa1134205c40b088e367a26ac4411b06325c22984551af61ba468042a1a042183c008801500f201ec0c581110542102c1a78cc5117a2d1a205c44d08962f146d942a18c1e363c20585a30b3201e40889021002201340c485910b3e01fc3ee8ff50c22135415086ed1c4913565588b4716b6135426683af16c614bc5ae42a1a0420044026818b12f20a8412f88bd199d1bb665d88651a6118466c78b512016097c4bc440b80f2102a307c01100f201bc0888011002a01ec22b8f5a8c17115c21445338c5e1c0c66c45058dce01ea264cf930f1d10a624b8fb6881701ec37481108653350c1448cc88307010c0c142d78a260ad63b78d3484d301244ac41838c8a09cc0f94165821200420adc0fd002100e600a80390021042e220807e80f7056c6d1807b021a329a03dc15b1b4601ec2368c6f08d236dc0858d2d031e06347e2802d08ae361c02a846b1b86194c22080810fba3fd41758d0d00d601c466984c91a9d042e0ad8da300f611b4637802d021633c4024815b1b4601ec2368c6f005a11ac6e184691b6e05943b78dd682cb042c678818d0312144c0a5410b82b6368c03d846d18de11ac6e1863108ae361c02a865308d236dc2208c410306437c3ee876f0eea1da47fa8dd71ada377484d82eb0a2e0b5c8208d4e80f7056c6d1807b002a05940858cd300de018c0358d8718de3434226844b1b8636dc134863d2192429c653841b19e2375c205802d09e20454696863705be0ca2085c2b51a9e059403d801502b6368c1cb8385071a0e4c06e810b1a1a01940398c6f1b0e11342258dc31b6e09a486490a719e2375c2058d2d04fa0c3416f82a3051244e45cf440ba19209a41cb8385081609ec422440b872e0e141c9823104f60c24761410b80f600540ad8da30816042c6378031005a34b4653864b0a65042e205807b002a056c6d18397070a021c0858ca704f600d469c440b88160ad46a7807b009a00540ad8da3010e31bc2828ca7012a0a24214450584d214cc325823a8853183c305440b81ba0ad46a7807b002a056c6d18397070a0e341518289021a09ec4229139168d0ad60b2807b009a056c6d1807500ce361c637844d0896370c6db82690c7a19a486490a7194e33c46eb802d0816089c3838d2c82cb01ec00a815b1b460e5c1c2818b02ca31bc15a806d00ea01c46698d871a1a043413d8ca7005a3a7c04a87df0fba3fd4282842913b914165a68845227110a61fe804d041a082421487c30c2244c44ba442982ae05645ed80e708510ad60ad8da3056a041c66942b59a9e0594637807b056a34340398d870cc213260ad8da3021a141465342b59a9e0594637807b009a056c6d1810d194e0a240168e9f012a183c3ee416582b6043c6d1407b80f6056c0868da282b705940ad8109194d059646b8cd318de013c0b28d2d0062132403f82b50fbe1f746b68fb31fea003c6eb86ed1b0e12ac8158865085219746e985171fd23772376c1651a5a31bc01888d719a6013c264807f0fba216c0ad8ca7072e0ad4022838d1546353c15182370fea0a245ad845b1b85132646b8cd3009e0594696803102b6329c0228441088e114c2288d871b8636dc31e81f1083633c428487071bad0ad60c7815b194e01140c4839702ca0e1413b80db090a34b446b8cd3009e00c46208183071a)) (q (ReplayFast.packedGroup 6 0x177c6ef482387723a4a3fbc4551c811fbe2b4908c8fbf016481447c7880220ea271c40109c50afe0e582be8f87072c3e342478392091a23ec3ff08f9183e1d7860e8b23177c2c8452f87a614ba16bc3b305ad04d603081348e3b16c438e46238cda188a3c8c3b10f2107c602481f08e0f017c44944238966196414684228ddb3bfc3b1876b0ed23bd2139c64504e5084632382108d1f012c422464188e63dc221ec075087918de0258ec28c230f647a088df0bbe16440d0873702aa1532307c5b72269181e2db83f31ec644d2300c5df11a63d0446f81a30b470a34874459187b21e7a2b9c3b30b7220147a281931cd63a62299c2071ddd14be2eb87f68637177c7a088df03420c6c3cf45278ba617c2282c3b903120334400858f033913662e785af0be113566508c9f0b49130e29381a089370254019860088cf17c4231cfdf0f3d11861ef8466885720442f9440b87220e040f08276869f0a94154809b1ca90cae1dc887f060d0ca61d3886e85af16e40ca42b587d23f9a139c04304e607da150c491093a1692131c223033108863209018842301242b941c5831a063c075415b8a6a1d6a059c015087501ee8088200807301ac07d400380f6000c05984d9042200e487c8c5e807308440598003038a318c0ad8c470072319c26c807b031a16642cf818f083e12ac2218eb318ae073c0228827005201c4627854b0a3a1a145c642118166000c0e2803909b201ec1088477104d084600180b318d6056c62384d900f606240c782111546315c14487f5104a128441b80db04ae0aca108c04509b107160598003021a13620adc003016603fc26c40b3816603a6031815a81670e341cb807b0072059403382a3010e01a40598d7f199a351c05a8289160e3662059c0b302ca019c043806500d2043c2cc859f0072152c1c683970546110403d882701d235ec1948d050a3a2d82074c04d00f6110c2278cc5192e34fc6c180950dca3a546c540b382ca022404389f6807302cc01c806902c902ce0598459007102ce00180b2807300e400180e9016701ec41384d88073059401c80b301d201ec1c2839300ce018c0e28d3f198a1fd41448825106e0acc32190831ffa209c12b834f0a1607cc0fb822f06110716059810f00ce018c2cc85a300f616442cf81c5199232fc22288210dce3eea0e2c0e90166043c1c68067072e018c1518065009a062c0e283fd00f611146a18d050c863ff441381c70fea142c64d8823218a33a20e2c08717d502ce059800318d6043c0598d83000631ac1cb838d1b3e05940338063038a2f7c15189570956021c5af41c580ce018c6a58eb3199d040603088c481d3135c07480030202315c62f84d90882318c75980ff188d04060848089002103a6074806702c903a6059800309b2135c6358c5f0ca6073c220807b031a06240c78c630c8601142508029083a036c026806d0a16095c1398c471896314c255803701d102ce378807a800701ec3788002800f12a47ce400380f602cc0018441104d000e0598003000d03ae0e680430051001e03d818d0312063c32180450942209c20e80db04ae09cc6948031000e352c0e78aa30052360c026806d00e201fc6678d090fbe1f747d98ff51fe2219444986371b8e373c87f8262800f00c403c805300fe1f7c3ee8fb310b63fc43038637113a08046e58ccf050214240808d6908ed000e0598045016601ec2508003154603ac0598189031e036c12b8007111a207c83b807f00a6013c07f8cbe800f01ec0c7818901b609cc5518d1700a601fc3ee885b113e001c83c40eb800602cc03d8189031e00ac018802f0c861284413841d01b611641398d2505ae337a003c1c5050235a2001c0b300f201ec00180eb005600c40178007097612840c4818f01b609cc66f8643104e10742858476800f01e403d8189031e128406d8273000e337c321841d178a144c15a8d2481d703ac022807b0422128402a807f0fbe3ecc03d8189031e036c12b8273111a1ba4002421180f606240c78d7b0936040406d8cc504ae09cc0278d1d00fe206444640eb808a03ac3ef807f00aa013c07f8cc481d73ecc25d807900f6168c0c485990b22167c0c786430942209c20e80db08ee142412b8273111a389469a80550ca61182074c88d1fee10aa001c0b301d2073c00182111b16193c03d818d031e011401480eb009a3aaa108c07b0312063c02a8653205601fc3ef8fb30442011410884a1111a095c06d422180f612cc2548de7008a12840c4818f038a036c08082730009000e0e7807b031a063c0158003006208440758d5b1caa0712075c5a3031216642c8859f031e03ac71242118312063c0758d30838b06240c78cbb01d7128413980da81d303a402980b301d6071400a802b00fe1fbc11041c581d6014c03d8189031e071424d80db020209cc66a8d3100621fbc03f41c581d6362c2d185990b22167c6d38eb301fe3eea075c05300f606240c780ed0df620a412b907700fe00ac25080da81d302cc03c807b0312063c69f8d5300aa379c68b8645030609cc021823f03ee036c17d849b1aae350c3178008816701ec0088015009a183c059806d00d6141407581c501d2323c69f8cfb1aa600b43298ea700fe350c3ee8ff505d62f146a340e9802202cc036850500f6183c07581c500d6013432a8211005a00bc64b8c8701d2) (q (ReplayFast.packedGroup 6 0xc9a888c3c10739368e3418da2a20f028c24151018d2e09e2367c3cf0d9d411e0f286bd04f130261ee83b7208d300e39f884297ff3024601835917fd30261ad835718110b8609582e0a1ff081c1ef8d56a1f30aec17150e387be3df27d0c3cd1f41437e277870c864b0aec19250d9a1621e82192c3550649434e3c382cb073943167a088df1a39430e2ed8a889867175c2ed8c32a17b0e8485450b9a05e3de438e50b18766238c4758f55160d42be0e681cf047142ae0f180d704f1352e1eb8d4aa1530f34851c35b07e540ee42988df1da9211e39f88469e570d6c5324e1d82aa1cdc3618e1c908f0f4c1ab82bb030e177c2c888392076239406e8243108e3cac15150a1848607e41514ac587c62b12846c8e30b213906333862887c30f84720508b87be081c1b0908b102a23a42c890e90e6e1b0c101508b86c20f642ef8e51034241fe06e815520f311841c885329eab0ecc7aa507584260a8a831c2c70739417e31f81f4a0bb3d0446f847507223472823c2491eee238c4078d1ca0833d9c7b98ed49e9b3d347b3502f875616cc0998192a05b0f1c1f94f77876616e44028f451eed34761ec8d1c92bf0f444af502b91a621727bbc2d71eee1e3a448c5b911223d22814c80503253d564028f451eaa0b7474c50218c761cba608c04300820c12607d021181e3042810c73f0e8230f2421c84310a5406e3428240a02f05bc15a5011877a3a7c3cb500d8612011c183500b807608da18dc3d30636200a7fbc5df07b206827f3c3bd0e5217043cb4e5187b239427e2c47510a53f0e548856714e5334e6698a64886310c423b40c3849e030c7274fc187e620243e04fbf8d8603741534fbd80e20a9a7d0cd350f413e7e0e881cf05493e7610990a900d60a9a75bc3bb174a051475b4ddba1d20f642ef8dda9f330c1475a81f29f27082c1534f718f1242e26e3c8df1b8e1e041e881871e82237c728831f01ba212412182a89eb705bc0b48028863f0f4c2ef8591063e06826d5cdab10053d3646985db21a5315e3c38c569e870aa4151866f21c53cde2df8fc281ab171c1dd80d49e67139428a856d104d3bfe28885249deb13b42d24d5385820f846a94ec98e5233224cec99d00513b0e7b98d689d6f3ad486383049927324c25144758bbe0f647a088df08e93ad6182864906113aae1f083489d4f01cc0be4979858225e274fc3070c8a329a74ec3b110dd3a56649839c9d27171435987969087237c2c8428f879e237c421828f109139fe2f381ac9cd73d4c74c4e558582354a720c5e702e606b26f1c6710eb1377e3eb88e89a7f1b5c69f4d8f8cc6363a6eecf6307e5130e2ec84c29baf19f437c4dd380c6019c15142ef87220bbc13b4dcb8bbe0f6416083491b5e34c639b81551a61371e36190e89b871cf441c4db787663d52696c3d90bbe34b48744c0f8e7a303a6abc3d91aad36be16083469b57176c77e4c978766325a68bc3b30b72345a6d3c72d060d368e33f86289b1f19943d34d8b8ee61e326c3c12b0609360e33287589ae30ecc7aa880b20b935b62ec83d90a5e05846964d6987ae3b526afc2ed0739355e12482a31efa03743618d571ca1356e03390e29aaf3cfc87444f589ea1e3245ec6b11179354e0b9834a9a97237c6a54ba58b862e926a7c5b5090e1e3a6a5c8cf15111b961ef8249077207841af820704ee3df43728238992f3d5474c812b192d129e2f483e9094d350e1d3878c958b1d4c3d345858b0a1e7a3cec3a507462b12147c28f0f3934fe352869491af0ee446b83049a73078413c46e18dc23f7265dc6b704f1129e65d84a7175d233e2ed88ce9a6b2c1c4754d318b2234b679f81a088eb164423a81a09a53074c6514d25842a3df2684c3cd1a1134768748fa11ca1345e3c78f7905ad343e2c48fc09a1b1e24126839c9a13234c46e8d0586362c1a64fc0d9193d3406387882299f7029c7e7437b85722122147c37b051e0c9a67cc18d05863d5a0a0c5b9076633e40c940d58282035267ccf791d3133c62658e2e99d3145466fc70f0f19312e3588c4a99b701c410e4cd98e5a0c2266ac13b028200a2669c35914a9333e3878cc98776411a662cf4303452c661e483cb163132fe1dc839105da09d265dc7e5115201b415a44a7894e22a403881ac996f0e441c1839701dd32ce54b816113cd32be1c88383060d32ae162870c994f0c1c184804703e5328e161802899433d040d14c9f8b8e067264dc1830619325e387830c96bb1d445ae4c7f854a31fc1544c9388fe120412a4c8f87ce1e143a8874b01df3dbc077839c99170f2c1e38b24990f010c7664c5f8792317a641cf45065131fe03690e298df078411d4c5f878e2f8262bc2c50739314e46b830c989f0e747b7824d0c51312e0f78278988f011420e4c41804605f25f8c0a104a92fae0f6827897bf0ba41ce4baf8bd20fa43d34ba5828a06725aec74b0c512d3e1e38f64960f1f641f94af98dbe1a1437c4acd8bb2068a560c3cb03452ac61df80d904f525e61f0839c92eb0784205830492bf05844acc5d90341255e160882291af0e4413e48c785da09f2198c2c1066123160f08240917b0ee40f7889f849209da449c6d90dba18a243fc5c7220d0536020814c843f1e0410f485f8caa1502422c3a7225506ae22581aa80131114004483b8ca6217a246c4bd09191cce01787329073) (ReplayFast.packedGroup 6 0x167466187610cd6040c7dd4cc38a2e10b40818cc6810b08bc042810319850216080885b010a040c66e4bdb844a04045ed903323c21e241cc838f0f0a19ac8f586e2a067474481951e1844a08bc8f04bdb844a08bc69e91ef23bd07ee0fd8bdb23df19c48f34bdb8202216c8f7810317b547be1128d4100b640ce0818cc083f70894080885b03f6040c5ed8d4100b633025edc7f500c2331a0fdc10303f51a86047817683f71a841128399071e0a8c0fd808f144907ee0fd90328d430e541c78225045e0d24080885b0f120e643c286a105462f6c81987f5051647b466b50338f121e14660828d23da3552350c395071e08941178349073240cc5ed86a105492f6e0478bdaa06708943c48785050240cc6ae828b1bd247b633686e2a06708bc81991d58ed61da46b3503388ca40ca080c8ab045e0894119838f072a47546b58d4d23ae361403081010e6e225418c80850692342c768882910ce409428b817b034e33442558105821e3682080c233044a08bc45591d523ae36146e881010cd6479a080cd4d1b9204044108cd1020a36828f5c103054547a633586e2a3cf1e243c381cd0c9618a28ebc233044a08bc8eb51e3851628828ebcd4d1ad61e241cc85a10f0e0e6c2cb838f0b1e0e540e6864b08ba3fe43148dd1069219b418c82a51b920a2c5ed51d58f1216841cd85970b1e07348ea864b1ff2475a8eac03d23c647528f2c6530caa35028f1c7890f0e073432586290cd6475a8f0cd3d23bf1dac6ae51d7a3ae47763ba87691af1475e8eb8d671af2420c8edc7631aed475e3b891d723b31dac6e051d7a1061dac6f551d5a3aa35843b887751b22420c6c051d5a3aa35cc3b88de521061dd46de51d58ca619ec315862d0c5e474e8e98061104203b44148867204a145c05a877523aa11c484184191b5a133c2bc40b59ade02d46b251d59b7202d46ce51d39a7a35643ba90831a9147467fa885b0fea35544328d40a39f09847f8407b80b20a2403d4e2b84c238aa8e6c6471e8d01ee32a807aa3770f342d691baa39715942d48526a39320147a2885102a7054c74c51c786b240b2873c36d069520963ef8ebd0fd620923aed0e70eb915de1888576a38b00b403f51c3806201fa8e0c05300fd409633090249a6b34d483751518ba6454483751bf8bc239d2231c5d308c546f643985ee9e8f16ec2b58f4698a70ee40f08c52a3770e9c2938467113222847a287d92373350c3b383f28ef31de46a151b790fa13e2333c667086d46d62fa881121511a563548694a3670f6476a50a38742428a8d8c5cf0abe17c28d7c3ab032546b6036914a834b0f640d251ab87ae119a5dcc3a5177130ce2e98c32919f0f5c46750df8596437a311c0730c450e161cb80030d2e0e1413d4f9f806200121a7cf9f069d1546035855091ab018446a4bd987a62f626eec3a51bb9434e0c690d28c030f243004efd8ba63bf42f84be3879a0f241e38be2a30f073c8c34edf860e39241824e599dbe39641458e68a3530ec43c651a7875e06528d2c3c507392ee61d78bb89bbb37740ca4b438ba617542e78b42a347142418451a19ef2432a8cfc80505ae029c1dc827b072215ca79ec57305ae0e4479e48c9879623228ced16b0d0d466e44c85f2a33319d431451978ad229da623c4a1188d16362cd858d0a2945468a888e888c7118c2f94efd9dfa225a0a5c5d320dd048e091814aa31707348c551958b921e5a8c9c3cd043d46461c882c118fd2ee61d98bb8974b0eec5d2517188a63a92736c4e91cd906062748180858b0b148b84979831625e2303c3af0c0d463e35a8fe6a31b0e940ca518b83a209da8c4c1550a9d461e33a912e9c73098412f8e38a2cb459437c51858c7618fc18351838c7a106a8c0c3630f75308e2d685a9184545fe7c3878ca2fb0f6c1ee8d2295c316bc2d585a915c10bbe1dc82eea2f70ef4887879688cf174c233516b839a45aa609c569182545e62b48c2ca2ef032c014517585820f8c1a34e6d858639b2312c6150c4945ce3958306a2e31c8c75f516f8e560c328b6c3b90611313e1dc8c4e95d316b42d785a915d145ae0e78236a2d3201430751679e023c542268e0ca2cb190c20a4c478c86311a579caf315e92b1e1d283a3074e2b1a87dc5d521f60682662c3cb1989458e2b289c697bf157c2b28a8e85e70bcc5ef50578f0a0b0482b51618b9e17c28afc9f306b227d28aec39107060c328acc55f0aca307a8abc06b00da36ba8aac3a3074e25c2651cf6f19460e728a8c8510be53b7e14682891dbd187e30f86150e59369e0e681d31b4d453e2b289e29b4f189c30d8da6a2930ca41d38f64a28f17541e5880d8be620340d15143805a2f1a8a0cc43034544fe2b28a60a27b157c50b513b855e27ba579caf3055e2bc287ec5d5079643f266cc3090e063ad466c513990a217d2880c5cf0a49310600e8c409a3b237c7a0824907be34725d1c3b3100a3d1416b8ba3014e440289acf730f1d32ce6598a54859b192439741f583ea007c30c82cca263074c013802102f20d4264fc3bf193d44ae2f390869e570f7c82e45859e56290a172c3a105c90a3e46f87810b0a0a3a88fc3a70f1d446627585a485c320fc170511789da04a41ca85a49ff319c47fc51158d6e2ac2849c61f2125387606e8e1c9a630f7c10383d90bbe14cc6988348864f0aec1e3902d2252)))) (q (q (ReplayFast.packedGroup 6 0xe6c2cb858f039a04043178d911b7e3fe43b48dea816b1e1c3c18201016a182c6c8876f1b0102d605a844108ae217c6c440b58c960e641c3858f0b3a141c417851504f602d20fdc08310b622ac41490770126195403081cd0466192c4128101112a11a41b181fa904b014c316862f104a36446ec8453238a11644138cb082030404229867a82031e242d0839b0b2e163c6be8dad1ff21d8c6d8408380a6024c03080830882114c22a844d02022f141b1805303f622763fa80ed113907ee0fd8fb6978b1fd4076889d112b225431b489d9b5235f40bb8cca912b012c1cc838717b92096316862f1bb236b43058d9084671e1c3c18200820303b4080408380a6024c32a806101da08cc04182fb05f2379467a862f005e07f633d904d2381020e02980ed0c9619547e383110f1216841cd85970b1e1e140e681fd1bd23fe46c680830ffb1f747fa9103204907f602980ed0f0e1e0c3b181fc8de7192c3c4878305f607846ec8cb109421b02119c09300c219540298fc723ce19ac11980830cbf19543c387830fba41dc7fa88b1204a19ec3a0862f040237aa119d1e70cd619b43c387831b2a1d8c6c8820185f60b320fec2cd1bc9024e030823100ba07346368d4d0466024c379804b23ce1934336866b1b0a374444a8d0b040220a444e8cd10ffa07f2100c05320ee219c8e28f2d194a0c846da41fd80a61e243c281fd1ba2197c1008fc705021b8c3368d85104a21a43f391c0904b209481241fd8f121e1c3c2866b1eea1b8c188828103f91bce049823300c208c402e832398da0bae6a680531b9203b44149077238a329402188670cb60734325832120e636d46c28ebb09660bac6688d0b0ffa1bca049c23300c208c402e8c6d1a9a014c0498dc901da20a437d907704ae01fc0178cef016b0be431b409380c208c46d082331a9a0c8c05a80928cc30fec3af4093a3ce08c46c2866100ba31b402981cd0cd6374444a8d0b00961ff48e080930fb9209628b8311211d1ff6035802d005e32948228cee864735343c48399071e1e141518cd10dc63acc3368d8484671104030823100ba31b46a6864b23ce141c7db864d090a0c8c1198d850896111c6da8da10a1620bc2148ca50c3e37141328825020e3342119c50700c208c46a6805d18da163c2ce8bdb0c6e0bec17c82330a290c8e8f3864b00c208c46a68789073216841cd8597071e163c1ca81cd1a161ff46c28ff90cda0d446e882a51b920c8c8f147fd8882141c025823100ba31b41cc8787070e1e1422584471b6a36841908bc50a1609ec677861f0c6e1ff41af85011ba23dd46e44bdd86422f1413d46f39a9a014c3798dc897b7479c3368dc904ae401a3efca4b06b2296a36ac5910bbe4352350c7890f0e390230fc02d005e321229bc64b0f0e1e0c082409390b63fd47a58201012610b227bc7850eea1d6c29c8d80885f1e0c3b191d51aee142430f4343a346141a082c5090e5904066c08dbd016b19b48f3406180ba08fc33f91e680bb0894117805d08820184080810509ee02d41ca838f068e165c3c2859d03e3152c3ad40b5888200f41c383950686192c28390830a160c240fb80b503e2358205ac3430a16420c8f28395071e0d1c2208399070e1e14222875b0a2e10bc05a8d650d2e0212217c7711ab233dc7f08d12826b1434396410580c201741178105026a420c196c32d1af21dc46f5432d8ed6476a0f8c7711b2104d609a91dd1b010416080805d0882165c2ce86d5020201a401e83990b420e542ce81cd0212040c05280290252192c0f8410180ba11040808105046714dc1964105845e017422081011cde0184082810100ba11041178e6f00c208cc227810f1e4107ee267875e8203018402e822f03f6043c0808d81089e35f20fdc4410a0e142c220803d07320e1c1ca864b0832420c1848e1b03ed04d62248105a3b2359a080c449088a043c6ce4085905e09ea030c22f044a08cc3c28d6b1a9a02146c280610cc2040418883191ba2479c3358dc901da20a4433875b0a2e10bc2548104820304046a68d8507320e3c1ca834923ce19ac1528dc90516043c6d084a9145104066c28d4d07320e3c0878da102060a8c668828909562f72042c233044a353402e8441045e0214080828b051237240bb8cd08203040c6a68d6b1a160c5c1ca838f068e0e641518135021e040209ac7890f0a47b2042c233044a35341178d6b00ba11043c48399071e1e141ca8e6f1ba20d2418c808502060a8c08791ed020336846688dc9095e2f72042c233044a353414582891b921a84668405d8466017404281fb1b09021602e82330202216c1128d4d1fea1e140308661026a3d2c81280ed0fbe0a0418880850a2e42546e441fba3ae01760808ff510b608bc1128789071e1e141ca81fb068e2f6c32a87f5198601743c385970f0a167467f8cb900c6337468a91ef1a06152c030876101da19ac6884cdd9a0e165c2ce87370632435c2a681ff1a060a2c7da8d1099871fd432a8cc319fe32e466e8d1506323d2c0ff8d03051611940bb8d1099bb1e141a18d0300c204d481280ed0502145c84a8d10998719543c4878500bb017481a9081040203b46b98d79050247a20fdc1fb0c9a479a0fdc10110b61e1c3c281fb17b61fd47e38311010a330c33885470ec1330e7fa885b01da3f1c18887f50b421e1c2cb858f0f0a) (q (ReplayFast.packedGroup 6 0x34f230fd1df00a61dac37d8de884e70174347825723ce36246a8866d00a61bec6ea4007883e12ec8f3864b0f121e1c1398669203a001c23b805d0d1e12ec7178fb6800f197c8f382730ce61e243c3864b203a19a419087e1000e14266f4876b1ae5001e3f084bb1052017433080070a06142430f8c470df11f860e3805d1b8a37240c187e31949198602a81c70fc600243178b588cbf107c25d827323ce19a40e3805d0a1e1a3c1c387830f0a0e5463886b71f6e41a423b85710a12142c3dd83fb06110c86301866084e720a48f382730cbe071c02e83210cc619ac6e28d4d1ba2060c37488d48643071c02e8321038e192c02e868f10521e243c381cd104237546e48bc50d6e3eda32fc399071e31646368663054a31d4254828b0cfa2fa2139c82904e6197c62c882118e9197e33c841f23ce19dc0e3805d10521e1402a865f0aee01fc01687e1030622522bbc7dd0aee1ff23f0c8211959197e0e3805d064335446aa81830fc63242139c679038e479c02e866b0642197c6a88d5d03061ba40d58d4904e61dac69e465fa3ce19ac0e3800d1052197c8e0400d8cf2192c02e802f0dd2060c0068cf30ed60b446b7465fa3ce19ac02e868f04ae20a43ee87e110b63fd441b8f4b204a0adc1ac87410cbe35e2374c64b00ba00b430f82d119290c868f3866b00ba143c63e876b18ba0bec37441c78976479c34b8ab119ea33dc55a8c6100ba1a3c34b8399070e09ec41491e7156233d467b8c6d0c5a19343c18785083e0c8462c8cb90cd619ec63e88ab01a2071a190ccf50d2e12ec32587890f0e0c8267bc05d0d1e1a5c1cc8387021209ea67ac05d0d1e1a5c1cc838704f62ac48f3864d105210bc3318669197203443204cd7895612a466b4cb998c231d462c868b09520a2c86e8eba95631a5c65c8ab0992b329465a876b19292ac625d91e7156210bc55ac66d0df12ac602e868f07320e1c13d91e7156219f40688fb6956301743478399070e09ec05380790976479c41487830f0a11dc37c8fb70dba2ac455a8b7d16b62e0c5c285b9076606546ef88ce99c70b4445a4cc385a2145265cc603198632e4896805d0a1e0e1c1ca90690a12142c330830899bb0e641c3827a9987180c2bc8cb98d2e12ec02e868f0b42163c65c80d1094532e67db856d20d107f632a81fc990b0a2c4654bdda11235425edc6eb1b192f1e3b1876f18fa020c63448699ac20e3c1ca86650cd236544348d4097171dbc3ba8d768f7f19bc371474387ae16b4233405b80b612ac83e41c79fea216c1fe81c71e9640943a187470f7e2e7434c8b8a978b19f43144b5980ba37640c18cb0912b20846ea48778f0e1e1433983350eb121a61a48ff285a3011c168486790c631846be84511b01218e4318c65088631a2431c4470896367242fd00518ca11346be48298882209602e868f1f6e0e641c38e1a8fcf113c2218d848c4b01743124761885e073432582cd1a9a01745ed868e8e0f1e242d0839b0b2e163c0e6864b0a0e3fe428486f39bd21d8c6f246e98ec631e2030cc7518b20e641c780608c7f016437d462580d23e42217c1cd0c7e1a82030c2a505162d6202ec05d00c2088c11381cd0c9610ba1f7c6731ac20fbc6c2442f859a35846c291e70ce60fbe3b58d948643407437c42cd8f121e1c8cc40938a72024a05ac66f0f121e1425586e3053e312202ec061044e017405a8c6d044631748f386730ed631f205cc5070a16468a05ac0610446089c1c38395016a02e4220844b088e141c6da8da10a12142c18488948173018411380b5044635ac02a87890f0e192c8f3901d0ce637246e882cd10c621a443b87e7010200b40178ca519de02e43b68db481730c842858da120d2121405c42cd816a018411391e70ce637443c487870c9640746e4820f0416193484d88650e0e145c66883ef1a1502d603091e70ce602d43b887750ed6370429b8dea816b01848f38673044610bc6bc40938f0e1e1433983450ec1020e3c3878501690186041806101260b346a082338b2e0734325858f0f1216841cd8ff91aba08cc3b18d58859b479c025805d0106316403080930462107c02a82731a920b3423b8d451c5a12a46aa866b0ed23572166c08300c2024c02e8c5904e63524166802d005e3244671849904221dbc6ac42cd81060184049805d18b209cc6a491e704621e1c3c18bc71aa2125c3b786251ab231bc16642738c9609cc6a28469105e10a464891431aa109ce1198d590c5e113402a91e70096002441d8d55115622c43358ff520ee3574383807f19fa00bc67182f90a164122100c7870f0a378a041c2011156216c02e80610106024c1198c790ec61dbc63e8c6904e60c4419b906118a109ce3c3878502b63dd46308eaf18e9080602e80610106024c32a87890b420e6c2cb858f0f061e140e6864b046631e431787630ede19ec63e8c691ff2401463285ff230222520fdcc65089e31a205ac6710a6a1d5a041c0610126020c414907710b622ac05a844d0466219c812851700a6471442f81fb0ede32c4379820083f7024c2d085970b1e167437481fb1b7209cc26a46e9a3ce107c049806104621e141af86f30eb618bc3b18677107600343748db083f722540fd883b0c5e32c4100c2731bb107ee6d28273193902d6041885b1156024c32a80610f0e1e0c0fd80b50402182e32587890b42) (ReplayFast.packedGroup 6 0x363413b8d89051609845a3463b800e347c11a8c610062014c3788d890c6a09847f8881710b603b45ed43378b2e16746ac863b066e0c842a5463b8f0e1e143328756826b001c3c383870f060e5431d8135204135663c387851b0534f61e185c91c9212443cb4d15849211841ef839d0a66000c0358697229a09da689c3df04920b044008cf9031e0e14608802922ae41d2688c39107060c12685c04b0d1e3b2c72548e184be2382063c0bf22ed02ee06380ba9a0727d467fc35b13e133f6322901899ef00648324cf58dde0442679c8cf1e7e3ae2678c3a12369339e1a98f2a99bb0e948e34cd78e7a41ba408c5af0a4e20445e34cc381f20f943ed4cb9895e3bf2306c3e50c1932563ec83df22660d4c82e4c85a1fa0a3477e4bc7874a0cba5e2c5af0be52d661ed8b58972f0d747e64b9587ba3df25c5c0cd04e92e1e30f86d296b30d748364b078e2a46a255bc85d0abe38fa3e8c7d10f1d2ad60038261000922561cc889495633dcc86548d581f20f8209ac135060922fe1e9821e916344d487448af81fe004244ac00704ed22261ec8efc91030ebc13281949053001c1cc838704ed1fde1df87f68ee30f9c3b8482590220fca410c4bd0be51ff644488988fef03347b647f5a05e220427e47e186b61c5c1d3885d117e23741ba8b068f23033c5d247718dbe0aa23b0c6b5113d1d767a991328e6744cc7a987908e0f171c067819c8d970f3436546e987860672330c3b50cc11b2e1d0903b2151102e20588228cc73d8c0c9466185820d74184465f85820d741ed83468c7f12f4445462f87ae3bf2312c3cd08cd187e7ef85ec8c1717842a446099ee60ca22bbc5e10a9514de1ee90028a6318d48e744f784be38f224bc531106911c689c88da88df42b427d446d8bca1692235c30304f111a67ca9052885f179c0e042eb85d636da214d1a10c1d0fbe0e481cb10590d0e1fd919e865f0f341f94323876620147a28d4f05ad0bae7bc8c7285a31c3c095814084e71a5c0538d1683bb1b2c71b41c78c9e01ec3fa84af0c121d720c1c05500620cba05cc25f006a121c0ee8fef1d79021613286fa81033c9428a405d8c6220ea006c04b000e2a8c89b4007801a001c0408d9d23ce017428780b91aca0bec6d6876f0eca021205cc76d0eea02166d886651b41020602e864b0d1e0e641c380850172020402e850f05f6140c8f3882908da11ac22b818308d611b404091e710521db43ba86ef1ba231b433982ea83071e146728d6b18ba35848ee86731a7a15dc3fb408180ba1a3c0c1805d0172140c0068ceb23ce19344148fb708da11ac22b8c691b6a36040178055010241dc458867b0c5a1bd46dc40b980ba1a3c00680b90c960b442c7859d0a2a41a40c1c499092e337205cc00d017211ac0c18d6b1ace1dbc6bb4183a3ce060c339866b017211ac2368829064600343b88b8b1b7d060e05c846b001a0e6c6e687731b6902e602e83870c961a3c1cc808588520212006c05d0a1e0e1c1ca8321001a11a405c400d8306001c0068da083070c8402e850f070e0e5423790c90685003600385371b5a0c840038d6523ce0174287868f070e0e5438783090a16141c834800d1b5219ac080c76b1b61003633c86c319e1001e02e850f070e0e540038101001a420c2858321061100361f78785001a1d6c3c2838f00ba20a4287810104e60fbc8f38673001a10bc23891e7062219c433981c71052060c6c48ed11aa1060e02e878523ce19ac5c98783172219cc08081c70a1e0e641c78183174a0a9455b8b5f1d8631ca238d1e707de19cc3358671000e017434782570206335c6638d410c7e3632217cb7f172e2e342018b87097a2e540db8afd1b961d6a006d1e707de19cc335867104e6003400381c70c96012c41485970b3a152c3aa842f1a7a35844108d72885f1dd43b884f723a636f21f7c273001a0e6e8ea91dd1b810c661d98f6518e509ce08080070c9601742c7859d1fca330a119cd8d1bd2146c6de4101a0d2192c0038ffd038e017434781010d6e36e2080c64b20d200340e3805d0d1e1e1c3c1872d0ede1adc6ec400d800e071c02e864b0d1e163c2ce882508e611c46e2800d1fca0b4428a86b720d10036003882508e611c46da800d1b0a479c4148d6b02023534339876d1ba1040686b88211ba219ac6e4400d88ba1892003c64b00ba001c13982d1063200343b091e70c9a20a46c28ce70cc619a40178d8d190a3502006c31900ba192c13982d10a1e0bec00384bb23ce1934347825710521e243c381cd001a3644673862f005e07f40808d41115e22c480e883720ee363415991530e660a046638d03066643aa006c1cd0c960b34139823323ce19b402e850f0632073432585970b1e1e242d0839b1ff209cc17d8007038e12ec326868f04ae20a4029800d00fe41dc458860b08b21bec383431980ba143c13982fb000e318463c842f178e31b2139c00723ce192c02e87890b420e6c2cb838f0b1e0e540e6827318c231741668ff90cda31641a4806198fa0c640304273800e479c13986690cea0fba139c00700ba1a3c12b91e704e61d846c28d410cc6014c37d8d8c84e7001c0e391e70c9a20a402e82730306187c64c8d611a8200b4465876b051636543358d8c8c3f19e48f3864d00ba1a3c12b864b10521e242d0839b0b2e163c0e68ff90cda1ba430f8d73190a))) (q (ReplayFast.packedGroup 6 0x19a41168d5a8107190403dc6f10945014e0008007070e0e54029807b01060c1408480071a560e641c38ca504ea097c504408380f6014c0038d2b020604240878cd1194a368405c803504be37140ed881b0fd63af4242848e80f735ac0038d2b05b60b646e68e4919dd018e1a4840c80a7001c6958d6b070e0e541208063060e373416d80071a5626645a4826104be014a031c0070f0e0e1c3c183951c92191c182872e80a732944138dc4800300041fd86050ebd01463c387830c8e0412005c1fb08a611546ce400184662664000803f00a61a5c4139013090a1b9c03181370b42165c2c7859d0016329464e81c7089e13540419083196a1d8c658400b87320e3c15280070642002c0028d2b089e2652005c03504be01ec6a6828b0df60acc0058051106901ee1a9878300f6424440d88370fd6205c42d864f04be00d414580ed174e07fc158800b078e0c6405b43219b9236a422784451b7a363404190830de5071e6528c9d088a3262031c0530f12266432186e7104e000401f823307321e1c2cb838f0f0a04dc152832106d201a40328063204e19dc0d681c7087a1cdc58b8ba117de2fa441c825f095e32721b4c23300a6209c4cc86e7000200fc09b832107320e3c1528f8f0b42165c2c7859d020602940e3843d174225dc12f802906d204f47d1436987f62f943c28bef0f062fb41a98369162e2b2c1ec85b91bb910f6146805b1981071e00380051a5634640e38cbc883f3e5c1af873486d30fec0db875e8643001c6e48d33195a3a6c6aa413784523e6a029c00100a6266408482cd141d014e119800100a604da05ac2b719a1014e029806900ce060c1cc838f00c60a8c2cb8065133216740438321016a152c5a38b530512331a190c0870732019c1c780630546019401f80070f120e1c3c28395214e1be437186150cd6106c1a8850b061a0da209bc233026e000215bcccb088a331a0c1cd4d1a8211146a24137a18208a401f8789073216841c7858f0f0a042408184a30546106430a86e30df102d603f82610fce36e203dcd45089e0c846a4405b8b42165c2c7859d05124512029c03f1332001c2d085970b1e16740028d2b00a6389402d844f1a4e020c8418d3b0ec634da02dc59d0b42001c2cb858f1a56014c71280691a5e18b4048822900f5014e0038005088a34bc316883b11563fd402d8cbd00a603f41664053800e34bc00285a10b1e03f42518c8d090e2eea000c9990466001c02982b7083e00040028d2b1a5e315468f84530c5a20ec5a686f9115608ec7fa805b026e32f2000c0070f0a060c42f863117862d3411d843d115a22ac7d98ff5111a00040188c6518c2002483e80b518e910f621e8d7d0ca60c7221ec05d063a1cec43b8d94830736846e28c6d1b0a18d42238182883f0adc4cc87890f06190c41386c10dce107c6d08c6d194a36143f18dc8883f107c00387870f0a217c4b68bc3169a2ef4897823b0c9a082c18e8ba1115a1b347d990911959107e003843c856f001c15b88270dce107c21ec00518aa347c64687e31a65107e12f8ca5188a379c64c42b7800e01fc0fe82b71a5e37146f38d88856f07f400382611a56347c229862d20d620ea09bc7890f0a19bc14f86e280a708cc003865500a607f409b8d2b04c237120fec00718aa0984638413784661954029807f000e114c09b8d2f0c6200c40fe8bdc826f01fc22980070c5a0984844807b9a3201ec37c8177197901fe55a8da480a7107c003807f026e0014632803100a6223209bc655026e05dc37c413780fe266409b90891892001c1cc838f04760a8c3f48c58826f001c2298b4d211208ea03fc1370caa001c3c487851a5636846e28c6d0c6a00c47f8881b103e22dc41b9077056e0acc1f6828100fe121488291ed1b9101fe022841700fe03fc668407f800e34ac018804f051201fc6a68451087a36d42b5875e826f195409b42cd800e0b344318d2e859b098412f8ca8826f04dc37c4053902e216c0298d45039e0b3432389670ec636b2029c053113919564cc80070f121e1c3c18643104e1b04373918704762bdc32a8005193a36a46a2828b11c119561cc838f054a19540038c591a3235548b88c908cab001c32a8b61132631546998c8d08a60a2c01688ca932718c412f899318892d865a68b4708a60a2c63a4af7800e34ac6368ca51b92353412f90069333001c1cc838704ea209c44a49958642349a4c9c453006207f24b3cdb110ee3512119c7890f0e08cc0e786690c7a18a2431c265191908d657b8b8516b633cc5be423384661bac37b90e10642001c1cc8387071e08d437882a504ee259c63a8dbd1b522f6c228896d10c5259e00389671326349c6a48c69066e36e24b3c007000a35144b38da49327001c4c98c5918aa31c44b3c28b04c2259c4314993800e11444c98d511a5e0a2c32d80531f4e470a4c9c863000e25b44bb826105163462431c6830d4118ee13086fa866f0984803423386421bac19b863b16be08d41cc838f054a16742cb85490f121e1c3c286f70cfe1a0c4318629132a26644c989770d9a08ca5afc59d0b2e15240038399070e0e3c37586f10dee0a9413b8b5f1a8a35246ae8d55088612a428d8c2a96bf2d4c5ed828b16b62d7c2108b6097b7001c69982611ba92d4e5a88b4d08422d4a31dc00707320e1c1c78d1f1a8218ec37586f1054a) (q (ReplayFast.packedGroup 6 0x4d60c4878307863dba069c9090e2e24f2060c3df04920aa40c483bf073a0b1c16481350182034c01442218dbe1e9a0e2c2071f99010611083dd076a0fb41408257049233e4020822d0b3e0e4c2cc838518220c14184834f039a07840e28d130dd6374c112904b046a06fc06880ff021a0a8c038855313fe08f4133874116ed099e4fc84bd13f508f66cf876b1ac508d60018c7b1b9e364c22686530a824054158422d84420f7467c8249076a3dbc62b822d046a3cec0f7804311260d3a11ac22d07ba08841248cf90dce01141a7423385524064151422d844220041ee8f5704920ed47b0827503da08b469480f31e8508b676586e7207e01b45ca4041849208841da83dd008232fc1c2839c80830344020422580de01d4151404187ba09241128f3b076a0884176839d038a374c0f0918b1a26010467c834f01fe0434151910904d23edc3758476844b0f741108249008233e41124221876a0e540038305060e144c11042258dce0d3a110c3b504420e5400383070f0e1e0c3964221872a001c323830684330b046898787000e225411083068403310c0d041ff844a356a0fec2510d2907ee2e7807c83e313b40b5854c83b71d3c3a48628838f3b544048bc683070e9c2644135849204d20adc2490fb604d61518f6d19fa09d2087c3a50cc62f1a082c8051e8a36dc7ae878c820316cc09987f4816b09b4138839c812701bc21c408382360c4c3e187ff02cd01f62d485f080c7238c4748805102a068c030cdb709360b5a02fc5e104fd016e0228c47083a191c3cb4053813e120a028c43b0c3a120a005c00b1cd212ac788400b895212bc72f400980d2230a000c3950f0a0e3c000800b0012016c030805100be014c33c80070472040c0fd40619cde0d1c0ad405b80a2017c00080530012016c031810310be05dc030845302023592030c0070cf208e41ca838f0692018462e40639a8a114c0818c5880b70004003800900a619e411c84bb03b5014602f80090016014c33c8001000e0e643c3838f04720a8c028806300b633041468d550dde22cc29a818280b71e1c144805b0dde22cc29a82b680c71cdc000800b0aaa001c1c387830f0a0e545b38b65026a0c1c5ab871700c6180c5b140638b5a174c23385f106de45fa028c0510659017e00480530cf20004003823913ed01762d685d30fa1002602986790002001c0048241020a017466d866f01061e145c28b5b21122df43668d8d1a66379c63a405d80a619e400080070012090404181050b2e0e3c3c2839500c601b40d682348013020c082800100a6002c844807d012604240878007001236346998cad1b52071c02e4009800e00240028ea51939002600385a10b2e163c2ce80091c4a32346ba8103197900263188ea51932322402f8008812704140ff407d83fe024c844810300fa02d428441c7915a3ecc84840b5800e071c45680b51f66347c84881091931071e003831d1a761dac68d40b5800e22b44558fb31fea219465e909102123202041c1050002014c00581fd021e422433c80070b420e1c2cb858f072a16748418999060e180c08481f10ebe071c05c81b5020602d4100825f010508065cf8ba901ce2c020ffc7890f0a1efa0fec00100a6422433c8007048207ee42f900503b7266400585ff0aaa000400383870f061e141ca80510dea0c1c0f880b916e22dcc5a48b6f059a174c24c888b16d90416029908907320e3c08281db10be1bbc83d41f18a1615ea0edc00100a6002c33c8007020a09040e785550f121e1c1c387830f0a0e545c18b850c062e042d685d3221a17c45ba8899042a3d14314885d16d645cc2bd410580a6002c0ed81050aaa001c1cc8387071e1e0c3c2860302121d7c13a8103036a0aa436186e7059a2efc5e08bc3160a16b444441db87320e3c37781030551041614090890cf2001c2d085970b1e167408481c711c2020e7128445000901fe01f841680fb19443278de880c739141a58218801f237c467400b8016014c000800f0f0e165c3c2859d11a20e6a007d0890017014c33c8001000e0e641c38395010608f4082800b00c601f400781db18aa31e43238e490dea20bc1828c4d18e2311413e807e83b7001c1cc85a1070e165c2c783950b3a11546938dbf0c8e392437a882f060a33ac6dc827d09aa01fe16c8267169101f66b3845518b9018e62c84551a91003e0038395070e1c3c1838679047a0e3c0078c5518d20b6c224806318c239bc1a38c51062e2da2007c007072a0e1c387830708aa11346938d81006201fc007807d102e39bc42d8df71a0d04d6724830520a1041600080530cf2001c04190a481db0d5481640838002001c02986790472020c03290c081070e3c1ca83470736165c3c2859d040207c203fcd6705b636fa03ec395071e0d246b38d49081a3702031cc7d18ba0e3c1ca806318b1014e0298001000e1e241cc8787070e1e0c0418105204203b437b86f104ee04d403e807f219202e203fc00707320e1c13b8b6b169201fc22381db04c2438468f41dba1c2362209ad16b1b4501f60038c5d18aa07f403e8c7881db000431e87890f0e03b2082c0070f121e1c1c38395060e461409a80ed81da1a8431486690cca1bdc433867f16be21a2076c621233902e600380b91a3634dc16e8ce08173400416d82df19c9020e02981090b42163c37b8082816f) (ReplayFast.packedGroup 6 0xf9c110427f87b62e5a0d2c5df0349074e1c581d284fb001c769426d86aa0c9a134c389232108f61d08324846b479c3ca4225800e0bca0e9c399196d0746164870c839f348435f80d9193e071e281827881fb092488a40e9904a17c2012c3c10d7e3782010c0d11975006e47e81d103a6006c1db918b0d2e000c01083f5004d00861db81d1039a09d406683b723161a5c0e881cd04ea029c074401b804223f40e881cd004a462c13c8f3b073e0f041df89151212029c47781c701fa0f24068801b127a061405381cf039a1dfc16b88031016237474c82d505b62124141828501fe390a07ec8ef12fa16e416b880b11ba2172012c02111fa009448a40e991de345c49e40278f064442012c9030d6a07340e8839b127a0f2447783a5030a1a5c0e781cd0efe31cc18c88d311b60d4c3eb827f1b6e242416982d910920a0c1438e7a8043008447e81cf03a2073448a83b7004a14da010c8fd03a207341cd88ef039a073c1d28021004e0f2c172913310aa2e8c49e81d103a607343c183c104da462c13a8697014e000c1b7839d07ce2682013c27d03a2074c0e680270f060f04136918b04ea253c34b80a70b6e000c8d28ddc804f0e940e6827d12a62e8c42a83f305fa08d2010c8f706a607340e8839b04fa0fb40e78021004e074c857916b011e000415b822508c2345411e8eef078209a407e80e902f2139413c85450542190215bc35303a60ee468a82b689330f9c1ce402581fe09d200dc01b0042009c0128ddd06de16bc4ce44698b6a447a1cdc3bf17150b961729132870f168c728428f8e7e0a3a01ac03508d10dbe2db8ddc85fb073c0e882fc86d30f043b0431d87420c721b1c3df06a10d1e1d285b703250bf61f3839a84d323bc49e8909217224b20e3c2fd038e09a215bc359121d09a615b88f6838f24f40e388ef0c36006c013862704d224f417e827f11dd0bf647781c706a60e940db893d11e60f2c8999149091e2154496870f05f90cb6387836e84d31cbc0a48f4704d10bf6402838685ef2e8c407427f87720bda0e3c7af038d09a613f8269028107161af81c485ef074c0e68267860e08b61688304838f23bc11686270c421d5c0e781c706a6099c1a641c792860f3417b81c713550bde4a183cd0c4e18843ab83a5039e074c0e685b905ee123c087870f0e2e04ac4c1830d06fe06dc89842f7879a071a116c8ef045a26bc4c58cdd10a63d044af81b712a908b61e6822d178e214c46f8ed5130e20cc4d2422d86a607341ac8989130e258439e822d056d0b964298f4111be113216fc355057b0e9c5a7878c83b316c438a855b0ef1075e2d681c3874e0d6c3ae885c826b16b424d80df9f0e46c2069c55f21f502e616f81bd035e034c15b80b90c36189c17b872f06ce04d41f183df065a0d1c16f81af11e602e416f81af05ee034c30d86270e5e0adc1e18367026a0f141f183df065a0d8c1a983f310a63d042fb85d50346015c42c885110aa20fc46f870f03860bf449087070256242447e88ed1286240c17282e720de1e8439c873b01be0af40ec81d70d8e427a17ec5ab0be612f449342f78172245415b80d305ee0b7c17e870706be06f40d7870f06a6006c0108027004a12648aa836912a225bc4d8873313390da61b483f310aa3d1449e849b8b5a350a24cc2b701a60d7c16f81bd035e0d4c3948499074623f224cc36907e621644288937125a23cc2ea840c891f39ac1f942df81a61c3c15b83530172186c31382df0e5e0d7c48a893d121e23bc5638e6b20590e4e1d28392889b39447df90e885bf0b7c05c87b503810b7e05c82df12290d1e4b782af12f5034e1a380d305bf09f416f88fc887b17442f8440d8aca01f21c9c5d50b5e0fcc6ee885310b2029c7a08851034617cc06e84bb02210da61e583c71295034e1a382b706a602e447e88f307460f2c899885510b220147a2885101a6070447785fd0c0a180c30389210f6a24f441883191b6e0b5c1c9892c81a70f2c1a981bd126e175406983c30b921e5c1b485f10b561acc4904369926e073c0e685691236023c342823a81a724f42d691491a8624b406983bb06d10e6e36f82a487271a5c09580a71e690e3e2d685f0870f36dc1b7c12b1e8d0da60e981cd028a0c3213ec1cf03a20f9413e436387420e8c4b4434781722452196c94d132225cc679898c84d309a44964321879a3eb4854431d901242a218bc6eb175d0c4e2e486e885db0bb41f942b7a2d6040c85780b9122a0adc47e42ed919a1dea16fc2af12050b364218bc6856f073c15789030dd60a9a112c225121d0ac646f8849050e1e8205cc3f501710a2636680e70f4502e614482b1004e006c0dd81490c36189c3c1872f07f602e448442b185620a241c3878303a6073415b836322d60c1c1828da70de21c3c095814502120b344b8814112910ade14483870f060fec16f42b185120e1c3c182b705be0d7415842df92c6074c0e68307060a369c387812b028a05044a342b786c642ba158c78512ca0e1c3c186210c4e074c0e6875912c21cfc1fd8dd1060e0c146d3850d07350a2614483f903a200840e9816507390a261fd916b11ed09fe38b8715130109f607c82a284db1afc1e0918a84d3242409988ee84cf073c010802703a605e4755817c847b073c0e98fd6846b0f2c1e68954845b175c8378ba311c5089648483551229)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0448887ad122e06e449c837309f20d4c1ad892f12160b0476443718efe06e449c85cf08020ffc321877f037224e420083ff036217c4740891711320dc427d8f450ece1e321bbc40107fe0dda321c8f506ef061c740437388020ffc2f88377112e0dcc1b8884c89f716b41d3837681bf16b406f885c86f3144c690437788020ffc074837706f23a0202dc3c30b92016c189804904221074321839e89f316a41e185c909e2100403e889910fa13ec27c812b0e1e0674623839e8a4b1f9c1bb85248cc304ac33047e78f0210041fe83ff0bae1cf444347e3a1d212bc72841b98f7206e448b47d188fe17f23e1cdb70b723e022beccdd12210cb67a288051b6e0cb474c41b9837224740db88f512521f0c2be87af0aaa1f8c40389450bc2139467986110fa115f6409857d0bba0f2c3f38cf30fa23d0446f81a10b22055439b8933125e163e2f0858e8fa30e94401885311a644cc48287f50fa1204e3d187d0900f159c49747f598e636dc16b8e990d2e099416e80a711fe3b2c48547f1808a228a3d9c5b90f651fae09583468fd310dc21c8615002a10623f3c5610a491f8e2b089328ce319c482c47d18f6a24fa0dcc7b5037224fa3e2c1730ea644aa38cc3cd0a4a24ca080c7190201149620083fd0bae1cf477f8ed4837315f429288f5036623c42dc81b90bb624a23dec359229106e60dc8185079a0e9c3bf840107fe213441e885311a6238c1f9878d0ece41ba3d9c3cd074e043c196848e8373245c0dc88f50a4b1ed42924571874e44ca292c5710f5e24fc29287bd128a1ecc2dc87c3837a23c23dfcf41102a214c47491330eda41ba3dec1bf122d1ece3bf818708020ffc426883d11a6238c6a187650b211eae1d3877f030e10041ff884d10a6234c89987731a8515c62ee89288a4b1494499893f0f72245c3d18571125d1e8e20087150b623ffc19445718bc215c4272857d127e245c1d3861110a644cc8e390bd06a6244448588f905821a146988905055e23fc04788c489871d041e88161098514961fe893f0a4a14442bec7af128914462be8511236514960c385d90efe10041fe83ff107a212c42a888511b6149439e89450f66245c3cdc3a7079646e22b8c1870aaa15bc2b88933125e17643cd893f0b621e8a3cdc5d908020ff43cd85251f0a23943d591b312891e6e39e879a8f4710041ff877f0e2a201c435479b8f5625123cac80f1d711dee2f38e748ef30ed481147638ce200223b0cba5028a0eec75b826b06091d7e7f3872919351d761608fe3061a0d7c86340eb84920e04163827701d63db23acc3df040e0a94172839106a634c21c3cf4111be0e1a3a3c3ff080220f239ac3df21e515f62bf857d0e7a1492354c6a90bf91cce1ac8357146d0d861ef836121e51cb606783c30b921acc7498d0f094621fc2cd859508b2154a392c3cd074e46ec2d683f30eda1dcc409814a8df71b3410f46f38d6e3e0a374c3fb0081147e28f851b1d051b06160916c8d4703e415346a18e8e189234ace831d12146c74342fd8e1a3afc2c5859b094641a200dc01b05f9056e00d815a83b7006c0ed40bb803602ea063c01b018d058e00d81628cdf006c8bd46638036335232ac01b1eb5194e00d8b5c8ca3006c84e464f8036224a326c01b224118d600d86a28c5b006c89746298036443a313c01b10e1188600d90548aa3006c2a8461d80361fc230dc01b210917fe00d87248bfb006c3144029803600a22d1c0b503e50d0602583408b3f292450582af144102e62f0843e803723dc05c8257003516762d685690ba212fc71f885c806b025401a459791be3d042ef85970341166640991b28b2f3da42c8458f89ca15ac2a6454587ca009a0f2c1e5113d087619f8339073907360e68029049e40c4767821c8a83045402b87bc8a6f015c04a87c48a6b0b1c876450d80ea065a26ac53104c225aa1cfc3c323290d0617d8ec0864f09bc1358340864b006400a817c84333f941178ce282b7063482a838481830f7c89182490546084c19280c10fb608640ad86c305fa11841938385073a0edc1cf81b709aa28144da8a0313ea27c45008509879a174c86c44ab8ba2173c5c6439f8492118425589d107be448c12482a30426056c1928327070a0e741cf80c10fb6086436182fd08c20f2c26a85090a1a2dcc4ad895d1566177c3d08d2d08ea16e4474880311a6064c40a8329022a394402b80628a1b0f2c38b835b2266123c4298f2b157d14265b88b9d1f8a42f226ac2490ee11326287827889570f7c89182490546084c0ad8325064e0e141ce83b708c227d2193c3df0492448c1518213064a030423089b5049211841ef912305fa1f6c36182a304260c9406080a701a2056c82a818d073a0e7c1db8771064e09bc16b8ba31006238c25584c90bb63cac2e98afb036e2e3a264cb930bba174457f81b7173512ae50283df1e561e6c3d08737079a0d2c0b48af4864f2dec5c48abd173a2e442db8195079a36aa192c3df0f0e1f6c3c4824905464074358882882b70f7c1c082c7059241540ad42fd87be092415182130f060f0417e9055031a418a17ec3c10f060f7c12483851fa2056a10cc3b904310bce1ad80e885b7350c3b2814a838f1afc0e38d2084db0e8413640b5800e02d216cc5d319ad0ade31691048507001c7d54197800e065a02fc56b00bd07c62f381f08443) (ReplayFast.packedGroup 6 0x3b72487c3cb2145242e3d286f8901b175440649098aca28aa348c691220d1cce4848733149124263998902920b05d40b6802892070d6c51a48ff90ba0e9c38a91c717f923f61d385d110491ac618586bc8d4f1a9c35881db11f31b9c5d74247879a225c68288a0812f0a4404b824691ef162c750410da0a2043247ac6c31df9231e1c888c68d7b0b041a846ab8d7a1aac2fe48c5918a00a2479c7550e9a409a27ec71509f923c60038d5e91df17ac3dd48ed879a0f5c5ec48e58b5a16ac54048d194b20d5452348cd87924522465c71d1529014602885a4918b40c472748c38b5216ac53d470d89d61c32076c3a101d922de2b28a94915b159454248ab83c20da244fc6b5073d22762b28b2a913716a42d58b34912b174425e90ce829f007c00a814e91271b4c529488d97be2a5a1b1c21506c5059e1ad8a40824b0494151401382ce416c009488b824e3a9a444c84319b9221e1ef90d08a8318cc2a04885875606522a0c54122091f263e48612910316b42f98f87219521a64028f3c848f091c43448798b62447a43bc5db1f4121c63c38fd090d7078479d4541916e21a202dc05b0a8114de02d853680c7016c031406180b60182009c05b00251f3602d87cc90d3016c43c461380b6184a433c05b21c91f2602d87c890cb33cc543486399e6306206cc6b701b2343a42fc0d91975216e2e88a868cc319846db48578806212e2bc858c907f100c3f7483d8b5e2bb241dc2c10ae51eb61ae87ac9053431481540eb8ca203aa133c85519b905f61dc81e10582099a092c12502f91f0e2d687c2904b21bc7c3840c82fb01c40be48018c9e0aa23ffc4bd0fcf1b348c947c590a6225c46983f3071e1dcc24d47c3a1963e1c410431f87b21e040c38f4111be0c7c42447ad876a0b043d1c57307f91c66160835f1a61161e1d387c11012471a2bec24907be20046ab8c571052085432844878b72200c469846f910231ca18dc5b707b20dbc18d918c88030e2c23a43ff80b61c5c02b8f670282236c08a81310fae059c16b90bf0ffd0ff640788e30b223fdc0dcc73702aa2d6202dc3ff08de0ffc2aa882503720ff43e287e7090e016c2d789290ba210042f988a10fb215f448b44018fce24a425e83fd07fe1f9c2b48923080624721fec7e707fa0ffe3e1805b0fce16bc0c2840107fe1c642c38e808e331f0c41281b9090e016c3f385af0ba21c644d4898f07661e8c4d187ad130a471c1ac83c710aa21644228ddd1e8a214434b80a70bea12ec6a7899b1f9e20de207841108fe120441ac1db105d20ce0538ddc8f871ea441247ad904a06e43a98173102e268a38cc7190fcd1d1e401889711a60b5c6a785f28e33173c38c41b9837223d2321c81b0bf9121e0dc81b511e906e602d87e70b5e06e424385870c85121e24387ac8b0f1dfc49f4487890e1dfc3a3448780b606141ff84010fce16bc2ea884b11b6161c243870f1d321d1e0dc893e8b0f1f9c2ea81b902561f0c49f448780b606e4419855500b606141ff84010fce16bc2ea884b11b606e4243869718e6161c4cf8403116a265c272855d1359161e02d818507fe10043f385af0baa212c46d869718e61d1c44c81b91069121e02d87e70b5e17541ff8401030a161c4058195014e15542c68747113217cc25d884b11b606e47e7848718e6267c41ac8211351121e02d87e70b5e17541ff8401030a161c40581950e8e22642f984871245209641289448f5b0ff43f341b9833e209402d8191037207043d6894488df11bc3f34833876624fa412c05b0fce16bc20083ff0f0206142e98e81223622641fe8569123a100c4948821124501061ae80408f87016c0c2840107fe1f0a40dc4eb1955205e5d784e50bd20ad4412854c8feb1d4c11047ab8eca1e323bec3cb229114962eb8fa089f30efc066819c80b7016c3f344a58bce19340d64371849a092c252405b91e2016c1fe8371127e016c1b8846f103e14942aa890b09f223d40d88917079a0c7447a85d30f3e1b4c39b89110fea44aa27cc05b0ad224742e9878108020ffc0c38403124616ac4268897104224a2237c55f12650ff62b2892e86e30dc402d43778866189a1b8c4f90b5a17543d581bb122d016e47883fd0fce016c2d68781035e190c47a410d8b86139440d405b86e224cc47881bb127e0ff43f385d311e2016c095810d08de24bc1e185131d250dce269872c821b248c2e987810b560ddc27c405b91e20c4c1fe87e70ba6245c41a805b103e20cc38783730b5625fc40b83a1217a3e8442b86c30fa61df433c810c86e70ff43f385d3102e0dca41ac3c30e0d11be20085a908de01f2086c10d0f261be240fc81f1fce209c5d2483386261724799839e905f179427283e90c9a2ebc0d6912b104b154c2b6817687fb23c41fe85258a4a24fa40fc5c909ca1ca40a2881b8ada145240bc35b121518fe2e8863e90270f1c07443fd8fce0ff427c480787d21d4c72a47f582e623d23f3c1b912711c662e889a68c8710041ff81870baa3a021fec5d507f914461d391c689f703d4078802887fb061c1ff84010efe16b441e8899071d0dc647881b912720dc42d6893f07fa145c27d87190a490ff647a81b912720dc42d6893f07fa1444292c7a9128913ee0d8891689f306bc47a4371837224e41fe840106e244047c2889b22c10dc60dc89390b9e0dc449f8525128a)) (q (ReplayFast.packedGroup 6 0x28f45278a8d06a6201a195c7830b56046425e85e70316122451483c9035e27144c187a907821ad4546832b115a13942e08fe70b4a28f437d835b106609ea195c811221a0d6c52789fb147a05cc19546c9a196283227fc97f1069122608c82d594ba12f452f4287939e183c50e411982320b5414386c9091224dc5188a3313aa174c8a885f3113222847a287d90f3512264c089770d9213fc2ea8287144e16ac21585f3143e226440f886d10fa28ac2b28489145111ae066889f0d6a11aa4c0c28705aa28ca4bbc119212d13fe143811913a9122e16b8c73015a02ac34c869d0f9112262d5848909161a5c053839f06261c3c09584fe92c303345d2446b88d60c4a37fc53501750a1e36482d502321bfc14385ab1506255e6798a78850f046416a86c90dfe145c4b082d50d92046437f8957228e039c1438a3c92af17542f987cf91421f641e490a2850f0abc8a380e714261ad48a380e7050d0cae35a82c110d607841af838b049a0cac1a587550c510a1e1e4828713f6033469c46ff93be27ac2d587ff13c10b5636487cf0f520b542ea89370be622843ec88991e8a289c51883a711021e34503870f0ae20d4c1d381d7238e287c510895713dd0b563d487cf0d92145c37f88e505aa2a0237fc7a90d921f3c2d5914701ce145c54582d5879617542f988971e82068445087d911323d148a380e3030e1dfc1d3878d0ae20a1442786ff05aa020a4b0c3cb0baa17cc44b8f41034222843ec88991e8a451c07180e7030e2a2c3bf83a70f1a15c40eb8285109e1c44041492f8a222a2a3e7c11913be04644ea86c902321ea415789d313d2145c4f085ab0ba220843e78895113226cc4f18f45019a43bc5d289d68fcf17444f046fb8496093424146a787722e8c35388688d93288c08c8a5d14be276c2d586c587aa24ba353c1e106d513ce1578a1a83c7297453388811419060e4dc8a210b5e1cfc231411983c61bec08c8183144e29e454188e50fcd060e08c8a2702321bec0c18471855e28420c1c11903c625fc53c88e5150217442f988991e8a25f44fc81af03c2270c7b38a3a82331bec0f181af08e204644c28960823311c428b81830b5626e44808a29146628c40c285d108f61e048c9915110421b143648897113221344028f450e023ce488f8d4302321a74279898085bb0ee44344183879216ac16e8a8d050e2a2c2e9869703050b761e485ab0ba21ffc4108aa1139e226445083a7100a3d143ec8f39231a447c6a183f30256029c34b870f05ba28146298a4688e311c43538961940e26e42148a308d4f145c4c182af14361f3c4db44718d4e2714545897f0b5611c45428817149e0d6415e8717106a28f248bc35310d11a9e28b86a711ff26e43e78a308d4f16ac2e88821112e3e2c4bb88a10fb21a9c1e488991e8a25fc28b90a311fe20d448b87cf137523fe47f8d3912c1078e0d787a90df6078c51389c314f22a0c2d787e683c71ea437d81e30b56261451485d11042262644c8805130f281c30789b8930b260c2d587ff12470abc50e41e38b561ea437d81e3124628a435a8287938a2a340c283a50f02174c8c985f3050e225c44c88a1109227ec40287d91e7246341f980a705a634e451e41e3878216ac3d486fb0ba2208444b8899114220143ec86b503c626e45198185074a3ce48c68781079a45441f980a70e6e0d4c13d824310920b4c18a8a1f1aa628820f1c6b50b5617444108899100a0f043ff89cf1e72463409580a704f209ec50281e307220e2c12584a50c9a43b427d4983855e284a4c0c7c70c2525fe1f480c9017a03fc252483587721a9c4be827b03da07bc125824d106925de2f38ac507c21b0c4bb46fb835e297c52e8517137e1bec53387cf8efe061423d85d10b5611c44108897113221344028f4505ae36dc42e8e99015a046409c87110f9e138a37dca5d0b56297c51187a914d20f5c37d497d8d4e09e244ac3291f0e22524bdc62104f5187e30f88ce92ef037425c49758ba62e1a4b9c73f149125c639f915092df198c189404783ee011c021831292db2ee40ca40eb849203aa0fac1f51e85205e0b98753102d25ae44c88699e8a21a24b4c6ed1e4d21a675188688973174425c49678d0617f24b2ca4f0da62a32075c21301d645341ce496391323d144b040eb85920854075446d8f0a11b24b0c9b5140620c44fe495d8bca2b12275c4eb0541256e30c8f7a92ab1d541a64953939e2a847b38a4692a3092c052406980ca01a473a494f963643bc589494da1de2c7a4a5cad110ba2b224a4c74d0bf9074627581d08a971f942a5453582da14d20e8c74d03a1251e85d854882a7203c7a088051e8a225c0a94945831a3e924a1c1e1195e3d8249fcd232086153a49ec27b0c8a09d2355d0d30d5524e62e989ea926f16b42d58bf292670eb41d58ade88130ecc204492f81ce2032204c8e3239223a213bc74f0e9219441dc81e104ee102412681da925b093469f4929877225d2493c4e50a9201cc84345838b061032491c3cd07922fe2490c5c50cdd24762b280e891ff23fc48b442b8ba610ac85e44719062159423847f58bca1fd248dc5ad0b5e2b7a47fc8ff1a8515161248544922f2b5466e8c0089930f34858906e81af035c85584c8922b063477a48c589d61aaa062c8c5018a00a246bc6510bfa07bc46b44998f0a092424c4911a112) (q (ReplayFast.packedGroup 6 0xf742ea83b30e8e371c7a08a0b1fee394479583ff06ba28224d2c3dd0baa09240dd90c5112e20844e28c09151524f636e8f9290e30f7c8114217842e0a9a1cdc249073519461ef8189077e09240668f6d127a21c4328864f1a49268e12882a4934304f44cec0f301ee00a2075c3df077e09244ce8d57073603cc00380ea933f18d4337475d8f0606241e183df05820e741278f710b920854109866f0c5225bc33186ad0eb909a65d28e6d0176082410b836b04d23ada4cec3df03120efc12480cd0fee21c449e8232933719443fb453587be0a9c88982130c4d141628282ff07351196066856c88bf237c2c8873721d21b0c7a08ff702aa394406e844d07be1bfc7958213040e4314889836d0706198c29a80bb033a162c2c488f70aa615ec232845f02211bfe1ef85c31e82237c862844d0706093c10986270dfe06724ccc3a7074a2ab24a2d0c506fe3dda05ec78307be09241e0856d0036032405e80f70052251429a499790422a323a3c3b30b561d1a4cac915005126465098a8b156225924c5c5690bd9260625e91bc92f7022c11d494b87622092191c1bb1385060e1da81bb06ba0b042b98aa8801f060c5138323001e060c3d88a828647003c0da8183064524de36684bf043d0c8e4ab89de83070c8c0c184c1897a28a2191c00f126e060c25e8a8b064612f42604323837606d425e89e1097a27141eb85d30f3212f428b832311c6203c3cf86d31fee39444b289250e6e05541ff8b59132923fe2b28a14907727142148a8a86fb174443988208593432c5094183830624dc007837d059226421bec00f126e060c16485ab131606d43d889ea85930b2428b81bb11fe28a2164c5ab0baa17cc44b8f411d720df416484c18f622a32164c4d70baa16ac2f988971e820f540d08155101a03742aa8eb91132201446f859121d21cdc4cb83f507f20fec0dd854f1a462eac164898086fb1ec41be85ab12f606ec2ea85f3112e3d0475c8899033e20ec7a2894a86fb17542d585f3112e3d041ea81a102aa203475c88df0982164487483db0e6e0a440dd83fb16b20df24c8c1b513a9262e1eb821f0d9a06d44f04953a11246222fac9e92196274a260c79912f5060e2d5800f0f6213040c18993232e174c1eb85f3043e225c366894c8307130400787b1030617d44a981b51639254e2d581b512ea2c522fac00f0376003c49b84c11322060c4a981b5076a17d444c88050f622abc5a2898b07f621a24a9c5f511323d143d889529323060c2fa889711be16ac46781b512ea2c8a0c1c7b1132228cc4c881bb07b2060a4c8c7b112f717d444b8f411d72253646f89648983003c3d885ab036a13042aa8993232e174c1eb84630be61cdc44b894d129f15a44ee494d9e820f5c7fb81550a9e42241fd85968983003c0dd84c0929730148778c36898313042fa8899100a225c46f800f036a1ec449b897b129a0ed41ae894f06ba0ed44a5494d8bea22647a281b50f6227a44a681b50bea225c4c6c8df119e27824bdc4c10bea22647a28897001e06d43d889370b5620ec4a981b50bea225c44c883b07aa20347a08eb911be0f6c874829107f60df63c0818710a2225c23a82b906fa2a2c1d983ad15a520ee7a08eb907b61ec41da835d10750b261a5834d07220b1c164820f041a25ea4a7c98b155e21a45a2494b900a06d44678991167a21a4555483b858211d44c68573186d130600781b50f6206ec00783fb0bea22647a28937001e28cc41d85f511323d1444b800f07b624dc2d584750582252c2608a311f6e2e8a41dcaa5129e2c6c1da883a92f719444bd4997851a0a2c72b4995947a3ae44eb498981160442260c9890be908462608210932715a451249919612183c555498f95b6183c5d8454b8a9615224c6cae71d722aba4c5cb110c1e2aba4c2c629195526064e2860f142525f61eb89d492ef2a345198eb913d524de3db800e9267174441048f18ad2159453748c792fe25f23ffc18d222d1d7e2d587fe8c8b0ef43af45a38c8a168a193c007064d20862d58820897312f425c42ff85fe23c244fc3b9118d07ee2ab81fa8ec30e443b0477987b61de237dc3a1126515b61e08f8c8a1b0924230448f954614320e2c3df03890a3e1e7828e89130e94247420187960802235c3c9079a0f2c58e42db87460e841d28a1d148e11ac4e7411990121b4a007c2db14f20b6c08c800f097e29aa16dc1190982003c108c4bd14d9003e1088a790912003c10882db13be0f2c2e88a2715023ae41d3832b9e821f1213bc5ad04ed0b6e1088a7906560b6a27fc0e722b50cae1088a2719e61ea454142db8422003c4ef4277874e03a2108c489001e046425e82110b5628a44f08a8b055e284c1d385d514520f243e281d7104a3d0446f8a3d150a17dc0aa8277151a180416d91ba84ef15b427285e50a9a09dc4fd42118912046425e800f1452425c4c180cd113e0844189400f8df60cac24484ff14f2174449b8a2715022a0c1d3800f0f8913fe1958a790df60cac24485d1144e2a0447283a7104a29ec40b8a4d06b20af438b8a3b09fe11c237dc32b0df629e249bc3c9079a2fd2419c5af074a03a237dc5d1035e122451389c3079216bc1d287a915061b341578efd1f4228442b2835b0d6a29ec7f38a3a865706bc1958119091212f45148a8b138a0f241d3832310aa428c497872507e6) (ReplayFast.packedGroup 6 0x2a7a497c125004d247e0db89b292070d544de48bf8b6e463208acff71ca2164408a80e30e7e004a444ca23110333cc52f46bb8e7e22220f2c3c10d760792336c0930cd921b64df8a61026628da336c66d21120a9a41dca4f06b2297a40fc01501f51f6e21487c98376272a3d6c627147d1eae0de89be8f470d6c5224761822a0182395c3530ae11c9638b835b091112660c483bf09311bfe0db89e88da706dc4ed46c5836e277a358c1550b1d1a4654c8655954235b452b433d867a323a322c5ad223d109e5d280ff054e43dc109876101760ccc7364425884a109c3e445cb858207b41dc81ee8a7f170439490108a6b0d7c6d7451188da055429444df8bd2088436f80f90d460d1415a41eb83d612d2245c6df198511b621384250915117e1608145174a3b241af8644828f07b40a343238f0a0f9c67c824907721dc478980f302b6188474b8ca2862b12f436241ef9e8a201464b41ed83c207b20a3c785077225e412583e30582062c6868147061a1c8c3958c4f0ca61b6c5d74147828e04fc32a84fb056907b63c283b912f2092c1f182c1031634340f781ed0ca619545d786b1056909a60738c1884bb03341af81e11ec234441258663010e083480441eb884e109426f848a82bb022408840eb8e7a46aa007c00f062a0f9c2f2808301d6297448f85eb0fea1ea436f81eb149a239454089df08da0d641d385d503ae08048a480e90ae21f1451d815502ae057453d85550ad221547a08e6d1cea29ac40281a30866135c06e806104ba0a9c13489c2862b020c541800f0a22020c0758a5d062a119450883a30a6a020c00781af13be14440758a5d079a17ac22f832310a6472c8518a7b103e28ea18ac08301d629744e183a5062a14d608c8a4c862b003c46a83148a23020c0758a5d11ca2a040a5c3a7079a174c8dd87250f8a215446f8f450f56052a25dc3cd07962ce20cec24f0706170c0ce853501ee189a08cc119238d11b61e383cb16410ffe22f88528647225c64a88a0862b425c075c08301d606d44ef40eb81060c8c0418a790b5e020c3d88a8301d6060c2b283150f6e2a0218ac3d90ba6020c48f8517062a29344488f490e7e20e47c480e502ae018a18ac91f062208443d68a3a85ab0b041ae87a284233d9c4698f411fee0ffc728418387b232e48ad40eb836a1edc3d880831506020c4ef83d90baa2a04472800f0be6118c44c873f1e8a29348778a3b1132225c1ae8f2b03062cda041c0eb097a12ec041800f07ca03e473f817102d606bc0da83e105aa084452789c5078e097450983590c0d0976124862103c63d0a075c083001e0f9407c8e7f02e205ac0d781b507c217ac0f581550b5609742368315074616ac28885d11042226445088050fb2183c0754511951a25c452743158b5626dc5058a1d142606141d283c7117e1e042e9915110421b0c44c88a105521f64121832f062a20b2236c2490fb618847a182a30d863d840fc9193148e08f452c425d8b5629a452489bf14be097445f88210d8622643ed88050c1e28320f5c5e704421d3c3a486df0fea1ec43d483e5031603e4153860d056a06bc8898e7d07220e0c12881d30a7e1934241868303d6022c23682410b960d9c0a3916e891b136c426442b8dce19ba16dc6911346120a12ec5d10ba630720f1c08f022102f6310856c8107078c041800f04ba276c3fa89d906b20f1c3d489e9017a211434f89d283c7020c007825d03c627ac2e989db0b5645442f98737112e228446f87d90da642f44ec89d7038a274212ec7b10f6e003c04181e313d6174c4f485ab0be6220444c89d303760edc7bb89b283c712f44f041438286268429a40c1817625ba041c083001e1ea43fa87b10baa02f406084bd1516284c86588dd0fb2078c4978a4e83c71ec416a40eb937e471c4de40c18b5617cc0f188a10fb2030444083a3238e295a060ca1b0a22282a05ec00f0bca08843a787490f6217ac4cd81c08107003c4c885d50182020c534899705b60f2c44b88a11e821f642fb81a32266471c0aa80dd06a6296483c8a048107030400789910baa16ac2f58083097a26a405e88df08be259205ec853112e17c416a88ad217a207c51e4083817a0f643c085d5030e16ac28b85eb0be6118c4068897113222847a088df10da1f647fb80570382117c4b983a32266091c48182cf0e72020c424896504ba096c24640bd817a16ac07584bd142503ae50683d90bd6087c231880d08561b0c39f80dd1412282c153875d038102f605e84650ada029c2d585d507b203ac25e89c514be0c6c52740eb8be6118c44c8973100a463439f89bc818326442ea800f01d629a44cb8aa10796225c44c88a1074e3d047a287d92266471c0d190cb06a6296406e80c1143903ae00789910baa16ac075825710761bfc2ea85eb0be6269422f889681d726442d589a7097a284c25e8991001e17544d480eb1516297c2c38a4e9353264484b49a787b2175400785f308c6225c44c88a11e8a1f644d28d1d03c61e6c50d49a587b217542f988a10fb222647a2846312e61e6c39f8a569323003c3db85d51322265c55088991e8a432c50e83b703763ddc4e749918baa26940dd883a8dff12f454585d51076432c34f83b111a601744c886ff115920ee4d384bd1075269e2d585f3110222648b489cc934b269428b8a1b134e06ec4db49a791f6)))) (q (q (ReplayFast.packedGroup 6 0x294a147c2c11a02350a057c0af0f720a3a188c73d142d056e39e8a2c82371cf44e4410f8e7a2a62057c28f015e043c08d8a5d0f6a299c2da87af14d206dc0de89db137e056c5248f491122238c3538a3682b709241ef88291aae28dc10983b902b615f217bc5df030e1e04246861084e73ebc4f942678b76145208dc2490f5e1ed40db81bd0236099c1e682f713661c944eb827313a10bde3da87af036e06f408d82670bbe0bdc188858713e50c461ef8d1d1aae214c109857102b633fc1dc857c85ef177c1e6824921fe0bdc13987330ae2214c4a2885484e712ec139886a84cf27ac4e783cb0e4a291c1dc82670dca281208dcaa113d2046c87f8a0285ef161c4de4267939e29647bb826682372a844e686bb14ad043e14780af021e297453c81bd13861ed45408a270d8a0f243928a3b1d720bdc0f089f8821f0a3c087811a845b2204534411b8da61ebc08bc88914d104161d98104821f0a3c05781bd0f6a046c116810f036e2742087ca03057e27bc2ef8587074e16d430081150f1a0d1c387812b021e0d4c67f86c113e5043e08a82d7014e16d40e183cd021e045c48342bf93720a3667989c4822f0ee43928185074e1dfc8a4831909120dbc1f986970e2202b442a827b100a1a9c12183470622045a116c7af1409045e4168117057e1f2c09c411b851a1ed408d86ff074e16d41e6822d0e4a16dc05388bf1a2e0dbc405869706a623743c6870f08160e1a2dbc7b502361bfc1e6822d0e4a0e1c25dcd3905a21a5c1a9831885a307847b0894305a234421c3c1b713ad08b60de891e823706f43da83870b6a06f425d811b014e22fc40188051016237c42a88dd0f36164208dc5df0b0e16d40e1811b1442287c1af82c1077207841168942823716d40e183a70c0204543c6878f06520d1c3878697025634e44838a3f02363d1c52044bb8bbe161c0e183a7137226ec4de860106be0b04680878c870f28c449d89cd132e29141dc81e1021e0d4c1ac8a5705820c140958347022b0e1c401410f8b6e0f341b780ad01562f1c08788531e82237c6b48114851b06f43da87af14662a844e783c90e4a0e9c52383b903c22e8c42a8cdd07e629641a982c1045a208a057c28f051a02bc50887af150606dc4ef85df14ba12ec3da8a810b0e29343038a7d0bc21eac53d84e50ad606f4308848713851eae194914919ce234a303c5df0b0e29343658a3b0e3227e2057c0af141a1ed453384290f5502be0db87af015e28744e981bd136e16dc3da8607143519b633684368c0f177c0e185871412282c38c89ec815f06f4057431b8c1e200c1e68ce70c0d02be3d983a3036e1ed405785b50852432c4d98d09038626f44da8719137502be1e689cd13d2183c05786070636200c1a98f2b14ad1ece3d789cf0c1e202c46e87b521962a82146c7db051e1f240db87af051a281c21481bd13710a362da8917141a23ec50e89d30c02070c1948d43142a06f44db811b142e1ecc19687672119046e3008329030e177c1d383c90efe1cf476a883911c6038c1468285105a018c08d8d2c922f0abc4ed8a6921960e1c46947eb855e27b23e4c7c9051d1f6e52e8a11055e289a3e4c7b506af299c50d82af14610b9e7a08eb914bd0a3e17387db051e1edc54e81bb036a272c4f387b118122a7a147c2e7036a28bc53f87eb153a0b9c3ed828f13ce290c1ab8a55126a1ec454f8f490e7e238c4748839100a3d1440a80e31fee055c0dd89cb106201821abc3b706ba06ec3d889cb153e21a41fe428f945e279c1d685b50f92295415d83570f622a7c147902a8f931c5c1d685b5126a0c443d88a9f0b3208443e447db85ce29fc3f58a190fb62a723f5c7b705cd0a46148831e85cf0b9c53f4683a18641ba328ca9f180642f2173ca6505ce1a0c12487eb153a16d432880f909162a7c1e689a108c22802328ca65153a279c1e589a10ca207023f5c68305ce2994232856d1396029c45f8803100a3d0442a87eb13ce1ea407c8a9f0036334c5e347eb88ca272c1d287eb238e29523f5c01b0f5203747288a9e8d070b9c5328a1907461fac54e85b50d3e10a486580031396234c46e87d9238e29541ef81af13ce070c2b88a4306a628041dd81c505823cac1038f71153e194c0f4868304711fae5328a1905ce1fac3d480f9153e0f3448b8cd30c0e266a48bc1af07c2272c54b860f1bbe3b523f5ca6514320e8c4f383cb0fd6295466987a9153e177c7e047eb93ce0b9c0e083ff8f522a7c1ff8a430e3228021ffca650d9642f41ff8a9685cf299451783c905ce264450c87eb153a16d41d389a1035e26944e58a9f0e4a290c1dc8a890d9a233c2ed8fa1122e238a4d0ca6514aa334c4d082bd0e2e290a4d2ca65074e06bc4e587251486172c1dc82c1028e07b442a8a9107e635c41a98d868fd72994173899114321ea454f81af13960e9435a8a2f1346290c54486cd119e176c7d088e306a6280440287eb1251268e53290bd1a96214a4cdc1af13950b9e5328a2f0792279c4c88a1905ce2a742da81c31486266c4d0ca65074e295466991c72292215454886a712c2272a4cdc1c104ba2802173c9710d6a299417381c0932f16dc1e4835b0d9642f41b7810f10a602b40558f4111be0452173c5c909f203341cf812b04f21c3c0ea830314860e841ad90bd1ebe0b9a4c8ca6512e70abc51749718f52) (q (ReplayFast.packedGroup 6 0xc3e1de872885df03d480b413f85de1ea409f41c78abe28b209fc1c7027e2f7c18788991e8a28c41948a2a827f0bbc26981c7074a16bc09f830f113220140ca80a708e21d2c5d786db0dce1ecc3918e4c88e322843ec8cdd14410bbe0e387411459071e0e387a9146211c42b283291e8a0bba238c1c705f628aa0e3c3ed0bd6071c51984d30b5e174c1e6814b14621e0c1de86b30b8a3f9c2ad8a2b0aca1b9221ec1af13710c3e2d785f109b217445fb413f945a100c2ae8a24824f39b409f812711690bbe2d78899087a28a20f6c4031325071e1dc86b701a2386c69c865107220e2c12584a50c9a13ec87681c70f7507863078a1682e70784010414787920bbc3d481ed02e606bc4e285d1139a27242d683a7104a157c07489c7055e0d644db8147137905ce3d483c9061e003c23885d102e606bc4e689bd06b209da238c1af0aca0bec4e3430f835e27120f6c2ef0f520f242d783a508e212ac1858829100e03a42f8835306b222644028f3902560c3c1dc886914ae07b4729430f8b5e17c444c88051e7204ac7a2889711060e941e480e906a60abc0c282ef0bd20fa427986e5142e1fac47d8a110efe209424d82c108f6285438787670e223a0418784db09c2144434148078f5212ac414830b07da157c5ef88bf153229f40a38807104120a618583a50b5e0f2473b8a8b130603a42f883b90ebf0d4c4b544ab874a16bc3d483c909a612ac2e886b501d217c41578359113220147a281951e72029c095875f0d6e008469c81ed13e51d7e2f58a1b104a126c3228a150e1e1a5c201884b1f9d1ad63f7840317bd12ae1e48e7713061adc01080d11a7207b435a84ab10651ad61f6883a88e30bbc00781f10ebe1ad43a7874908e11d7e1778173001e0f243af4471801e05cc3d48a4f0c5a134c2d783c906b2377405387b308e11ad6177800f03e205cc3d483c90d6a1d7e2e886e50aca0bec1578a148dcb16bc1d283ed01d20d642cf46b582e6293c00785e90f0a062c35a8f3708221b9235ac3c906b211c6545914915090bbe4358471035e463c177800f15c22f7c3af86b5139d1d7e8c7800f17be06bc57083c90d6a2a6c2e7883306b2281429a8a588d6b46ac39e875e85df11c443586b5035e0f240688d39136a1ad40688d390b5e0bbc50244719052210c44488291086003c3af855f11ae16ac23848d7a35606bc08d4843801e22fc4218922917f003c157913c908716bc4214881855e0c42414c86b09a606bc359882910d63f9c2e283bd0f06248c2d788810ab62f7c421c2af108522062d783ed106e44342cf485b82962a64087855f2355210e18891aa906b101c27d46a78b961a9a403c6a7113107c61dc8e1b04961adc32880d1189624b401085e907d220d40ed84a50a0e220427d845903e10c2e2e7885a82e70fa41f0895d100e1d4c0b986bd06be0c2a41bc2af11fd0bee2f48785031620dc79b42ef8d6a19448c783bd01a21714690802109a6386c6258d391a1e071c39082ef05f6128c1c5824d0836235c2cd80270cfa2f7c4214889835e273a440c4a50c9a154c27684fa90d70fb4477475f801e29f43af8a86908723d4717482f88062702414c2af136d1ca63948e928e83157c26c889711be0b6451941d98e82076240fc5ad0295206e39e84668fb7260430747d18746286a3a8c50f00410dee1bd84748e971d443a587cb8c5a1eca3e4c69719f51ece7e7840f0fa11eae0358fc900711e7670791670892380a3cbc04908311e4e00b881e8e5b023404480288dff047c80f41cf839e171437f802103c21afc1e08e1b049603447b68d2106f2053c72480fb0da5073e0e781c08dff13e40e040278316009c341824b0c991a0e09484fb035919460648bea8b2f19ac2fe45358d6a21ac126838b231e1ad469c81e106be03244948caf1fd618a4107853482eb05d435a80af01a2165c69c8a008b2f05d405786b501a20f047b687b70f25072e0aa87370e5a07020baca190f6e29940ba81af12e20e8c4e583cd03960ef40578e930e1e17143598fe709a61e0c54885b307fe2a5c2ad8a550e7e471c42988df0d05156e4bc83e101fe03e464944019e8210042cb8e51041a03740638e4f00510ffe2ad84dd1daa46dc471417582ea06443db81c082eb1edc5328971074605d452a89e70e7e210c8e341758f6e272c1ff86fe818305d40b680c08bff03cc8894585922a031a0e5c7b71432290c53285ff0b0a072c4e58a5505760f1c0c283a90f522a7c3c090bd0e7e25cc429826d01f20f9485088488bff07042c2ca43039606bc5328a5513ce1ea432841cb8f6e280453287ab0f3a1e4c103858503961ecc07c86a307c21b0c6198fa083971eac3c982070f52301c57787b301f21a8c49e846107c21b641c18c3d039630ec2e085ff0dce1e5a3d9c1c10f571e4c1ffc1af07fe279a3cdc0c70d891e4e4b88a43134628ba37fc97314311b96240882e8da7023c26681108d8b128c2088481005104be390881a802704bc00945c98d7224821a8d11d06a1011e1e185c9219a011a360c6f50dde19bc128860c8c231e4c74f440187221002304c35b2281072e26e855b020107260e481cb1091181e1ec897c8b331c5c1d685988bb726cc0b089bc8b6f0ecc1d889b68afb175c2ed8a8689fb0eb41d989ba8977137427e438789ba3dfc437436f879a182476a43478e7e) (ReplayFast.packedGroup 6 0x6e402d80c113ca0e2e2d5832b862a2a1a060c1d9018229f2134cd230a9507b61d985d522b643ec2f8887301510766060800e83970abc50b417387aa456c0738a8682a70ecc0a940c1818205cc0dc805b04d210d421e81cb087a0f542ea838b074e07b41958eb90ad207620f6c5a107aa17548ad8277055e039c1a98bcd03da2b921c5c5a107aa30d4073915b080645e20e5c5a107aa175423583a703960ffc1958eb883971684235838b0d6e034469c81cb157111ae1ea8c39186a159427f443d87aa17542f58791111a10f48ad85f101ce22647a28c2f065230d221ec5ad0b5230e221ac5eb061e0c0c3d481cf0b9610f42f783fe86070ef474985c50d66134c38380cf0aea04ec251887f090211fc396896f124210d433e847684d303040b981b90baa09a456e85af0606309c1d98825183e30641ea80e722b6100c27943038f52218c614426987aa1e4460f91590b5209a48ad42fd951633cc55040c1860605cc0dc805b0bd603043dd805b037205cc17e83028717175457490fd0be20abc0738899179e320c5e542fd81820bf423584e50b7e1e44326838b0ca23ae44c146518aaa203c15789b7020a286a326c5ad0b5e2732235c46b0c0f16b42d48a928bdf33cc157856517a9172e2d785a915d633cc571443d855e43f407383d5190a2f42060c5eb061e03040e7843d08d720dc1c5443d8b5e16a44e3438ba1fa039c4c1430382e606e418188ef07aa0c3c1c585a90aca0eba1c5cc1719e63092181c1730372016c3d483030f22246c2df84e50716155452f8eb9101e299c08289be87170f541d743038f520c0c17ec2fd212d0c0e61183d50baa0c0c073913f22b50c0e60d8c1712962eca178c38b06fe386a0b9c05b03720bc459682af15fa05cc58542f186060bc21f5c5ad0b5e2ab2181c5eb08010bc684b89db05e217ac18182fd0f750c0e8a7846b07d6278a17ec5e50f0a0eec38380cf09a6062449686b71c360084625889f03b60e2c18182fd189e1b6c3d343eb87d61f9c2f843eb91323d1419482af161d0bc62e585eb039e0abc4e940c183120ef474987a90b8a1acc26981cf019e1c1c7248d0f09460bc42cd848108fe10f44b7892107d610cc3aa80c10aa5172e3598fe70f522cac597889d0b5218bc3d48b2f0d9a2ca22d0c5ad107911ae2d685a9167d10063c881c087ff159461743afa2b6039c52f41ed877225ac1c741cb87720f2c2ea85ad0be21d7c41940a980ae1d840c94013875e469c05481930066004a0dcc1b9143d071e1ec84008373016c0e389d50baa06ec4dc85af039628cc30384db145a003c3db8a310766209451581ed221a43ec23381b91441072e3d881c780b6288c0e5800f145a275451385cf038e0f2c2d585f109b622645198f450f5228c409a82770c8a432c387835313de1a5c2058a068397288c26981cb13aa28c42d085d5079616b41d3879102961f144dc8a331e8217dc0aa81ed07fe05cc4f743ff8bd609dc1c786e506a6226416083e306961d4c28841cb8bd6134c51183bd0d661ea47f3846b121227545158a330b520ffc23390fb039628b22d0c9d5146228ac2ea83a71049071e28b81c680b706d402d41f1876212da02dc1f100b6288a0f8c1b503e2016c51b455b8b5a136a2a0c55f0e7a1d0a294c4211e010bee5f8822485df22640fd41f185de016c0da81af137e16bc52f85d105f607c4531855f0a52297425e85ef11321ea43538a668a5306d452f82fb03e217440d789bf0f5214a41d98a6683e307c400742fb8ba206d40d789bf0b5e283417d8a630abe15043ed8a5c8a8328341d785d10a53298c2d785eb0f52134c53388252362298428cc51111310bee0da81af137e28341d785d1001e1ea417d8a67104a2982288c5bf100a3d146db82d71d3231cc09580a70e1e1a5c42b84a289f7299c5308b07141913ce2af8c1287ff3a4c38783fe89b7157c40d42ef80b60bbc0da84da85930b2453c44db835e26fa25bc5d310490bbe2d7805b05de136c2e881b514d2233c4748851096e0c3c89f85f089b70bbc2e885af00b606d453486cd119e238c47388e90faa214426d800f14ba298c25e847b0bda446c28c84b489b7016c17781b514ce29a446788e910a217445e284bf14b6100c2048a60896f003c52e84b714c513662e884bf131512de25e855f0bd911c64188a5088db21bc50a443d8b423a52177c05b036a297a0ecc403185504fe3db8a6881d716bc07541398ba616bc2f888991e8a3bf43c08185076601743c683ef0a8102b62ab8a9480b7016c09f8a1e81570d640ec405b827e10f426d83c9027e06142d783a508e2174448382ef001e28ec52084bd08f624cc2af8897113220cc3d48883100a3d1452281951e72126c3bf8895015a02ac3b38711109a138409c846d0fe612dc02d852885df1ea426983a507920fb45228825147e16fc2798a410d6a13644198899055e1ccc4028a0905de3ce435b879b02560b1c0b48ee089e70e944128a3f07da100c40b8a390e6615a441944db827e10f409f85af09b6003c5208a470abe03aa26dc3a50b5e0f2409f84710ba2291c3668fa123263bf425f85651ea212ae2018a3e88e304fc51e443d835e26ea0a3c507004104fe0a3843d027e064400781c7145a289c26c88971132228446f88050fb20b644c38cdd146628842e587a9146104fe0d7813f1371))) (q (ReplayFast.packedGroup 6 0x22ba079c24f01e6120405f80a4871f33dc7cc423387ce1e943a48232866b0f4452c43338c2a185c2e440e38196038a192c2c110e2001c1834209810e082403b430d8b5e16ac4e14303a052226209ac00f026907fe0ff81108593111c78642418b163cba119c1d318fd034e07c83e51cfe05c40b584a5018e034a0b4c391070640320afd185194d04961648a8a80e306bc09282c1059e020c07c807102d20d7c2994071859e020c09281b50bd6057c28b80710f7603e400d83db0b9e09041818333054e1b9c7f382328607062c1f282c1077a3dc407c81ad0b2616241818335054e1b7421543038d7a08544c2899e84830b3c0418125036a17ac0af851700e21eec07c801b05820f6c2e7853f04672f7c57085f1113208be402838e824b08bc092815f0a2e0b3c04185eb036a03e4038893d0f761d6c7f382c50c6908be167808301f204940af8517059e020c1f285eb036a0dac03887bb0eb63f9c2e0918f058a1ab437a86f107d608ca092c1af081606d40af851717be17ac2ba83db0b9e0b3c04183e515c217c407c8071114224f43dd875b0fb211841208303024a06b41318589097a11ec3608f1d1d1a365c6cd85211d01049645583bd01f224f41f2818b024a31047f58f7101b618a41868223045e33d4153430382be145c167808300e21d6c07c8bdf0bd615d41f28015064a06b4131843f0b1212f43608f1d1d1a148c7804241859e020c0af851700e21d6c07c893d17be17ac2ba83e504820c0c0d682630b1212f436083ae88c3270c5268cdd14b90c0e1de83e5024a3fac181424182be145c167808300e21d6c07c893d17be17ac2ba8015064a022c0f3824104c610fc37586f700160eba205c1af0815085e36e8216881706d40af851717be17ac1ed85cf059e020c1f2818b15c217c407c807111321eec40283bd071e092445e8cc30546315c36c901c87d70ef41c882510c2219bc36e86f887b70f6c16780f901050f6e0af85170bd60b3c041828f00e206d43dd43af8a2e3ba47468f1d0a463c0433686850ed63c521c7c9b513f2183c4f6416f86be41e20b4c20708c205bc1af8169049e00a40f3900b1a210c0e1f2818b1ee218a41844125872204920afc1b502bd098e4a6889682bf0b3c041815f001e29f40388a631536098c25e8a8684c716ac1e680f908c6464c39f86c314a643dc4ff415f859e020c07c85eb09a6057c14787bb00e303e42f484df0ee21b7c11082b507220e0c15385f90ce601c47d8830d04c60c22147c4d3077a1acc74987270e42193c0fe82a70df219a4314415f81f20f9473f83e102e205ac06380d302221294045803d00760dac6888f4282b309241dc8e96826b29f41f589c881c700fc08840d3849e393a041c0e30106173c0dc805b01a60f6c160835d06061edc0dd828f0c9a0f5409a84f12362225c44c8f4108ea20140d08acd1282273c550815f02b2018209ac135112e226423a8f4505210a3e4f4854113d50a164f485731365034e07180830372016c18187b7071e0f5432a85ad03760a14278828f02c2034a1c7c9d913d227ac1e7855a86071ec4071428f921a295c4de855f0b5a07b2142c51717be04d457490fb1132176c0b08f4508e2295a09ac1fb0b9e145c5ef85f10b5a2a4a071c1b901060ebc02d828f026a0c0c28b80e3050a2a84205885a850b157c1818285061e16bc2d580c108be270a181c3c90b9e145c5ef83030b5a0e9c642882515290c0e28b830315262a842d4885a8607145c5ef85eb050a16bc2d585a9138e0c0c53d42858792136c87d816114b20abc50e8a0504ba14d209ac05b0372020c1d7828f071e12ec071c3a70b5a1dfc27881870792173c2af8135236209dc87e90fb0e1e22641a982af050a038c0ac880507de20b403082b9199226dc41189b489770e3c3d4828f0abe13fc205c5af11ca1e444e6438f851e061c1e485cf0a2e2f7c3d485a10efe16b41d3838f04ee43f444c8353055e0a1443e8f4508da20b488f8d4307720ae434b870f0612102c09584bb13f9168628b8bdf152616a427fc34321f90a3e1e4828f13d6136c2d785ab0b5226cc4ef879113c50a3e2e7855f09fe0f242d6838f04ee22641a98359055e3d144ec89d1051e274a27fc7a913d10ebe0dc805b13b60ebc04144f39bbe02a21d7c3d507fe299c2d6855f075d11ae5248d6d14d10ffe1ff8a610f520c3c5348a5d087b16ac26d43ff8b52136c3d48a6886570eec383417388022caa060ca4d1ada2a0a041c08300b606e406081bb0f6e16842f589e502e622343f78403065629f21f5ca1708522a6209cc5eb107e2232041c139090a020a148caa1152a20c44e741398372030409c800f03761ec43db83eb09ca16fc148855505fa16b41ff8435880615a453643ff99e63ae44e78105101d0a461ea85d505fa16b414843eb8f6e0fac2e583d50baa0a468ad85f101ce225c44c82fd151a27141ff862f07660a4452743ff876a0f6c160835d08ea15cc57343eb915a33cc45b434381ce2a2a09cc0c10372016c09c41f183e2003a09cc7b10376003c09c81f1a29e100c4a74139801e1edc1f589e9127217c444b889911be07c41a183d7235618bc467873b0e721b1c09c8aaa86872c4455786b7068507c649c85f111323d14402889711be46a438789eb221a233c5558661164507664e989e913c607c44f540c183b2) (q (ReplayFast.packedGroup 6 0x1a5c061840b08d61a4442283a70f1e234c46d8f4111be21442fb85f1095a164405640c3801e27944ed811d018504e61a38a9a826b17ac0608474824b030402e82cf010601c42329096818727ac35089d88183017416786e90105017606180c10f5204e4061805d01821ea4472800f059e020c18586df00e217c409288971132228416087b11e8220147a287d9085604d40a28571093617dc87e83530e1e055406e877120f23e748ba8e6d195e05a40e641458d92297209ac7a90dbe04d40c483bb084e415a09cc55f001e051454c41359502286c30789cc818303042af815702720174061800f00e20b3c04189e5026a2a6c0b781ef11a5055e060855f018604e4472800f00e2279409a8a9b153206ec0a5846a8273030c00780c1227a017403882cf01061edc1ff813908be157c00789e514fa272418d8a9a8273030c02e87b7001e01c416780830bd61d6c0bd82c51cda05740e040c18186003c0388b4300ba13c41678083018204e447285f1112e226446f8f45085605cc0ab816f03b207bc54190cb143907be46f8f4107be43142268299084d07668d98aa082df29f454c90cb142d055e09a91b302ad04e6060805d08be04e2060c0c3001e01c45a1805d059e020c1f5875b02f60b14736815d11ca17c444b88991e823d142158461066a257c0608a9a82bb2e947f38635017603fc10b4145801e0c2c53e8a170f862a1a092c00f061617c444b88991e823d14215812508c2257c0ec405d8186003c167808300ba0c2c36f88c300e22f7c2f888991e8a05140ae816f0f5213ec87e80dd21ee280c1d3864508da1a7c4fc41d9801e29f454c863f142d05be0ae8071018601740a2800f0616230c5ef85f111421f6444c8f450f5212da0aec0c3001e2f7c3db81d8828b003c18588c317be17c444c8f450f5210aa02ec0c3001e01c45a188c3059e020c1408bdf00ba05141ff85f1112e3d040ae89eb15360f2c87e90fb12be03740aa8a5902de28120aec0c3059e020c1408071001e2f7c02e814507fe04e45a188c3079a0574060875d1dfa119c8ad8e1d21f5030600780c10b5617c423388972072237c449415d801e279444d84da828b030c0078bdf059e020c14080710f6e017209cc0c3001e01c45a1830d0be2226440281e107b61edc1ff83cb09b60a1c54140ad815a2a6a08ec9e30aae2792061c0c3023a20fc08e80c3059e020c201840f0272465c36f85e51fba1d243a781db03a634fa09cc0c3023a100c18781390f2219342b48a5b029629d209cc7b10186157c09c80710186157c0ae8569059e020c1ee83b5023a0c3c2df855509ca100c8cb8a75141e0ec40a28a4b05821c641ae83fd0d1e3adc0f789c0828b16b448c84f1059e020c0fe8dc71382234c0a28ce882bb07c44f2411d8186047403888f1059e020c2f581c101e60cac067866301ee057208ec0c3023a01c48a787b1116e06ec167808307ba0ed430385d50aca458c4958a9303fa0b5414841fd87661cfc6e38f891072200c054411d91e2132c1678083077a3a4c35983330e42193c0fe8dd70c51030e2f580c300e210043d885eb018601c408e840082af19345508a691282273c1e581ec823b0474061830f02ae05ce167808305820d740b985ad0c9a2a848458eb682e70d7416082cf01060ed42ea85f1112e22647958f45154228748d485730e1e33244e74157861e055c0dd864c82af0c3c27882cf037617542f88899100a0cd487d915b00ae05cc88681571542250403089ce82e7243452b81ed137904762f580c3061e01c408e89eb0f62100208ec07113a627a41d885ad0ba644340b985f113b20ed444c82c106ba3d141428ccf0f19030e147860704c60b3c041828100e2017418585f111323d1408e81d909f643f406e88a10fb21b7c25290f708c60cac061866304260a9a231c60712c617c20ecc071059e020c14087b100b904764f489d31d3a278a02ec60703b22d0c0c385f108c622643c083d91e8a3bf423390fb22b6195c0878311076201743c683ef0d3618cc37e861310ce22ec36884b11d020474290886f0f8d098e147860700e20b3c04182630f621fd423885d50be222644508f450fb212de27d84a58baa0a441ac91c70ae21f42238c9db13d2278c47e89e084c7145c147860700e20b3c04181d90baa17c444b88991e82237c7a284631fee39442c8815501ba1cdc13184fb094a0cac061866308e2181c8868290894b181c2ea85f1112e3d047fb8e5100ae0f6444c8805158e03a412383531e561292131c1bb04c5118e5508a1d12962a52148ca5714a2252c50542638f620a3c038864d08c617542f888991e8a0a44147864d00e21ec423185d50be22264402889711be3d0428b8ff71ca21644874815500ae1cdc5ac8263095e25d4252c9bd14a224340098a0a88c727a44d989e313d60ecc25b43ff80e2276c53183ff07b229a2147c2cf0106118c147832a88c71edc231447580e20702238c3df04261af20b9c5ad0ba617c444c8f4500e217ac8dd8b03076221bc0b9428f81e60a3c07b8662866b0f6419a40c1801e030453e446b88d6298a231c071212d11865268a0b2196295a215c5f513bd102e1e583d114910fae186800f168617c444b88991e82237c40283db03c240e4060895f0b22263a0f0c00f14fa07844e443db93be26cc30789d282bb13340ae43af81ee) (ReplayFast.packedGroup 6 0x25604a80f902b21ea436f84df056a1a8c0aa81f902c208f4246416181be295a0acc517003602540d784d30bd605644df8a5f02022984201866d0af2098c52d41598036134c28b85eb02b21b2c5468101152a100c336857904c629da0acc6cb139d03ae07c83e509a6330c12480d100420ffc28686dd03fe0a8a04ac1af012a1ea437d851708d612343d4864d08c102f62018a5a812b06bc28b847d012a26fc534855f01d502561e486cb08be273a021c043141900ce4ea82af13b5006e00d87b10065006e019801b017a02540078a9b0376003c02e8a41153224c410889c8817b017404a83bd0036056404a801b077a058405e415982c2291a05ec0df154102563db803380ba00cc51b83fd017a1232019c05d0036003c0ac8a410066049451a4033806602540ac805d017a291400d85d50dbe003c52083bd0796157c8ad827701ba43dc67f4159874202f41de801b07960bcc00781d71531025600d800f03c202f41de801b0796017404a8a3b07420bca04ac01b00ba02540ac81b8812b006c05e83bd074202520f0ca2d07160f6a0acc285147902f63d48033806629a400d800f1536017452383a1150616ac04ac3cb05e500ce019801b07b229742d584db07f900ce019805d1476003c3658a7c806700cc02e800f017a025452040bd8036003c1d08095150e24cc44b824713fe237c16a8a52812b006c1ec843c8067006c0198a8314660a1454640338036003c0198865145900ce00d803312ae289a019c01b02b210f200dc03300ba275c00789e5012a1edc00d4033836a006e00d805d13ae003c4f2803313d61ea404ac0df13d100ce00d805d13ae276c00786cb13c9006e0d785eb03820c3402e800f08c6006c51b89bb147629040198a090852183c52288030f52237c16c8a4680670174661848b147a1b0c52384bd2325006e07c801b00661b7c26f87a9056a1a8c232815503f208f450589bd149a10a452b4033803608cc07c80328087010c50b4033806611b404a86cb1505025623684bd0d962a32019c033001e0c2c18685f3113220140f080430c1e07ec54140438d962872019c00f138627244e289cf008624cc0f886c3113226f487b822e803701740078cc309160c2c361801b0df600cc52e891307fa26fc5348a5f14ce12f4499847b0e8e226488d8f8b100a3d1427081ea80670c340218033012a12f45418509150102565468509151500ce007830b0be6464c44b889915062a6c4a08aa1151a3e2c4028f4508f612e40ca81930f1e3a6425a8095006604b434c869d0e261092021c30d139e119c8c9401b87ca03e412482a3216e062c1b4801b07a211c42b6804303ea079407b8801059602f2231c463079d119652e8a0d137e10a4533423394ba28344df823314bd118e232846288d728b406f8a3088c71bec1868463094a11aa231c00f06160c342f9846309361f3c531449b861a1bec24d448d81be299a232c7a908ca11b42468a830d962972232c7a908c91296236849b81be1184533448d801e11f4186846508ce12f423683ab08c2297a232c00f06160c342f988a10fb211f42328a63217a2a6a232c30d08ca29a44e783a508c111f6516847594461b2c5194463801e0c2c235846288cb0c3423244718492006c497446d801e2a1c25e83da88d713045134467938612f44e244658abe0f5c007830b0bda225c46f861f10c21e7a231c00f14622adc51643cf8106016c4eb42d391da2f9c1e78c0a85630b4c158437d99420df21c9c3cb072511861e482f288bf0eac2d782f287270d6c1c9442b8baa0f2c30441d983b22152070c0e10a6d055e1d9815681c312c407280e1109a1f34290870109c5109e1e48401a1463d4c87742b187ae1e0415843ff8d6e00841ea80d11d95098e2ae826280e3155c038415d8b7205721fec00f14c50fae2df86c4841316fc3cd420387be080a07bc0f704110f6e0078a7c87ab1d44347430f91e23f0a0acc3cb061d0326064815887a3062c2a243bd91ca02ba041c2cf01050ec61e48c8483eb0e440fa437d874e1f121a3c5df0f7d08464488210866738e40024133875616a4099830286470c8c1328e2a864713dc76343038baa0c0c2f843158ba60c52148c3cb0baa0a42179c5cf0abe0bca18dc68d0da211f44604315879a03a2187c3d907aa2f9a16ad0e90d861d6210fc3d90f0216bc0c2821f0be6203444b88990962123408242ad90062014143919a83f716bc0c285f31132228440287d91e7207ec8c6429186b62472147c3d7126d0a1e7a088df0fc50a162d5831484db12fc6784263897e14a2119c37d0c1d085e1ea80e7097e20320fec3e71fba0ab439b81f904d907ee1d48781079a39c41974101a05e201444c85650b0604020f8c52f101203b20f7c55d14c5073646988db1e821f5c0e641d9900a05ca0e6c1a102e73d043bf81870346072405441258abe04920b7cb27168a14bc5a04169858214ca0b0c3d909b505761d988051e8a13d40c941358bca088436f813482af3e2441c84f30b2105162c88ff7089a1cdc4a9413595f21be43408232824b0f440b084c30afe43ea08ec1610401030e0358fbc8183175449c40ad8bd20882038c5a903f6137485a405d80ba0b3c04180710bd602b402081c107be09240c48504815b01741dc82cf0106092403880c1024a386c191800f11ca2d0c09a89610fee))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc471828f100a296c8d7840310d905660c283a107ae225c44c88a1100a1f648d782b107e504560198115003604344e780330106016c85c8a95026b16b43c582cf0386236c2018851151a136453b4115821a00cc00d8115026a29a41e4803314d2273c2d7808300b6428c54688590806174442891970be104d601987b715410456019810d139e020c02d81011529037e06f902e821b06bc041c10d13aa043408a8083026a05644f485ad0306006a0acc01b02b226cc2d7818393c20a3c20189dc82b307e400d413593ae278c09a89e90e3a2634469413593c6275c09a89b3205e26344014135803601c40a789e4822b04d4086c115021a05640dc89010306075c4dc41838b5a06ec0a58a2282b3043408a81b90baa006c2f58a3102b226e42d781d514521edc0e78a230806281c4c9818303f507562d781b90baa28ac81782ad1451056600d815903f228aa0acc1b9037607ac511410d821a045608a815903aa33cc0418a3d124a075e038821083ab056408a8cf30f16020c01989c5037608b430081d482b3045404185ad003600cc5238a8d1d72085c4078a771e8a100c465411582b2075c08a8cf30b5e006c01982fd0f6e100c1168a6d0ad20ec208ac15903ae020c6798a85147a045481741d780662a8400d80330bd61edc0eb81cf124505660f28159051907960ac81618066273a0acc01b02c207e40ac416182c207c20a7c4d3019e1acc1e183131d26053c024910b092a187430d837282c307f467981610742079454241fd837600cc11641f1803600cc0fe81f083f3134c06781f883fb134c0678aa103f31acc18984031a7a3f3a0f8c1bb0106075c0198a47152a07ae1d081e58b520a420ebc03314d103a607489d683ab00cc51e90ef05f9070e0198aa121de291a0acc03305f904d601989ea821b28cc019c05d006604342f4805b04421b7c00d84d300e203e435182b51cfa29040ac80d2821b00cc4eb801b00e21ea40ea810d03860f2c2ea84d300661ec452085e50fea0884399874f0e9209dc3168569026a28e20eac03303720f3c08681d703a90786482854c83af17541e4803303f20df20eac7a9038700cc522410d8f6200cc51b40eb959e0abc56140e9a172278a06fc80505dd00ce3d48032815b15ec2a44033815a16b401980df077e006c383812b0fc2006c0d783ad0b5a1ec44ed90ef0baa236c412885114c2297c26c80bc81bf02b406f803300360eb438b90ef08020d6c46c837510820b8c0ea802081bf006c3d88245137d02b601987b114ce0e841ad80ad1462006c07489e901be243c24c839b193e215415c81d505c103a6075801a81bf00cc4e6864d015a28c454585d104920f9c3d88a6706b60e844f481e5079610ac1c98a9901d203746e987f50ad23d0c0478a74815b1ec453383c92146216442881e1003606bc32682331516100c26c8a74806704342d680ad0f62037c38b81eb03860b7c0d781d713ca00cc3fa89d883d7043487788d910822374469871701be02b41d6877f059e1ec45068a6303d606bc3fa89db0e6629242058187057643e412c884e83d71ec40f581af13b507ae1738a22821b02b40d787b114ce0d6c1d080ad13d2061c2ea83cb121e10ac100885510b203740aa88510036078451880f3151604342c08071153217943fa8a57057620b412186df03f904362068a930f62299c1ad83a1059e0bcc07484d91532155453a85e509ca153473a8377021907863d881f114cd02b63d8864d03d608f44df822f139a07844e4871706b602b43a982bd137908f60f582810c9a1ec437d823d015a1cdc131801b048a1c5c877835b0e4a236446d837510821f4c3eb82e30eee23844b6426383d61ec411e80ad0e6e1bec533807101f22a6415a83e102aa295c43d9129238d091685c8a6114be167405e41eb8f6207ac4df89b9084e27320f5c23d0f621bec038824504c61dfc0c290ef11a623743ec828503d62832142ccdd0b3d098e85c87b104c61c941e4846b102e28aa131ca61102e298a122c7b106ad08f63d8909683d7288c0f58a4883c307844df41d793a6075c5064233939a0404549422f81be27320ffc62d0996128a0fac805110907ae12286ce83bb002c0ee41598196262204ac0d10d7e0f047b640718036134c02e807103761edc32680951376291427e805d0b9e145c00d85eb02b1025603887b101be01c43db8aa100e206ec3db864d09b60f640da89e880e3017400d84d30b9e025451b8071148e07d406787a9035e29144eb83a703d603740fc81b901e61b7c3b88111054e0e0c03388250f5a1c1a0f5c5ad00ba006c87e855d0aae07aa0fcc0e7147907d604a805d00e2291c51b801b09a6173c28b85eb137616bc1d287a9148a056641291b10a3228fa038c05d012a28dc0ac8071103e29120f5c4ab147101c600d80cf00ba1acc1cf83130e1e144c0388a3e82c301741e781b919e628f20acc05d012a28dc1e689bb0b5e136a092d0ff07fd045e08b89da812b05643d4848d0a2e02540ac87a903ea11ac06f86df003607ac06783a10b9e27a42af812506b610ac1e5816101d20374303819d0ee107d604a81590f52037c0f8c3a113d20d0c21541eb83c2037c0f2c9e90796117a0f0c9b303ae27320acc5eb0f76025402e8517003617ac35981cf00860564067839f008e0c4c3fc851317be0c8a0acc5eb0382) (ReplayFast.packedGroup 6 0x3c64541b1801e317a0c1c00f13cd059e0078a1882c3003c5174159801e2f820abc00f1521054e0078bfa829f003c592414b801e29920a2c00f148504fe0078a96826b003c52a4133801e2a7a098c00f139504b60078a9c823b003c5394119801e2c3208ac00f17a504360078a008203003c5b140e9801e2d52071c00f173103860078aba81bf003c26240d7801e30c2060c00f181902f60078a88815f003c59d40a587b2177c19688e3101e16440d087370d6102663a981e0812b1d3c3704083814a1cb203ec7870f1217f2038c00f015d01761bf8e4680b7175c3c081850b72121c2148f4111be3fdc728859121d21d14290884d013212c418d4047879616e41d288c9040207644294043808625a43768ef90eda3cc2021c70f111e1bb479487731df500ce0078bb7184230542b38322804f003c5bc40258bb2061c3bf85b1070d006e1ac811c8027303c007c05d008e06d401985d3004a016c1d985af004e241c4eb83d9001e07340ab81ed0eca3a62007c02713ae00cc2e980250b5e003c00d8071147a0ab402380431412241c02d83b307ba10240a987e31ca23fdc2f98057112e371c009405b808e1edc0138a44808f003c06b80f90036134c03880271482038c069404381a21bca012c027004a26ea019c033148e009e021805b004e01f402385d30036155420185bf001e16bc04184e5020a238c4078855113217cc0a28095097e277446a81b5149603b452d4095801e278446a81b5149e03b452f40838ba6006c2aa84030b7e01c41d585af14e22a1c25f85f3043e226445089e51eaa1f640da832f03dd01f6019805b004e42e454a85af00fa052c530407d8066016c01390b9152a24ac03881b5042203a2013c05b004e010c00d8071075616bc0c2800f050200cc5508a990ba62a2c03e84f1010622148d78131025a100c2088a7501a612fc4f485f30182225a041c0331542174c2d7800f100a0ab442a89e911aa06d452b80ed14cd01f6007801b00e22a6454580331542174c0128a930306158c1568a7513d2101c069405b80b6010a013c7b7008e009c1d0801b00fa174c02180330e660cbc429885510b2237c402885100b616bc81785f312ca12fc08c8a510806292a013c043004e006a03ec07d0036003c02180250bd6040441f407d8086009400785eb02022f7a02dc05b003600942b4882e80b700948b140478086006c01988b70806465a021c00f0086016c02387810ba601f40c285af075617c444b88991e8a020c05e809507a60aec77e88490d86090c3068114817b174c2d785f111323d1442e80bc81071edc0414095836a2762041c07d0b5e011c021910d14921ccc408407d80b6020c021805b008e01f42e980df07a600944e68095137d037e2e9802515b22b5c1e68095920609da03ec01b001e025401289bd010626dc4df83a90231011e021805b008e0eac2d7803314b227ac54681b50ba229a4468881280b7010c02d80df00fa037c1ec85d5004a003c4de864d139a17c477e915b075a225c12386c301ba0c7c4df82430ff5037e2ea8187001e0a042d783ab02660c0c2f88131025a225c44c80c103e901f602d80430036003c04a8025137a26dc1d4807d137e0f74423407d804a003c00d8095136e0ea42ea824701be01f44e3405b8baa010c012805b02c216bc2f888991e8a070a02dc5d50066011c2d785f1114229643ec80ed027d010e086800f0502010c2e9805b030a16bc1d585f1112e22644028885205e46bc098812d01823d1407081b5022b21744f4410d8f6e038600782810086174c02d81850b5e0eac2f8889711322014442902f235e04c409680c111421f64070807111aa298c0b3881081c342f44ed40c191be3d043c083d91ca23fdc874859103920382041c0250181016e021805b0105040646a81c081af009484b405b8086009402d89c701ae037e012801b138a100c13689c080b7010c01285a900b6035e3db89be818306d44d940438182010c00d8033026a2a82021c043008d03060388047001e16bc0198a9b11aa27ac06085f111421f64487813e8087003c0218033152a2a6c09988d513d502f65338a5706aa2042041c5d3010616b43fe85f0810700944e6405b879a0e84012800f0c4a0c5477e873706a626d43618734808700cc0214047804a0582021c0df1529009e89f85690179009601281bb0bd600cc3dd4025804a006c02e8071148207e40a74025803607e4167800f0036025402380cf037600cc2f5814f0d66010c5ef85750645003e08a808300b6073c5148a2d001e00940d889b90f6e28c485c8a2b080616745124025839e0454516800f006628cc2e98a290106016c511810d1372009450381fb097e289401384031455009e08a810d1372020c080805a804b04540e78a2d001e020c2f3805b059e0bc435b80d703aa13940ac8a3106f2009c1c8802483ab0454041805b021a26e40808a2a839f0454041805b0a2e073c3db846a839f020c02d8115006611d20dccfa90df1045608a81b50105060e4e6902f15250566019878b11dd0456041805b022a04340c1801b0ba606e40ea85af02b2149c2e983a1039e10d20eac3a1138a073e36683208373020c02d8115021a060c0dc85af022a174c041805b02b2149c18e88cf115906e6086811507ae271c4e285a90d9a458c77e4183859e297c4df88cf0036)) (q (ReplayFast.packedGroup 6 0x2a8c84481b920d2026c08e845708b219d40cd8d230cea03fc1208d0f0946153423f8948823b348c22b84590cea16f424e85c5033623dc3a9874d067617f437c8693023a1eea04dcd230cea026c0b6819a8137012c55181b91a46074c08f83390fca41a4003908908ae1164006822300ea123c01480a1043a026c31b8301008502d629e85430541026e04d8c9f016a0edc3f685bd106a070208fc04b0c96001c08f81630142087417f815103ed074e14d833f1a4502e633a8075017107163ff843e83734224045c40300e1008e04580870051007e011801f01f506ce3da81748327166c2768951005105f621080a482e320ac0dc416b8d5e18b403e9118821b043471382611c69043612f82651d6103e6275862c81a7342c13c40ab87ca03e40db80ab1cfe05c40b5807109a6031c0698989021902ae07780aa809311dc02480a482bf06d4095c1750f7502ae0da81b702ea02ac26f87ba815706d40db8175035e02aa08ec3f507f20e72082c5bf0b720ecc4028f45020a0654639859b0f9102960528a5b0f720472052c11d0f5e029453b40ad86be05f2052c0a50f6a0472052c12b015a047453a81bd023a01c44e080a514de051c35d81730652283c525835302be234c795913a815b04740db81bd015a2702095c11d036e2772056c0ad166604ac59840ad815a30b45bf815f02e502b61e68ed50d9628e453a80ad13ed04ae4ee83a7079a0fb476a88eb0fb204ac1f981b3007904ae1e68ed511d61f644718f45100a237c4e08c73208227dc34b812b147102b603888eb0fb2237c1d383f3090e0d4c0568a0e825727042dc83a7079a0fcc243819306a6283c0958928834f0e041bf90e68317256483f8acc82e70e9c1e683f310a6177c1008855100a45242dc872502e5057e1f687df1ea21c645128cf314d9056620c91cd082d009e0db8026829b0f9c85941419146191c30d8fd508fe1062077c4d300e1038e26b81e281c3078410840d59bf6024c6f74049829a062c0ac81a71c0900ee1fd803a808306ec098403b837e06ec09887b1037e04cc0da81bf02ea00ec0c18f2b11a63d9c096403b837e05141da835d037606fc0ba80d5025600ec13f81c5008200ec13f821500922d6201dc03b068a057c01d820701aa04ac0df817503760d741da80418532010438780e08083084c160830719da0c9201dc0d5036a0d7416083b500820f7c6d780e301de00ec7f4900f19ee0c1c3d286eb0eae08fc30c81f280770f7c6d782c10e9a151c29c864f0dde1bac0a0810300760a8c1278904828311dc3258ede81df0b041ae81b501aa0124071c66b0eaa3e7482740d5836a0d741da804107be038c06a866b0ce60a9c0818665028103561da82c101c60d7418487031d6a03540df817507be03bc0e981ed075e41d20a0c2c10eaa19cc6d7823f071d038e1da835d1ca6035413f8b59042608548a68779053201260df817505820d747ce83b50092394c0f6914d04fe0d8411a404985820d747ce81b507be17fc827804912090386071814101c1057e0df817505820d747ce81bb076a010432f8b590a6608540f581ed026204ac17581410d2e1c3c183815f0df2135c76b41ed85820f7c06a8e5306123ad466c914d0e4603ba0f5c1bf01e907a61ef835083cf3f6c8b241cf8cb63f2a0e3c67f12cd06c635c86a8835b034403841a78316111470a418b829a056422784431c0d056622984510591053e3298348829b1e748b3845508963c0a09dc51f1dcd041e1cb837082030f3469a40f582ea04b2078c2ff029903561ca8007060903160a780e702b100f60ba8353039e0434038814b025a0d6c0a280c5031209741dd81af01aa1e4419581670306055c09d8e9d055e234c0b081c7007a04ca062c10d02960d4c1ad81450262073c0e0807102ea04b40568167090e237c06280e9855e0582062c0c509be23540998ed5027d03161e483cd02c2137c09940ad81a20b4201ec2c10dbe081c29981c50fea0cf415385511d6900ce342823e804f0fa42f381af036a062c01981ad02e205ac07a8baf11f2088418b86db0dae1bbc25380c5007a009c11c823b06ce0424045808f00e200a41f58e4f0dfe228c8ae403d807a009e0138101055e03a201ec03d022208fc04e822506cd00f601e808f087602b408381f70c3203c2083c1e90c8502b615586490bfa0b1438280ac818b179c07a8baf0dde0fa401981ad02d605c4463897f022200f4062807081eb06d41f485e7006606b40b8816b0e921d3c078c1cf02ea01c4096814b026a031c269862d078e0fac8a48156806703c418b80330e920fa42f38d8f01f203d445486f1021a069c08380ff020608dc34290590a0e07bc3bd40f187d2179c07c80f51152040c0da818b01e22ebc36b810d047e07ac1b340f187d2179c07c80f51152041c08181b5039e06bc0ba8033047e009c07080e303620c6434b890a806703e425381a7036a040c07880f506ce0dac019823b05d20be40f390ed005100ce0da836b0e9e1d2439b81cf034e06bc08380ff01f205d433c82310d0a231c82c86f103de1dec18781ed006507be2bd87b300e107b60d88ac705d907ae63782fb047502ae038812d026204fc0a5813501560e9c8e3815703cb144442a41e18b7216620ecc4731ff5003e0078b1882eb003c0ba41d7801e32ca0eac00f17fd073e0078cd28387) (q (ReplayFast.packedGroup 6 0x169c27c41d18f62052a0e1c7b102961ec43fa802702ae070c01e914883231ec40c8816883171c544f140998f621e2c39881d502d2062c4ae81d10db61b5c37385fd00e2171c06782410fda104c202857b0131075601381d50306052c0ab840b2291009e0ba802683eb16f43f641f3893e16120f8c031021507be018852b0a6107b6345828b0cb61b420f5c6031d590796047901a83473f6400ec6150346007421d41e39b32036c6d940ad9e8a432c05641d383a6385a0ecce8b1d1a04bc6f941d3825e3c3a0e4cf59175a1e9a0dac359035f3bc4700812f1dcd068e30b840f0905067e1d283a3136d062e377895c83033314464416982ea0704013c169004e055c0558161036a00f4466814a804f05a403881af02620ecc055816109a606d401e814b0792009c0f283f2804f205c01341698f5e04b209fc7b9027d053e2d98a92827f060409a813f017a1ec40998169026a04fc055814e83031edc09680bd03020ed41ae82c1037600ec0da813102c2060c2b98794830306043d8801a83031edc0968145017a0604467803b02c1060638b88e31e8a3a64020416982c20a240da8182829f35b40c1401b803627ac0db8132803704ec534813300e2067c1e5801b143a06cc0de80d11542273c35b8725148e072476589768037281409d801b14660abc534401b830204ec53483a3029e2a6c2ec818b003629620a7c13300e2133c0b48aa10ad6068c4e78487020a2a347a088550bba053a0d1c1bd0265062e099818b037a273a0c5c169154204ec53483cb090e1c947a08a4706be062a0c0c169027629a40c082af1465060654685dd152a2a8409d8a690652234c46e8f410fb2053e09d8a69079615c40d08155029d05a63da8132829f04ec534835306b60d645238a0502d2296209dc7b90265049635b8070823f047c0928e65023a3982092c0bb029e397208fce631cbe047c73340ed9e8e06041334059895e196c02c82931de503262f08f36815b0cb44db40978d2a025c77285231ded025e28e813a804300841ec8097037e1c940e940978042025c0de89c500e233cc09289b8804306f401081eb037a00844dd807101a2076415f90ff0191008603880ed03b2008451e8cf3024a287a010c07107660f642ef80d109a202b40e481a301ba04440108fa10f420d4c16e88e2804301c4068838509a21b0c01086b71c5e312c120805d0c060284878827d04323f320e4c80f1e820b74429872a81930b041dc83850492032476583df0b4609d2076c1bf033e1e640388117146e09241dc8e1a812f1e6419a81bd012e243407089bc812f0eb42ef81870efe095c0f185b9037e074c0768d0906aa0b7c4298c731f420b34389871b1e82072418f868b0cae025c0d141e3837a078c0f5c1bf137d078e2ef858683b301c406881bd0bbe0fb42c389bd146a05cc1a982d122bd074e0d98a67037a26fc48981b713b603843d78a68827340e409c40c593fa27fc50289d114061a244da40c1818a03020e7c16d027d0716157815282fb05f40e241cd8e06165a0acc03f02b102062dd8080821b0ccc191811d021907160058f008373110433d41b1888210b2052c5670149066e22880a482db1584052416b8ab202920a8c44b0149053e22480a4825f111c052411f888a029208ec4430149041e22a80a481b7114c05240bb889e029205cc399020d02d61f1814e8133179404c4033811e00ca02cc059039d02a65f182d2814318f40ec40958bca025204fc18706f502762dc81cc81370ecc054407581460b6a029c27313e9012e84384e5128d00361a38e508013181402440078096192c00380750cea2a8c00690890012088c22b809b0142348c088809d083a014c1358327019a09bc310821d058e0d2c8be8f1f0382163c21f4053813a014c003804b1546422422b809b0cea002408880a11a4618dc04f81bb0ef2094c06d409f814218dc325804b013a026c0039089083a115c5518675001204446918075216e13941f080b9005202ec04f80b5038240f42d240b982da39b204ec00700962a8c8448457013619d400481110142348c03a848f019e034406384a10c6e1be404e8779017213b421f40b98cea01d405c90f480a7001c0258aa32112115c04d864b0cea002408880a11a4601d42fe805300e2033c06880bf018e127c31b825509de16943bc80b9817210bc21f40538cea422422b809b00120444249805281e307443a68fed0b2a120448240b581720702050d08908ae026c05080710cea002425081108143422404d84570cea00240888071016a192c025848f1546422404d80a1053a0a6433a8075080603c408e811f0b2604a41658800823f124c24f81c4823b01d406340b5800e012c2478aa32112003410380a10c4601c405a90f50a7a222a05ad0890136115c33a80090221028622b86f88137012c8448457091e026c14f86f90cea066c0dc906901360a5c14d800700962a8c3258675016a267405081f704e21aaa050c2c305fe43b204dc1b920d20034111800700962a8c8448675091e192c691809b023a047c24881510a7602842f383310b4a23140fb40a1800e012c551908902a206e4834811f0c96123c04d811d18ee028435b800d000e012c5519069092214ec69182230cea18dc3bc906d07c604bc33a816b01721eea097c12f0361054633a819a823f001c325804b091e) (ReplayFast.packedGroup 6 0x3bc024801900e21bac0358411133a01ec09080a306c639b404a80ef009200f433f836500a6030e09c81ae814703bc01e802301fe0124013801d003201c4208899d0dd6017c035807b0242392475f87ca80f713a4077804902520e241c882cb054a19a43e5406b816e18f4035817b209e05e43d584e90a2a01ec33482070d0d01ee38780950406438c1a9801b036601ec0b68a6280f7067c1e682e5136612244f4405f8e6e009c00c8071004600f406e805f1c9201ec09381b3016a006c2be80859072276c4d989e90992275a03dc0ef004e01c4208802300be05244ce80490cca1cdc07f863d007a037405a801b0de21a1c08b88391a7201d64e982af13a9017e05b80ef003201c402480ff016a0bd42c6807a803303bc024863d01fe009c0608085016e017c07e84e50cca01ac03e80110b4a028c01c80c30032104483381a9068a01d2061c0c1016e13942d280a300d624140a0816301d9021607780490c7a03fc0138fdb083602743788241094600ec07a847f0cca2524833401d80e203bc00e8049010a03fc01386eb01de0124378848501de04b4061401d80de10e404280ef02ee386403780ff1bda009c0388485003a04b470b8fa901f6099470a8281056e125c159401d818203fc042807100de31a46338027054213942838f8f1f521e4c140801c810b03fc077808502ee035471b8f19005a140448840d5810a024c07f808501b60364037801102ee03bc06080d50a0e079c0a380011f5238ec37c8ec501f23e3c12f867512f627b206cc06f002205dc04980c10a7a3ea407786f91b6a0a8403840d58ce20362042c0ef01aa04bc07f804900aa1bc478b80df010a07bc002408581de3c5c71b82270109037e077812f1e2e38dc02a80df1a1646b4042cedd0dd6021478c40df81de04bc71b8f1704ca09e44f640d581de012478080d50de2074a06ac0ef00921bac07f8e3304ca03bc34b802d1afe009c78890071db601c4036812d01f60a0c14084d50255030e0778e0d1c2e3864702868b0cb212a406f8875117207b43688dff050231da059c0ef0166001406181511c2637f431d8e10818703bc7828e031e0e0cdc76c40b38336047406a8e0b1bea18ec7044081816e0274263407f80ce14b2023ca93138e278c0238a8480a34224452823a803b37b46fc88e11c29005e06180f6802b00540c58fa8802b01443f4800109ca030405b80bb0b4a007420c8797002a005a028cfdb082a01fc20b86150166012200bc0b7010202ec00b8050826702740c78f6a826303f43b180d8801f04fc007412d83ea003a056c0ad001d04ae0f5800e8233056400740fda37e003a07ac577001d0206040800e8193032400740ed81da003a010c021001d03a6196800e81b3163c007405f80be003a067cf47001d03062f0800e817b15bc00740b78b76003a05ac7af001d02be2f1800e813b16f40074047879617741d285b90e4a011c04e8d8a8133003c0d989b30042273204ac14d001d01062fd800e807b06fc007403b8c16003a013c1b7001d008e0de800e8027180c00740098012003e00781330322008c07a8013004e04c40a281530179009e0dd812a802704ac0208023025603d41d9803b02ce00f4471880f004e43a42c88e51089a0f7436187370026037415482430722094404a869718e6234c18f8134812b03d42dc83b3076a03bc37c80b70cd204441fd80a7230a0b5c2fe880b0e1a237466f403d8b7220147a2846e804f177c471880f1ca21f0401380c08077008c07a8071025603bc35b80d10482343c69c83fb05ba238c40790e90b223fdc36187370026055471790e10aa5008e011800f8f62003a011c00f0276009c0c1803b02c1003e0a58175025a01c41f681c1026605a4007809501de0fb40e08133013200f401380cf0f2203f401180af0e9605ec1b38e2302ce097c31b8e78815f0fb40e08133012a003c01180ef013203f43c880cf0dbe0e9c01e802704421734687840304021bc431b8579039e19b405781190092040c0ee402381de02643c880cf0dbe009c0aa81d70e96050c0ce8707110e069a007c095074e03bc1f681c10266026401e8027001e0fcc42a80710a2204c407480ef01321e440678027222a100c64f86b710be055c496904701b201741c8824b0af2073c0e4813d0046044402487ab18ee20740ec80b503ad02560e0813302be025403881c1026617940c48785013213942e185a50902033c3c8847f01d213e40ab90470c4e142c0ed8926812b17940778099012a08843a48071019e1f2a0afc3ed02bd07061f68799025505860b08cf3017906460138182831700547544007800e01220afc1c1004f009c0af41578a1e217a0a9cf4d026904fe2768576824b42244aa843a820f1be40f486e28177049405d8d9f020e318a05dc19b017631aa092c1e318cd04561e387bc808f177402340e981d2059a066c0cd138d035e4f489e306de276a066c517027e27341b789be8133033404c813e819b03d4013803d0296055c3be8182813303d43d8803d03860744013800f01ae0e9c04c818b18b6033206bd14902a503368a480d68133009c04c87b1032204c40e181d1019a003c1d3803d07e621547a2878d0b62071408a40cd801e00f409280cd18960e9c1dd85e51a7209e413d805d072209340ed87a707e61b6c42a85fd1e8a1c3438785031a86)))) (q (q (ReplayFast.packedGroup 6 0xd4c09b801b054e19dc08b8737033e040200fc009007e040c013801901de000400a86f90d2e000c04e849100223e3c2d284e70c5a3f54717803d2132007c15380591dd639640058a28803f19cc02140198012007c0b2803f0d860424011803d004e027400880ef016a1b9c0d98241025a44940148019004a26fc00d89b3139234b406686cb02aa39b44dd402581de0024084809d0dce128c23c80b50d86009c01283a5030a0054077800900224264081811f007a009c242801b0f0215f41e687a111c620141f78035008a34b44f489e5020a035a01ac01501de00240089099007e040c08f810909e216cc283841b231a0814086862b0069011602b8155022601145498e6d0f450116471880521620182012c1130d860054077800900224264081811f007a299c1d9801b13b6298c4898a5f0afa0f64874802501c203940314019801200fc07781090dce04b401480b501221b0c011803d0022426400c8e2904f2043402840198dce02d43618023007a009c00d8019139a02644e289bf0b6e21da00cc011016a006c2be86c3007a009c00c82c7008a045c69889da808b0e947d0401981de00240848241016a1b0c01e80270022426401f817b0eb6006404b80450c9e192c823804a803f1b0c0048109004600f4013809d0022426401f80ef010e019403380b50dce06cc251847f003e0dac3ad915f012e272402283ff1a16012e5dc810d0095011636186e30152185420d8117074a0fcc429885511be04140b790e9187d007e07780090212027437384a308fe090405a803f0206008c01e80270022426400a8053020e07a41a6861506a6007c20d83c500ba086408689b7168e2bc45a5804516a1014e37380b50d8600240848023007a004484c80ef11661c2c84983ff1a163bbc086835300a326dc5dc804b141a149400d404b979a2ed443b8bd6803f0db435e836a802b1bac0048027007e01fc00880b502060a9c00d8015145a2a1c00bccf313c900560b68009007e01fc08182a700220a540778e5902fa28a2008c0090182004432080a1004e01a427281650002032400b804b0b1a11fc00f40118012004408c8109007e03bc00a841b1f1e1854120812d114a00ec07a8905016a256a00ac0c10012004408c8001013a03bc03484e5019e103c0b285a5054211fc00a8171007501165dc8c5a802b03bc0e686f8802300440608023001200fc00e801500d2009c0488001002e3edc11c841f01ea002401f80c10046007400a8069004e000400b841902ca068a00bc0c100d200fc0998131120a3e5a00ac009007e008c00e841b0dfe185400b40118046002401f80150022007627281228023002401f80670122004410380ab002a3e5c1058017914a03d200ac009007e019c0488011040e082c05581650182046404e80f3005200042768915054211fc452803b01ea186c076841b0c3240dc07786f88023002406080ef00220464084801509ca42242a54015818200fc20d8f8f0c2a0904452854a8023002401f8067012208a401180110dfe048c07a8125127d0046004803f00ce024406084e504d2152c10788a4801303bc00881110102209c02280150926002428387f10836460c30a8617009202ec21d8051211210dc03980010a7603bc01e80b5020e0dac0214015802a3aa40244009801203bc0088111104e005c0248f590df10066165817b0eb604a472490de802f002433380ef002204440228ea90c7a010437580010032031c00e801701620a9a00ec0ef002204440228ea90082000400c80c70dd60344004863d0046009c00e805300be39640d980b5003628b450389d51372016c518405f81de004408880451d520344013803d00b302d408b816d039628b2029c669041a1a1a00ec0ef002204440228ea90082000400c80c701a200243338027007a05ec03b8669043608ac05a875b0b3e045c09c81b48033063427490f4801303bc00881110102209c0228023004e00f406084e50002002431e8ea900961bac87a849301a21cdc05a838d031a0e5c00188a703e60d3c4798269003233346cc8dbb00b2351a00cc01b022e067c03a800d0bbe040441d835901ce2882004c001001202ec87a8014802303bc07f801902ee01bc00880151f52024c0608001003a18e479b401d803a008c013803d03660294023c04714c1007e332861a803303bc024863d003a008c013803d01ba0064038801f08361e4c14081b3028e02d400d857d009a05ac4f18a93142a016c4e3404d94c6279454c89c9151e2b040ae880e803f01c402686b7009a1a5c001802700a6007c01e8023003201c402f8411016e0374035878709ce0b1415081490b9a02bc28a871f0036045c042888102b501ae0778027003201c402f803d00460124026806b00f6014c31e80dd0bfa19a404a823713de27b415789f4812b18f42fe8353016a19fc00d8af3022e15f46e1818101d501ee02686a500e101ae2088637058a1a9403d404d804e014c00f80ff003a03bc024801900e21bac02f8411016e0374251812d041211fc63b804d00d602cc31b82c500f703bc02481c71d9901ae013805301de007400c807101fe04b463b8d0f048200f401180490dd6017c035827900ba1e9c03d8d390d7a028c40e8094814702dc28a8341012b457c061407b8092143c118834d0e66030a029c05f007a009c01180ff003a) (q (ReplayFast.packedGroup 5 0x3400c400580e203bc03c801300921bac01c803f007a008c05a801b004e001c2ef83d90366100c010801f000a3a4425981a5102a23a43cf87370e7a153c026400581de01e400980490de2001400f800d1f3e06ac022400d807e01c40778010800b01e400f803f01de01c4006802b00261bc43758039002a0044002400d807e02d400d803d004201e400f80ef1d0a2f243ee80131172012474680270d0a1bc4375800713ea3a3c74883f108460032015c0ef00f20142010c013004e001c01f80ef00f2012434280b5003600ac00f81b30de21bac01c8015000a1a3c0108a02802b009c003803f016a006c02a80ef002a3bb478b8f230eda12cc41c402b80f203bc01b802b1f3e00b40178013009208c440e8ecd035a388201bc01f00aa01e401f810b0fba3fd401b8013008b00fc05a801b06a603bc024803d004e1a144e889f500460b344da40378a4619740d8401f804e03bc00f8e031af600fc03880b5013a006c0098049000e101401b86850cfa101c0888e31008a03740168ddb1072140476c80410de201b48a581971fa603c40128333062100de077801f1c0603fc72e804f00e2034401f80490d0a321c2508005002a3c1200fc01301de3c0402b8f03003e1da4785401f81de015c781803f1e02022404780591e12016c167805d03321c247f28f1b1ce6001401b801e80bb03bc3ba8ee280b703bc02c8f090e06191c0d9872e80b303bc02b8f030ede3c0202bc473007d014e46f9070803f18c400f403384ae097c86d80048013004c003c1b3007a276c4f480330046014c4f1832911b61f5c1b7800901de26cc4f289d105ae023c05380070221014e0458008806702d400d4007804e06cc4f480bd0206009c077805306a6274434281e5000e00ca029c0270046014c07f80c1079a0fcc8a4885513c63d1405b84e501d2015c38b8403154e2aa405684690d2e02e47a7405780a61e342da84031551014e0d9899880a3004c02440178036005c516404b8b6e2b1c5334045813a17f423f81fe80870304218843300fa265201fc0130011000603e8405000100e600980090116009c01c80b50366008c4f08a85138a2a2c54686bb065205cc52788d30c020d4c7958a28807300f452f40358212040c0414031895212cc72d40298b720ecc3bf85d9030e1cf41ec81e10d1246cc41c88e311d220141f7881501360682012c2791d96417a00fc1df1f7206e200cc005002b00c4298881903e10046013868507aa1a3c06880d31e9e092c01c8110801301c40208009007e040c011803d004e02740089099002a03bc0008019016a1be4717869709223e3c00185a509ce18b400d857d003e) (ReplayFast.packedGroup 4 0xe46798017005228c2007c023004e00fc07780b50036003c37c81b300261a14003803919e60054203847308b6001414380190222090406e88390e6e00ec0ad811b021e00940084019816a006c01c8027000e00141438803007a008c05380d1009600344da4015880600fa007c03f08061b0c01f80b500360274011802701de06cc3758013000e376c69690e901ba05544718805002a044407187ed0e5a117400780c4802b00fc05a801b013a00f401180ef014e042406880bf019601240258493080a010c00680cd1391003616b814f0329001600f803f00e202d401e801b000a023c0d98039001a340c1b6875113ea05fc0778103006221da008c487062100360068023007e00140d9808f00e2009c05a840301890036011803f000a0234044808f016a006c0098071004e001c00f80ef0212040c01c800d096634b40aa80f50a9e003c2cd801d0482064c01a868f22ba04c41fb400d800a03bc038803f0206023c0448109011a004c0138007016a006c41c8e1f0e6e00ec1208193006627b2002c01300e2009c003803f016a006c04e803d000a007c0778e0d0092100c01181b30de21bac709800d007212cc41c8df10e6e03fc89384a2801b177c01c84b3009a146c28e86d4800b008400f805500f200fc077801300921bc40028e8d1e2e))) (q (ReplayFast.packedGroup 3 0xf401389da800b1acc0074003800200f401189be8003003c34b8001016a1acc00a8023004e006c4d989cd138e0f342ef858710f245244de88d30c020d4c79589b88003003c35980b5001e006c02086e70de2004c00680090002040c01f808f004e001c01c800f0d2e00f4011840308ba00140058287008e234c43c8a028003003c34b8003007e03bc218800101f10036250800e801300fc20180270026001c01f801b004600246e180dd0da60312004c00f0d2e006c00680270026001c1e687810d6e0e945478a99142e045418c848704b6294c004835307be027a006c3a5001a345c40180531531002601380090036) (q (ReplayFast.packedGroup 1 0x299c0018a63016a00a400d40078006000401e800514ce0ecc2dc800f0d2e00fc06080bd18e6234c7a08007016a006c45882f71ca212c401c40078002) (ReplayFast.packedGroup 0 0xe2000401e802713b6001c000803d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37877 : (runProg 6 (evenMask 217) (s37877,get4 s37877 0) p37877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h60 h64 h72 h76 h80 h88 h98 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4947 u12 12) u20 20) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2479 80),Z6837,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3715,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1148,(R (R Z5027 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6032,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2666 120),Z7314,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4065 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1351,Z5209,Z1351,Z1351⟩,⟨(R u98 Z2164 98),Z6258,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u49 Z2907 49),Z7769,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z564,Z4442,Z564,Z564⟩,⟨(R u93 Z1485 93),(R Z5377 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z6576,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R (R Z4967 u12 12) u76 76),Z988,Z988⟩,⟨Z1770,Z5733,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6909,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1194,(R (R Z5056 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u98 Z1969 98),Z6076,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2757 u56 56),Z7499,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4086 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,Z5249,Z1377,Z1377⟩,⟨Z2205,Z6370,Z2205,Z2205⟩,⟨Z2979,Z7806,Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),Z4618,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5421,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),(R (R Z4985 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,Z5935,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z7054,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z3824,Z281,Z281⟩,⟨(R u93 Z1281 93),Z5093,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,⟨Z2785,Z7543,Z2785,Z2785⟩⟩,⟨⟨Z502,(R (R Z4117 u12 12) u76 76),Z502,Z502⟩,⟨Z1404,Z5301,Z1404,Z1404⟩,⟨Z2232,Z6416,Z2232,Z2232⟩,(R u60 Z3009 60)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4911 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5471,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6648,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,Z5996,Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z7139,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,⟨Z1328,Z5158,Z1328,Z1328⟩,⟨(R u45 Z2096 45),Z6180,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2831,Z7625,Z2831,Z2831⟩⟩,⟨⟨Z531,(R Z4266 u20 20),Z531,Z531⟩,⟨Z1444,(R Z5334 u20 20),Z1444,Z1444⟩,⟨(R u60 Z2250 60),Z6500,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3051⟩,⟨⟨Z920,(R (R (R Z4929 u12 12) u76 76) u103 103),Z920,Z920⟩,⟨(R u93 Z1591 93),Z5527,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6684,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,(R (R Z4953 u12 12) u76 76),Z968,Z968⟩,⟨(R u98 Z1752 98),Z5658,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2491 49),Z6851,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3722,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1154 24),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1945 u34 34),Z6040,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2681,Z7351,Z2681,Z2681⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1356,(R Z5214 u103 103),Z1356,Z1356⟩,⟨(R u98 Z2176 98),Z6270,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2933 113),Z7773,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4506,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5388 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3505,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1023,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1023,Z1023⟩,⟨Z1787,Z5742,Z1787,Z1787⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6951,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z255,Z3773,Z255,Z255⟩,⟨(R Z1198 u88 88),Z5064,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1983,Z6084,Z1983,Z1983⟩,⟨Z2768,Z7516,Z2768,Z2768⟩⟩,⟨⟨Z455,(R (R (R Z4091 u12 12) u76 76) u103 103),Z455,Z455⟩,⟨Z1383,(R Z5260 u103 103),Z1383,Z1383⟩,⟨Z2214,Z6378,Z2214,Z2214⟩,⟨Z2991,Z7821,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z756 80),(R Z4643 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),(R Z5435 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6616,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3589,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1070 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5960,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z7087,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3860,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1293 93),Z5102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6138,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2804,Z7548,Z2804,Z2804⟩⟩,⟨⟨(R Z506 u76 76),Z4130,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R Z5314 u20 20),Z1408,Z1408⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,Z3037⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4915 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5480,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z6660,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1120,(R (R Z5011 u12 12) u76 76),Z1120,Z1120⟩,⟨(R u98 Z1855 98),Z6004,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2605 113),Z7154,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3885,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1335,Z5176,Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z6202,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2869 120),Z7705,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z550,Z4318,Z550,Z550⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5340 u20 20),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u60 Z2259 60),Z6510,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3060 60)⟩,⟨⟨Z924,(R (R Z4935 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 Z1595 93),(R Z5543 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z6696,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,(R (R Z4957 u12 12) u76 76),Z972,Z972⟩,⟨(R u98 Z1756 98),Z5701,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2498 49),Z6858,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3739,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1164,(R (R Z5037 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u98 Z1956 98),Z6052,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2719 113),Z7373,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4075 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨(R u98 Z2180 98),Z6280,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u60 Z2947 60),Z7778,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨(R u93 Z1493 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R (R Z4977 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1799,(R Z5818 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z7001,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3799,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z5074 u20 20),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z1993,Z6092,Z1993,Z1993⟩,⟨(R u120 Z2773 120),Z7534,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z476,(R (R Z4097 u12 12) u76 76),Z476,Z476⟩,⟨Z1393,Z5271,Z1393,Z1393⟩,⟨Z2221,Z6386,Z2221,Z2221⟩,⟨(R Z2995 u124 124),Z7840,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4702,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1509 29),Z5453,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6624,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,Z5968,Z1836,Z1836⟩,⟨(R u49 Z2577 49),Z7091,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3868,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1309,Z5113,Z1309,Z1309⟩,⟨(R u72 Z2071 72),Z6148,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2810 u56 56),Z7554,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z510,Z4234,Z510,Z510⟩,⟨Z1412,(R (R Z5319 u20 20) u103 103),Z1412,Z1412⟩,⟨Z2240,Z6432,Z2240,Z2240⟩,Z3043⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5487 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),Z6668,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z5015 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u98 Z1859 98),Z6012,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2615 113),Z7209,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4051 u12 12) u76 76),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1343,(R Z5193 u20 20),Z1343,Z1343⟩,⟨Z2136,Z6214,Z2136,Z2136⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7710,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z556,Z4362,Z556,Z556⟩,⟨(R u29 Z1471 29),(R Z5350 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2279,Z6518,Z2279,Z2279⟩,(R u60 Z3067 60)⟩,⟨⟨Z930,(R (R (R Z4939 u12 12) u20 20) u76 76),Z930,Z930⟩,⟨(R u24 Z1617 24),(R Z5551 u103 103),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6740,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R (R Z4961 u12 12) u76 76),Z983,Z983⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5726 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2508 113),Z6865,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3759,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1187,(R (R Z5045 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u98 Z1963 98),Z6068,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2742,Z7493,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4081 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5230,Z1369,Z1369⟩,⟨Z2191,Z6352,Z2191,Z2191⟩,⟨(R u60 Z2962 60),Z7799,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4586,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1497 93),(R Z5410 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6602,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R (R Z4981 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5841,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2549 113),Z7011,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3818,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1254,(R Z5082 u20 20),Z1254,Z1254⟩,⟨Z2001,Z6108,Z2001,Z2001⟩,⟨Z2777,Z7539,Z2777,Z2777⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4103 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1400,Z5284,Z1400,Z1400⟩,⟨Z2225,Z6394,Z2225,Z2225⟩,(R u60 Z3000 60)⟩,⟨⟨(R u80 Z813 80),(R (R Z4907 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1531 93),Z5462,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z6636,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1096 24),(R (R Z5001 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1846 98),Z5980,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2587 49),Z7100,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨Z1321,Z5136,Z1321,Z1321⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6158,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 Z2817 120),Z7597,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z525,(R Z4258 u20 20),Z525,Z525⟩,⟨(R u60 Z1420 60),(R Z5328 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2244,Z6440,Z2244,Z2244⟩,(R Z3047 u124 124)⟩,⟨⟨Z901,(R (R Z4925 u12 12) u76 76),Z901,Z901⟩,⟨(R u29 Z1569 29),Z5521,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z6680,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,⟨(R Z1144 u88 88),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨Z2628,Z7309,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z334 72),(R (R (R Z4059 u12 12) u20 20) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1347,(R Z5199 u20 20),Z1347,Z1347⟩,⟨(R Z2157 u34 34),Z6238,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7720,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4390 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5368 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6528,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z936,(R (R (R Z4943 u12 12) u20 20) u76 76),Z936,Z936⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5565 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u80 Z2468 80),Z6799,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),(R (R (R Z4950 u12 12) u20 20) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1749 98),Z5603,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6848,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3716,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1149 24),(R (R Z5028 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6034,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2667 120),Z7344,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4066 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R u98 Z2170 98),Z6260,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2921 113),Z7770,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨(R u93 Z1486 93),(R Z5380 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z6578,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1017,(R (R Z4968 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1772,Z5736,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z6921,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),(R Z5057 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u120 Z2762 120),Z7513,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4087 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R Z5250 u103 103),Z1380,Z1380⟩,⟨Z2209,Z6372,Z2209,Z2209⟩,⟨Z2982,Z7808,Z2982,Z2982⟩⟩,⟨⟨(R Z748 u16 16),(R Z4623 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z6610,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z4986 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1823,Z5954,Z1823,Z1823⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7082,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z282,Z3825,Z282,Z282⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6128,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2787,Z7544,Z2787,Z2787⟩⟩,⟨⟨Z503,(R (R Z4118 u12 12) u76 76),Z503,Z503⟩,⟨Z1405,Z5302,Z1405,Z1405⟩,⟨Z2233,Z6418,Z2233,Z2233⟩,Z3015⟩,⟨⟨Z830,(R (R Z4912 u12 12) u76 76),Z830,Z830⟩,⟨(R u93 Z1536 93),Z5472,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z6654,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1109 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1852,Z5998,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z7145,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z3882,Z317,Z317⟩,⟨Z1329,(R Z5165 u103 103),Z1329,Z1329⟩,⟨Z2107,Z6184,Z2107,Z2107⟩,⟨(R Z2839 u103 103),Z7697,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4306 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1450,(R Z5335 u20 20),Z1450,Z1450⟩,⟨Z2253,Z6502,Z2253,Z2253⟩,(R u60 Z3054 60)⟩,⟨⟨Z921,(R (R Z4930 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1592 93),Z5531,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z6690,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R Z4954 u12 12) u76 76),Z969,Z969⟩,⟨(R u98 Z1753 98),Z5662,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2492 49),Z6852,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3733,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 Z1155 24),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1946 u34 34),Z6046,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2682 49),Z7363,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4071 u12 12) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1357,Z5216,Z1357,Z1357⟩,⟨(R u98 Z2177 98),Z6272,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u113 Z2934 113),Z7774,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4510,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5389 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6586,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩⟩,⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨Z1024,(R (R Z4972 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1788,(R Z5762 u103 103),Z1788,Z1788⟩,⟨Z2522,Z6952,Z2522,Z2522⟩⟩,⟨⟨Z256,Z3793,Z256,Z256⟩,⟨(R Z1199 u88 88),(R Z5065 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1984,Z6086,Z1984,Z1984⟩,⟨Z2770,Z7531,Z2770,Z2770⟩⟩,⟨⟨Z459,(R (R Z4093 u12 12) u76 76),Z459,Z459⟩,⟨Z1388,Z5261,Z1388,Z1388⟩,⟨Z2217,Z6380,Z2217,Z2217⟩,⟨Z2992,Z7825,Z2992,Z2992⟩⟩,⟨⟨Z767,Z4686,Z767,Z767⟩,⟨(R u29 Z1506 29),Z5438,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6618,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3591,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1076 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5962,Z1827,Z1827⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7088,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3861,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1299 93),Z5105,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2068 120),Z6140,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2805,Z7549,Z2805,Z2805⟩⟩,⟨⟨(R Z507 u76 76),Z4206,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1409,(R Z5316 u20 20),Z1409,Z1409⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,Z3038⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4916 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5481 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2381,Z6662,Z2381,Z2381⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3668,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,(R (R Z5012 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u98 Z1856 98),Z6006,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2612 113),Z7165,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3886,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1336,Z5177,Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z6208,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7706,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z551,Z4319,Z551,Z551⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5342 u20 20),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2269,Z6512,Z2269,Z2269⟩,(R u60 Z3061 60)⟩,⟨⟨Z925,(R (R Z4936 u12 12) u76 76),Z925,Z925⟩,⟨Z1604,Z5545,Z1604,Z1604⟩,⟨Z2435,Z6704,Z2435,Z2435⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R (R (R Z4958 u12 12) u76 76) u103 103),Z979,Z979⟩,⟨(R u98 Z1757 98),Z5711,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2505 49),Z6859,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3741,Z194,Z194⟩,⟨Z1167,(R (R Z5040 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u98 Z1957 98),Z6058,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2720 113),Z7390,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,(R (R Z4077 u12 12) u76 76),Z406,Z406⟩,⟨Z1363,Z5222,Z1363,Z1363⟩,⟨(R u98 Z2182 98),Z6284,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2953,Z7789,Z2953,Z2953⟩⟩,⟨⟨(R Z694 u16 16),(R Z4558 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6594,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R (R Z4978 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1800,(R Z5823 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z7002,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3800,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z5075 u20 20),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z1996,Z6094,Z1996,Z1996⟩,⟨(R u120 Z2774 120),Z7535,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z478,(R (R Z4099 u12 12) u76 76),Z478,Z478⟩,⟨Z1394,Z5275,Z1394,Z1394⟩,⟨Z2222,Z6388,Z2222,Z2222⟩,⟨(R Z2996 u124 124),Z7844,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4904 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1510 29),(R Z5456 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6630,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z7092,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1310,(R Z5119 u103 103),Z1310,Z1310⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6150,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R Z2811 u56 56),Z7555,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z511 u76 76),Z4246,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1413,(R Z5321 u20 20),Z1413,Z1413⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,Z3044⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4922 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5489,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z6674,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R (R Z5016 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u98 Z1860 98),Z6014,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2616 113),Z7257,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4054 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1344,(R Z5194 u20 20),Z1344,Z1344⟩,⟨Z2146,Z6216,Z2146,Z2146⟩,⟨(R u120 Z2878 120),Z7712,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z557,Z4378,Z557,Z557⟩,⟨(R u29 Z1472 29),(R Z5351 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2290 u76 76),Z6520,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u60 Z3068 60)⟩,⟨⟨Z932,(R (R (R Z4940 u12 12) u20 20) u76 76),Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5557,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6772,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,(R (R Z4964 u12 12) u76 76),Z984,Z984⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5730 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2510 113),Z6876,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,(R (R Z5046 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨Z2743,Z7494,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4082 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,Z5233,Z1370,Z1370⟩,⟨Z2197,Z6360,Z2197,Z2197⟩,⟨Z2964,Z7800,Z2964,Z2964⟩⟩,⟨⟨Z715,(R Z4591 u103 103),Z715,Z715⟩,⟨(R u93 Z1498 93),(R Z5411 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6603,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R (R Z4982 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5846,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),Z7016,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3820,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1255 29),(R Z5083 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,⟨Z2778,Z7540,Z2778,Z2778⟩⟩,⟨⟨Z491,(R (R Z4113 u12 12) u76 76),Z491,Z491⟩,⟨Z1401,(R Z5287 u103 103),Z1401,Z1401⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,(R u60 Z3004 60)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4908 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1532 93),Z5464,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z6638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1098 24),(R (R Z5002 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u98 Z1847 98),Z5986,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2588 49),Z7120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z3878,Z298,Z298⟩,⟨Z1322,Z5137,Z1322,Z1322⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u120 Z2818 120),Z7598,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z528,(R Z4261 u20 20),Z528,Z528⟩,⟨(R u60 Z1426 60),(R Z5330 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2245 60),Z6442,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z904 u20 20),(R (R Z4926 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),Z5522,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2396 45),Z6681,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3706,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1145 u88 88),(R (R Z5022 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1873 45),Z6022,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7311,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4061 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,(R (R Z5200 u20 20) u103 103),Z1348,Z1348⟩,⟨(R Z2158 u34 34),Z6242,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2893,Z7721,Z2893,Z2893⟩⟩,⟨⟨(R Z561 u76 76),Z4402,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5371 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6570,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z953,(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),Z953,Z953⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5567,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6809,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z962,(R (R (R Z4951 u12 12) u20 20) u76 76),Z962,Z962⟩,⟨(R u98 Z1750 98),(R Z5631 u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6849,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3718,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1151 24),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨(R u120 Z2673 120),Z7345,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4067 u12 12) u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1354,Z5212,Z1354,Z1354⟩,⟨(R u98 Z2171 98),Z6262,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u113 Z2927 113),Z7771,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4483 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5381 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),Z6580,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,(R (R Z4969 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1782,Z5737,Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6948,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨(R Z1196 u88 88),Z5059,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1978,Z6080,Z1978,Z1978⟩,⟨(R u120 Z2763 120),Z7514,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨Z2210,Z6374,Z2210,Z2210⟩,⟨Z2989,Z7810,Z2989,Z2989⟩⟩,⟨⟨Z750,(R Z4626 u103 103),Z750,Z750⟩,⟨(R u29 Z1503 29),(R Z5423 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z6612,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3574,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u29 Z1044 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5956,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z7084,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3830,Z283,Z283⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2054 u8 8) u56 56),Z6134,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2801,Z7546,Z2801,Z2801⟩⟩,⟨⟨Z504,(R (R Z4119 u12 12) u76 76),Z504,Z504⟩,⟨Z1406,Z5312,Z1406,Z1406⟩,⟨Z2234,Z6420,Z2234,Z2234⟩,Z3016⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6656,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1111 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1853,Z6000,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z7146,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z318,Z3883,Z318,Z318⟩,⟨Z1330,(R Z5166 u103 103),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6192,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2867 120),Z7698,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4310 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1460 u76 76),(R Z5338 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u60 Z2254 60),Z6504,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u60 Z3055 60)⟩,⟨⟨Z922,(R (R Z4931 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1593 93),Z5532,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),Z6692,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z4955 u12 12) u76 76),Z970,Z970⟩,⟨(R u98 Z1754 98),(R Z5682 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2495 49),Z6856,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3735,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 Z1158 24),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1948,Z6048,Z1948,Z1948⟩,⟨(R u49 Z2693 49),Z7370,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4073 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1358,Z5217,Z1358,Z1358⟩,⟨Z2178,Z6274,Z2178,Z2178⟩,⟨Z2942,Z7776,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4522 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5391 u20 20) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6588,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z4973 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1789,Z5777,Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6953,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z265,Z3794,Z265,Z265⟩,⟨Z1200,Z5071,Z1200,Z1200⟩,⟨Z1986,Z6088,Z1986,Z1986⟩,⟨(R u120 Z2771 120),Z7532,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z465,(R (R Z4094 u12 12) u76 76),Z465,Z465⟩,⟨Z1391,Z5262,Z1391,Z1391⟩,⟨Z2219,Z6382,Z2219,Z2219⟩,⟨(R Z2993 u124 124),Z7830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z776,Z4687,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6620,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R u93 Z1077 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5964,Z1828,Z1828⟩,⟨Z2575,Z7089,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z287 72),Z3864,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1304,(R Z5107 u103 103),Z1304,Z1304⟩,⟨(R u72 Z2069 72),Z6142,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2807,Z7550,Z2807,Z2807⟩⟩,⟨⟨(R Z508 u76 76),Z4210,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1410,(R Z5317 u20 20),Z1410,Z1410⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,Z3041⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4919 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5482 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,Z6664,Z2382,Z2382⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1128,Z1128⟩,⟨(R u98 Z1857 98),Z6008,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2613 113),Z7206,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z3899 u12 12) u76 76),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1341,Z5181,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6210,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2872 120),Z7707,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z554,Z4330,Z554,Z554⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5343 u20 20),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2270,Z6514,Z2270,Z2270⟩,(R u60 Z3062 60)⟩,⟨⟨Z926,(R (R (R Z4937 u12 12) u20 20) u76 76),Z926,Z926⟩,⟨Z1606,Z5549,Z1606,Z1606⟩,⟨(R Z2456 u64 64),Z6724,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R Z4959 u12 12) u76 76),Z980,Z980⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5712,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1174,(R (R Z5041 u12 12) u76 76),Z1174,Z1174⟩,⟨(R u98 Z1961 98),Z6060,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2731,Z7490,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4078 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z5223,Z1364,Z1364⟩,⟨Z2185,Z6288,Z2185,Z2185⟩,⟨(R u60 Z2958 60),Z7797,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4566,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5403 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R (R Z4979 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1801,(R Z5826 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2529 49),Z7004,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3811,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z5078 u20 20),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z1998,Z6096,Z1998,Z1998⟩,⟨(R u120 Z2775 120),Z7536,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4101 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1395,Z5278,Z1395,Z1395⟩,⟨Z2223,Z6390,Z2223,Z2223⟩,⟨(R Z2998 u124 124),Z7846,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1527 93),Z5458,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6632,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R Z4997 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1838,Z5976,Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z7093,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1311,Z5125,Z1311,Z1311⟩,⟨(R u72 Z2074 72),Z6154,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2812 u56 56),Z7559,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1414,(R Z5322 u20 20),Z1414,Z1414⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,Z3045⟩,⟨⟨Z883,(R (R Z4923 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1567 29),Z5493,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z6676,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R (R Z5019 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1864,Z6016,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z7285,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4055 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1345,(R Z5197 u20 20),Z1345,Z1345⟩,⟨Z2152,Z6220,Z2152,Z2152⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7715,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z558,Z4381,Z558,Z558⟩,⟨(R u29 Z1473 29),(R Z5353 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6522,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u60 Z3072 60)⟩,⟨⟨Z933,(R (R (R Z4941 u12 12) u20 20) u76 76),Z933,Z933⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5558,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6797,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R (R Z4965 u12 12) u76 76),Z985,Z985⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5731 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2511 113),Z6887,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,(R (R Z5049 u12 12) u76 76),Z1192,Z1192⟩,⟨(R u98 Z1967 98),Z6072,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2751,Z7495,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4083 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1374,Z5234,Z1374,Z1374⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨Z2965,Z7801,Z2965,Z2965⟩⟩,⟨⟨Z722,Z4602,Z722,Z722⟩,⟨(R u93 Z1499 93),(R Z5417 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6604,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1039,Z1039⟩,⟨(R Z1815 u97 97),Z5856,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7017,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3821,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1260 29),(R Z5086 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2032,Z6116,Z2032,Z2032⟩,⟨Z2779,Z7541,Z2779,Z2779⟩⟩,⟨⟨Z492,(R (R Z4114 u12 12) u76 76),Z492,Z492⟩,⟨Z1402,(R Z5290 u103 103),Z1402,Z1402⟩,⟨Z2230,Z6408,Z2230,Z2230⟩,(R u60 Z3005 60)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4909 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1533 93),(R Z5465 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6640,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1099 24),(R (R Z5003 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u98 Z1848 98),Z5988,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2589 49),Z7137,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1323,Z5142,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6164,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),Z7605,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z529,(R Z4263 u20 20),Z529,Z529⟩,⟨Z1440,(R Z5331 u20 20),Z1440,Z1440⟩,⟨Z2247,Z6444,Z2247,Z2247⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z906 u20 20),(R (R Z4927 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5524 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z6682,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3708,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1146,(R (R Z5023 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1894,Z6024,Z1894,Z1894⟩,⟨(R u120 Z2660 120),Z7312,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4062 u12 12) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1349,(R Z5202 u20 20),Z1349,Z1349⟩,⟨Z2159,Z6244,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z7725,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4414,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5374 u20 20) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6572,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4945 u12 12) u20 20) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5591,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6810,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R (R Z4952 u12 12) u76 76),Z967,Z967⟩,⟨(R u98 Z1751 98),Z5646,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3719,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1152 24),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1940,Z6038,Z1940,Z1940⟩,⟨(R Z2678 u124 124),Z7346,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4069 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1355,Z5213,Z1355,Z1355⟩,⟨(R u98 Z2173 98),Z6268,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u113 Z2928 113),Z7772,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4490,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5384 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z6582,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R (R Z4970 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1783,Z5741,Z1783,Z1783⟩,⟨(R u113 Z2519 113),Z6950,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R Z1197 u88 88),Z5060,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1982,Z6082,Z1982,Z1982⟩,⟨(R u120 Z2764 120),Z7515,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5256,Z1382,Z1382⟩,⟨Z2212,Z6376,Z2212,Z2212⟩,⟨Z2990,Z7820,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),(R Z4627 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),Z5429,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6614,Z2329,Z2329⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,(R (R Z4990 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1825,Z5958,Z1825,Z1825⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7086,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3854,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1292 93),Z5100,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6136,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2802,Z7547,Z2802,Z2802⟩⟩,⟨⟨Z505,(R Z4126 u20 20),Z505,Z505⟩,⟨Z1407,(R Z5313 u20 20),Z1407,Z1407⟩,⟨Z2235,Z6422,Z2235,Z2235⟩,Z3018⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4914 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5476,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6658,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z5010 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1854,Z6002,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7152,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3884,Z320,Z320⟩,⟨Z1333,(R Z5171 u103 103),Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z6200,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7703,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z536 u12 12),Z4314,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5339 u20 20),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2256 60),Z6508,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u60 Z3056 60)⟩,⟨⟨Z923,(R (R Z4932 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1594 93),Z5541,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),Z6694,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3462,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R (R Z4956 u12 12) u76 76),Z971,Z971⟩,⟨(R u98 Z1755 98),Z5693,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2497 49),Z6857,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3737,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1161,(R (R Z5036 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u98 Z1951 98),Z6050,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2708 113),Z7372,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4074 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1359,Z5220,Z1359,Z1359⟩,⟨(R u98 Z2179 98),Z6278,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2946,Z7777,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4523 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6590,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R (R Z4974 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1791,(R Z5817 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6957,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3795,Z267,Z267⟩,⟨(R u24 Z1203 24),Z5072,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1987,Z6090,Z1987,Z1987⟩,⟨(R u120 Z2772 120),Z7533,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z466,(R (R Z4095 u12 12) u76 76),Z466,Z466⟩,⟨Z1392,Z5267,Z1392,Z1392⟩,⟨Z2220,Z6384,Z2220,Z2220⟩,⟨(R Z2994 u124 124),Z7835,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4690,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1508 29),Z5442,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6622,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5966,Z1835,Z1835⟩,⟨(R u49 Z2576 49),Z7090,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3866,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨(R u120 Z2070 120),Z6146,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2809 u56 56),Z7553,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z509 u76 76),Z4218,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1411,(R Z5318 u20 20),Z1411,Z1411⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,Z3042⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4920 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5486 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z6666,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,(R (R Z5014 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u98 Z1858 98),Z6010,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2614 113),Z7207,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4050 u12 12) u76 76),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1342,Z5186,Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6212,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7709,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z555,Z4350,Z555,Z555⟩,⟨(R u29 Z1468 29),(R Z5347 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,Z6516,Z2273,Z2273⟩,(R u60 Z3066 60)⟩,⟨⟨Z927,(R (R (R Z4938 u12 12) u20 20) u76 76),Z927,Z927⟩,⟨(R u24 Z1611 24),Z5550,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R Z2457 u16 16),Z6735,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,(R (R Z4960 u12 12) u76 76),Z981,Z981⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5725 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,(R (R Z5042 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u98 Z1962 98),Z6066,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2734,Z7492,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4079 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1368,Z5225,Z1368,Z1368⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u60 Z2959 60),Z7798,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4583,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),(R Z5407 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6601,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R (R Z4980 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5837 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2531 49),Z7009,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3813,Z272,Z272⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R Z5080 u20 20) u103 103),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z1999,Z6106,Z1999,Z1999⟩,⟨(R u120 Z2776 120),Z7537,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4102 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1396,Z5283,Z1396,Z1396⟩,⟨Z2224,Z6392,Z2224,Z2224⟩,Z2999⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4906 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1528 93),Z5459,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z6634,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z5000 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u98 Z1845 98),Z5978,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2586 49),Z7099,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1315,Z5127,Z1315,Z1315⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6156,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u120 Z2815 120),Z7562,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z524,(R Z4254 u20 20),Z524,Z524⟩,⟨(R u60 Z1417 60),(R Z5327 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2243,Z6438,Z2243,Z2243⟩,(R Z3046 u124 124)⟩,⟨⟨Z900,(R (R Z4924 u12 12) u76 76),Z900,Z900⟩,⟨(R u29 Z1568 29),Z5498,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z6678,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨(R Z1143 u88 88),(R (R Z5020 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,Z6018,Z1869,Z1869⟩,⟨Z2626,Z7307,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z332 72),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1346,(R Z5198 u20 20),Z1346,Z1346⟩,⟨Z2155,Z6224,Z2155,Z2155⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7716,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4382,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5358 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6524,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z934,(R (R (R Z4942 u12 12) u20 20) u76 76),Z934,Z934⟩,⟨(R u80 Z1644 80),(R Z5560 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6798,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R (R Z4966 u12 12) u76 76),Z986,Z986⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6893,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z5050 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u98 Z1968 98),Z6074,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2754,Z7497,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4085 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z5246,Z1376,Z1376⟩,⟨Z2199,Z6368,Z2199,Z2199⟩,⟨Z2978,Z7805,Z2978,Z2978⟩⟩,⟨⟨Z724,Z4615,Z724,Z724⟩,⟨Z1500,Z5418,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3564,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1040 u88 88),(R (R Z4984 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5862,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3823,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1278,(R Z5087 u20 20),Z1278,Z1278⟩,⟨Z2035,Z6118,Z2035,Z2035⟩,⟨Z2780,Z7542,Z2780,Z2780⟩⟩,⟨⟨Z495,(R (R Z4115 u12 12) u76 76),Z495,Z495⟩,⟨Z1403,Z5296,Z1403,Z1403⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,(R u60 Z3006 60)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4910 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1534 93),Z5468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6644,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1107 24),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1849,Z5994,Z1849,Z1849⟩,⟨(R u49 Z2590 49),Z7138,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z3880,Z314,Z314⟩,⟨Z1327,Z5146,Z1327,Z1327⟩,⟨(R u45 Z2095 45),Z6178,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2822 120),Z7614,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z530,(R Z4265 u20 20),Z530,Z530⟩,⟨Z1441,(R (R Z5332 u20 20) u103 103),Z1441,Z1441⟩,⟨(R u60 Z2248 60),Z6498,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z907 u20 20),(R (R Z4928 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z6683,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3710,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1147 u88 88),(R (R Z5024 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z6030,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2661 120),Z7313,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4063 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1350,(R Z5207 u20 20),Z1350,Z1350⟩,⟨(R Z2162 u34 34),Z6252,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u49 Z2902 49),Z7730,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z563 u76 76),Z4435,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5376 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6574,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4946 u12 12) u20 20) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 Z2478 128),Z6811,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37877 ok37877)
