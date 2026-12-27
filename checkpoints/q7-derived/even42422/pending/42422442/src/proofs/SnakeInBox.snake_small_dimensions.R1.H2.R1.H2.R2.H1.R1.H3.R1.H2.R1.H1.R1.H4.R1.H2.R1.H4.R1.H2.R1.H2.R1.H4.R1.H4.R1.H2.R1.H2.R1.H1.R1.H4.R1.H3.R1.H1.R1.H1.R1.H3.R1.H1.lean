import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s15493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138005084799080) (lf 57349) (lf 57349)) (lf 1417261) (lf 1843417) (lf 83572547584016)) (node (lf 11476787339) (lf 12416639129) (lf 7449944167) (lf 6641602571436743295004)) (node (lf 46732801155093) (lf 55531042086981) (lf 16577880247) (lf 1490998)) (node (lf 84122774184073) (lf 5436448785) (lf 3195173) (lf 1130512368188047382))) (node (node (node (lf 2483200005) (lf 114359142055956) (lf 2483200005) (lf 2483200005)) (lf 12282388627) (lf 14832738461) (lf 105562780467216)) (node (lf 112709673787525) (lf 1548459) (lf 197919140266084) (lf 9371810766343270563868)) (node (lf 117110136348821) (lf 13356277897) (lf 1153056760913395896) (lf 100067638165556)) (node (lf 1269899) (lf 1744981) (lf 3342661) (lf 16846323828))) (node (node (node (lf 4764803079) (lf 140750642741316) (lf 4764803079) (lf 4764803079)) (lf 9002857885867424759956) (lf 12987084341976450662480) (lf 117657408552976)) (node (lf 87420906365063) (lf 12953559221) (lf 15906676909) (lf 7822239229252087496734)) (node (lf 100615582834835) (lf 13758980235) (lf 9445881521099197104318) (lf 112163071557696)) (node (lf 999903581552459918) (lf 9003002018649834291348) (lf 3277145) (lf 16845176880))) (node (node (lf 1122313) (lf 9076653869361651925158) (lf 7315726437) (lf 98966247473176)) (node (lf 114908697059469) (lf 17114341567) (lf 16443662515) (lf 7084360466799689891884)) (node (lf 7895918115861830975622) (lf 8707854109071898132620) (lf 3178761) (lf 1130512367516958732)) (node (lf 161635054829607) (lf 9076770979996205891734) (lf 3211625) (lf 1130533261996294212)))) (node (node (node (node (lf 1204357) (lf 135249057988616) (lf 1204357) (lf 1204357)) (lf 59926403915789) (lf 1810643) (lf 85771570872336)) (node (lf 42333143932939) (lf 12416622745) (lf 7986864231) (lf 100066027552796)) (node (lf 99516071190675) (lf 1459221260487139332) (lf 16577781975) (lf 1572928)) (node (lf 119309428007063) (lf 14027432081) (lf 3391797) (lf 1130533258909286422))) (node (node (node (lf 10000343173) (lf 135249997512726) (lf 10000343173) (lf 10000343173)) (lf 31339638579221) (lf 794719) (lf 139647641436176)) (node (lf 95118293049477) (lf 1466539) (lf 24160051300) (lf 139648446742556)) (node (lf 7822230218758660702340) (lf 14564335813) (lf 2056315) (lf 112162266251316)) (node (lf 103914386137229) (lf 64327135043605) (lf 3342663) (lf 1130511269750145062))) (node (node (node (lf 4764917767) (lf 135253889826896) (lf 4764917767) (lf 4764917767)) (lf 31339772698647) (lf 1585337444088873040) (lf 7084261376612771282968)) (node (lf 86871083442310) (lf 12685058205) (lf 8523735147) (lf 7896071241543333707806)) (node (lf 118208171548823) (lf 44535388872717) (lf 2105599) (lf 117660629778496)) (node (lf 1315106070263537668) (lf 65426915254295) (lf 3473755) (lf 1130511270958104632))) (node (node (lf 1188963496839159812) (lf 1515577) (lf 7852630117) (lf 7896071238244798824472)) (node (lf 114358941237384) (lf 70922862534705) (lf 2007157) (lf 105564659515436)) (node (lf 1253401) (lf 5436399631) (lf 3408145) (lf 1130504671069667342)) (node (lf 15503646887) (lf 48934106603545) (lf 3285391) (lf 138001997692998)))) (node (node (node (node (lf 80273610948740) (lf 7674521152677973508110) (lf 80273610948740) (lf 80273610948740)) (lf 1062944631225090188) (lf 1827019) (lf 7084261372214724771856)) (node (lf 42334217805837) (lf 516157) (lf 6912794663) (lf 1277980)) (node (lf 86321931657349) (lf 125908377247941) (lf 140204310323415) (lf 1671244)) (node (lf 7969822186296669536392) (lf 1728595) (lf 3391803) (lf 16845684774))) (node (node (node (lf 13221601413) (lf 11140464678) (lf 13221601413) (lf 13221601413)) (lf 134702322573477) (lf 8523604055) (lf 7084369458605781860368)) (node (lf 7526974222789667537028) (lf 9224227824150015983770) (lf 16040943787) (lf 7084324430306089467934)) (node (lf 17044108140563) (lf 118761216065732) (lf 2056427) (lf 7527136373262611120182)) (node (lf 990895282651873420) (lf 134704738771141) (lf 3359055) (lf 137999850209318))) (node (node (node (lf 11208302727) (lf 16509747304) (lf 11208302727) (lf 11208302727)) (lf 93694038668630720082395158) (lf 876645) (lf 94568200896536)) (node (lf 44531361898509) (lf 4362592311) (lf 17248936173) (lf 117658348077086)) (node (lf 100615985488019) (lf 121510062301381) (lf 2105537) (lf 117661971955796)) (node (lf 12148056197) (lf 103366625961301253300994070) (lf 3440993) (lf 138001058168888))) (node (node (lf 9731907717) (lf 35737953542169) (lf 6778560549) (lf 139648178307096)) (node (lf 12013707411) (lf 11806492703664705568816) (lf 16443547829) (lf 117659287601196)) (node (lf 31337759301641) (lf 7449698319) (lf 3375389) (lf 1130511268542185492)) (node (lf 11208532105) (lf 14564384981) (lf 3187075) (lf 1071971068778758224)))) (node (node (node (node (lf 4630585349) (lf 9530310670) (lf 4630585349) (lf 4630585349)) (lf 3691421747) (lf 2056395) (lf 7084324422609508073488)) (node (lf 95118293049483) (lf 1007679) (lf 16577781959) (lf 7896026204447548293148)) (node (lf 117108257235077) (lf 14430036103) (lf 16577896665) (lf 1753174)) (node (lf 253979) (lf 14295916691) (lf 3506497) (lf 16845946950))) (node (node (node (lf 1105927) (lf 17180917808) (lf 1105927) (lf 1105927)) (lf 103915996881045) (lf 17114587351) (lf 105562780467216)) (node (lf 1171471) (lf 4362575901) (lf 1639370194458083372) (lf 1294366)) (node (lf 47830836371475) (lf 118761216065672) (lf 141304358953199) (lf 116560447045686)) (node (lf 10551960982613777399822) (lf 9003002018649834406084) (lf 3424597) (lf 138001863180336))) (node (node (node (lf 13355835527) (lf 135256305746036) (lf 13355835527) (lf 13355835527)) (lf 101717107859607) (lf 1990885) (lf 112160387203096)) (node (lf 44533509398541) (lf 8523341879) (lf 17181819088) (lf 116559775957036)) (node (lf 118208171532423) (lf 130306960629901) (lf 3293443) (lf 138005084799003)) (node (lf 125906229502117) (lf 135804116066455) (lf 3162467) (lf 1130538758749208632))) (node (node (lf 1187977) (lf 12953526455) (lf 16443547845) (lf 7895918118056491204636)) (node (lf 7748434236364146507923) (lf 140750441922748) (lf 69826975031351) (lf 1474612)) (node (lf 48929945329673) (lf 12322920488879407054862) (lf 3408159) (lf 1130533258775068692)) (node (lf 12349374600) (lf 14564384921) (lf 3383707) (lf 1130533263338471512))))) (node (node (node (node (node (lf 1161938600137375748) (lf 138005219033192) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 26941055131661) (lf 1777817) (lf 83572547584016)) (node (lf 13624270987) (lf 12953526453) (lf 7986815079) (lf 7084324429206577840156)) (node (lf 46732801187861) (lf 46734412128261) (lf 17114783975) (lf 139650191573046)) (node (lf 101715094462613) (lf 6510223377) (lf 3309861) (lf 1130517865746268182))) (node (node (node (lf 4630683653) (lf 135249863294996) (lf 4630683653) (lf 4630683653)) (lf 16308953267) (lf 1008927826794610844) (lf 112159850332176)) (node (lf 95118293082253) (lf 1564851) (lf 197919140266084) (lf 112160655638556)) (node (lf 6641530511650192507012) (lf 14564335815) (lf 135256306548920) (lf 7896071253637961613364)) (node (lf 1279038238836817932) (lf 64327135158341) (lf 3162439) (lf 16509747227))) (node (node (node (lf 1543626759) (lf 135253218738246) (lf 1543626759) (lf 1543626759)) (lf 9002839869819446395028) (lf 1585320401457315920) (lf 139647641436176)) (node (lf 711647915559436422) (lf 12953559213) (lf 15906480301) (lf 100066161770526)) (node (lf 118207768879251) (lf 128656552321162) (lf 9408965512754617893054) (lf 9371864829330008408128)) (node (lf 8191210140077751713934) (lf 1761367) (lf 3359067) (lf 138004547862576))) (node (node (lf 1188959098322862084) (lf 9076653869361651925142) (lf 7852597349) (lf 7822239225953552613400)) (node (lf 79724123619464) (lf 12819292319) (lf 16577880275) (lf 98967589650476)) (node (lf 7896026205551489900690) (lf 8707854109071898083468) (lf 3211529) (lf 1130517865075179532)) (node (lf 161635054706694) (lf 9076798002144061472918) (lf 3309929) (lf 1130537660042870852)))) (node (node (node (node (lf 1138823) (lf 82472767504396) (lf 1138823) (lf 1138823)) (lf 130303739076749) (lf 1810635) (lf 7084252365015470014480)) (node (lf 24740957921293) (lf 1581241) (lf 7449927719) (lf 105563585773596)) (node (lf 117108257235091) (lf 14295867589) (lf 16577781943) (lf 139650862661696)) (node (lf 828746454143238280) (lf 14027432081) (lf 3424565) (lf 1130534358420930582))) (node (node (node (lf 11074084997) (lf 140747555733526) (lf 11074084997) (lf 11074084997)) (lf 93089501971846011145191444) (lf 8523620447) (lf 7084360451406527102992)) (node (lf 112710479093893) (lf 2056371) (lf 7449976939) (lf 94568603549726)) (node (lf 7822230220957683957892) (lf 14027366537) (lf 1040507) (lf 9371864822732938641460)) (node (lf 846763051944411276) (lf 12544308436063486623812) (lf 3375437) (lf 1130512369261789222))) (node (node (node (lf 4765048839) (lf 140751448047696) (lf 4765048839) (lf 4765048839)) (lf 65424767508519) (lf 1153045214564909264) (lf 7526983234382605828120)) (node (lf 86871016292486) (lf 12684992669) (lf 17114718443) (lf 105563719991326)) (node (lf 100615582834823) (lf 59928551661581) (lf 17249067201) (lf 9371909865326282195008)) (node (lf 12148121765) (lf 65426781003847) (lf 3318163) (lf 1130512370469748792))) (node (node (lf 9731907719) (lf 35737953558581) (lf 7315693637) (lf 105563317338136)) (node (lf 114358941221000) (lf 11806208975238779568176) (lf 16443662549) (lf 9371810775139363586092)) (node (lf 13745439023113) (lf 7449747471) (lf 3277077) (lf 1130517865209397262)) (node (lf 15503515783) (lf 53332287348761) (lf 3482023) (lf 1130533262130511942)))) (node (node (node (node (lf 872488965) (lf 9529851918) (lf 872488965) (lf 872488965)) (lf 1062952877763674252) (lf 2056415) (lf 86871082516496)) (node (lf 86321394720907) (lf 499763) (lf 16577847527) (lf 139648446742556)) (node (lf 99516339658901) (lf 1026937276964839556) (lf 140204310192311) (lf 117661971955796)) (node (lf 972878684850667656) (lf 5839167571) (lf 3350935) (lf 2056240))) (node (node (node (lf 11074183301) (lf 135251071254566) (lf 11074183301) (lf 11074183301)) (lf 134702322573461) (lf 6376054815) (lf 100065222246416)) (node (lf 7527046280383705464964) (lf 1548349) (lf 9224444023324234301610) (lf 94568603549726)) (node (lf 30238650343447) (lf 972891882010476680) (lf 115457138711704186634747998) (lf 7896071254737473241142)) (node (lf 8117414155484147122316) (lf 119311307415701) (lf 3408207) (lf 1130533259983028262))) (node (node (node (lf 13355786375) (lf 17180917864) (lf 13355786375) (lf 13355786375)) (lf 93696104730989123407855654) (lf 1594336947366314084) (lf 94568200896536)) (node (lf 26939175854089) (lf 4362592287) (lf 16040960209) (lf 9371909846634584522782)) (node (lf 118208171532435) (lf 130306155323589) (lf 3187075) (lf 139652204838996)) (node (lf 15369412773) (lf 103367511432038939215151126) (lf 3490145) (lf 1130533261190987832))) (node (node (lf 9731907717) (lf 106115288719541) (lf 16443613413) (lf 6346391615862070296604)) (node (lf 14161191059) (lf 11806492703664571351088) (lf 16443416757) (lf 139649520484396)) (node (lf 48929945346057) (lf 7449862215) (lf 3391773) (lf 1130512368053829652)) (node (lf 12416491657) (lf 14564384981) (lf 3219847) (lf 1130538760359821392)))) (node (node (node (node (lf 1409392645) (lf 129751902421006) (lf 1409392645) (lf 1409392645)) (lf 12282405043) (lf 9224371956932425629850) (lf 7527046280379342618640)) (node (lf 112710479093899) (lf 94905178124558540946620442) (lf 16577781927) (lf 100066027552796)) (node (lf 117110136316053) (lf 126458200121478) (lf 17249001657) (lf 139652339056726)) (node (lf 1286299) (lf 16309215443) (lf 3522881) (lf 16846094424))) (node (node (node (lf 1006706695) (lf 135252279214136) (lf 1006706695) (lf 1006706695)) (lf 134702322458773) (lf 14967038111) (lf 112159850332176)) (node (lf 2080514063) (lf 4094074925) (lf 15906726093) (lf 6715425577628246376478)) (node (lf 47832447049751) (lf 118761216049288) (lf 9445881521099734106334) (lf 117659958689846)) (node (lf 855771350710796430) (lf 8117540287063797563540) (lf 3359063) (lf 138001997414448))) (node (node (lf 11208417415) (lf 135801968418967) (lf 1990891) (lf 116558433779736)) (node (lf 44533509398537) (lf 8523341855) (lf 17181802704) (lf 1409068)) (node (lf 118209782210711) (lf 8707854109071898132676) (lf 3449251) (lf 16845438984)) (node (lf 125906229436549) (lf 9076798002144061571270) (lf 3195235) (lf 1130512371275055172))) (node (node (lf 1253513) (lf 12953526455) (lf 16443547813) (lf 86871887822876)) (node (lf 1220629) (lf 140750441922744) (lf 13798700558169410289718) (lf 105565330604086)) (node (lf 48932092846101) (lf 12322920488879407022094) (lf 3440927) (lf 16845553686)) (node (lf 11611234443) (lf 1777877) (lf 3441023) (lf 1130538760896692312))))) (node (node (node (node (node (lf 1106053) (lf 1130537662727225452) (lf 1106053) (lf 1106053)) (lf 26941055082509) (lf 12765696389844098957338) (lf 5829873768000938803216)) (node (lf 7453250302387237781643) (lf 12416622745) (lf 7047274567) (lf 94568469331996)) (node (lf 83418980840614172431630340) (lf 1459221260487196741) (lf 17114783959) (lf 116561118134336)) (node (lf 119307280507029) (lf 53331750395921) (lf 3162407) (lf 1130522263792844822))) (node (node (node (lf 4630814725) (lf 10066722838) (lf 4630814725) (lf 4630814725)) (lf 1089971177462849682) (lf 1826911) (lf 116557896908816)) (node (lf 112710479126669) (lf 1564843) (lf 197919140266084) (lf 116558702215196)) (node (lf 7822122132367603810436) (lf 14027382921) (lf 140753998905528) (lf 105565196386356)) (node (lf 1279055281468424212) (lf 64327403610181) (lf 3260743) (lf 16509788278))) (node (node (node (lf 2617368583) (lf 118761215164496) (lf 2617368583) (lf 2617368583)) (lf 9002857885867424645268) (lf 1585337444088922200) (lf 85772107743256)) (node (lf 79174434898054) (lf 12953559197) (lf 1067481769849749676) (lf 7527136360068471586846)) (node (lf 87421443301511) (lf 1679437) (lf 2105473) (lf 7896161332227578953792)) (node (lf 1351717) (lf 65426915254343) (lf 3391835) (lf 138005084799024))) (node (node (lf 1188963496369373188) (lf 9076626847213796245654) (lf 7047258181) (lf 7527136356769936703512)) (node (lf 936828446616682632) (lf 17114325175) (lf 16577880243) (lf 9371756731943835041836)) (node (lf 7896026202252887867526) (lf 7449747531) (lf 3293449) (lf 1130522263121756172)) (node (lf 1324114369164140550) (lf 1777753) (lf 3342697) (lf 1130538759554515012)))) (node (node (node (node (lf 1204359) (lf 135249326424076) (lf 1204359) (lf 1204359)) (lf 846771849111306380) (lf 2056413) (lf 7526974222785304559632)) (node (lf 42333143965709) (lf 12953526425) (lf 7986798663) (lf 116558702215196)) (node (lf 99516339626131) (lf 13758931077) (lf 16577650871) (lf 116561923440716)) (node (lf 972861642219094152) (lf 1843409) (lf 3359031) (lf 1130537656955863062))) (node (node (node (lf 10000375941) (lf 7674737329858134196246) (lf 10000375941) (lf 10000375941)) (lf 101716973740181) (lf 6510338079) (lf 7527082309176361648144)) (node (lf 112711552966797) (lf 1400987) (lf 16040960235) (lf 6641602572536254922782)) (node (lf 7822230220957885309060) (lf 14564237449) (lf 2089211) (lf 117659824472116)) (node (lf 990878240020267148) (lf 12544182333624451366932) (lf 3391821) (lf 1130517866820010022))) (node (node (node (lf 9597689991) (lf 135254426697816) (lf 9597689991) (lf 9597689991)) (lf 65424767508503) (lf 1153045214430691536) (lf 7822131139562495524888)) (node (lf 1187857) (lf 864795044384964764) (lf 17114718439) (lf 112160789856286)) (node (lf 118207768879239) (lf 12249124497688531386436) (lf 17249067201) (lf 139650862661696)) (node (lf 11611185285) (lf 65426780905495) (lf 3375457) (lf 1130517868027969592))) (node (node (lf 9731907719) (lf 31339772813337) (lf 7315693605) (lf 116558433779736)) (node (lf 1543675923) (lf 11806492703664705601592) (lf 16443662517) (lf 9371864818334892130348)) (node (lf 31337759301653) (lf 7449698375) (lf 3277079) (lf 1130522263255973902)) (node (lf 126456052375686) (lf 53332287332377) (lf 3211639) (lf 1130534361642156102)))) (node (node (node (node (lf 1409359877) (lf 101164599672846) (lf 1409359877) (lf 1409359877)) (lf 1062952877763625100) (lf 1728715) (lf 94567664025616)) (node (lf 95117487743115) (lf 516147) (lf 16040911047) (lf 98966515908636)) (node (lf 117108525703317) (lf 1630279) (lf 9372058511608756486326) (lf 1736788)) (node (lf 972878684850651272) (lf 14430150867) (lf 3375425) (lf 16845832248))) (node (node (node (lf 13221666949) (lf 13288128560) (lf 13221666949) (lf 13221666949)) (lf 103916265447573) (lf 778271) (lf 7527136352371890192400)) (node (lf 7527046286980976582794) (lf 4362575925) (lf 59930162339885) (lf 105563719991326)) (node (lf 47830836387863) (lf 114362498449544) (lf 115457138711704186634616894) (lf 105565330604086)) (node (lf 10551960965571011592206) (lf 134704738771093) (lf 3457359) (lf 1130537658029604902))) (node (node (node (lf 10134610055) (lf 135255768875116) (lf 10134610055) (lf 10134610055)) (lf 93696104730989123407855638) (lf 1892581) (lf 100065759117336)) (node (lf 44533509398543) (lf 8523358271) (lf 17248919761) (lf 139648580960286)) (node (lf 118209782145171) (lf 114912724033677) (lf 3260675) (lf 137998641618964)) (node (lf 15369281669) (lf 119311441649815) (lf 3514795) (lf 1130534360702631992))) (node (node (lf 10268844169) (lf 101717107974297) (lf 15906676933) (lf 6715326497336932417564)) (node (lf 12013723795) (lf 106115624304824) (lf 1103514964915290292) (lf 100067638165556)) (node (lf 48932092846103) (lf 7449665551) (lf 3440925) (lf 1130517865612050452)) (node (lf 12349391012) (lf 119311441764505) (lf 3416479) (lf 1153035862407077968)))) (node (node (node (node (lf 2483134469) (lf 135249460641806) (lf 2483134469) (lf 2483134469)) (lf 12148170899) (lf 14832804045) (lf 94567664025616)) (node (lf 86321394720901) (lf 1564861) (lf 15503777959) (lf 7896071240443822080028)) (node (lf 99516339626117) (lf 14027382981) (lf 140753999134936) (lf 1835104)) (node (lf 1302683) (lf 14430134419) (lf 3195205) (lf 2056296))) (node (node (node (lf 1543577607) (lf 114362363281476) (lf 1543577607) (lf 1543577607)) (lf 6936804533563976614036) (lf 17114587295) (lf 9371864802941729341456)) (node (lf 2080497675) (lf 4094074909) (lf 15906726061) (lf 98966650126366)) (node (lf 84023517546404981246148614) (lf 630859) (lf 9445881521099734106302) (lf 139650191573046)) (node (lf 999886538786652302) (lf 9003002018649834406036) (lf 3408215) (lf 138002668585008))) (node (node (lf 13355901063) (lf 135801968320663) (lf 133056612319460) (lf 1245208)) (node (lf 10035389090457605750796) (lf 12953575607) (lf 7986913395) (lf 139649520484396)) (node (lf 118209782145159) (lf 8117504253868195217548) (lf 3482023) (lf 1130504670935449612)) (node (lf 1026919682631049348) (lf 8191327264458147414166) (lf 3309923) (lf 1130522266879852612))) (node (node (lf 9597722763) (lf 12416639129) (lf 15369543845) (lf 9371657643955939688476)) (node (lf 29139004497941) (lf 140750441906360) (lf 17114783987) (lf 116560447045686)) (node (lf 48932092846089) (lf 1712209) (lf 3473695) (lf 1130504671606538262)) (node (lf 15772000427) (lf 14564368537) (lf 3506559) (lf 138004547862632))))) (node (node (node (node (node (lf 1138821) (lf 81372987424776) (lf 1138821) (lf 1138821)) (lf 59926672416805) (lf 1827037) (lf 6346382602065745772560)) (node (lf 1155085) (lf 1515701) (lf 7047274535) (lf 9371720694350722990108)) (node (lf 86321931657363) (lf 1459221259950268420) (lf 17114783927) (lf 117660629778496)) (node (lf 119307280507017) (lf 1712333) (lf 3309863) (lf 137998776467478))) (node (node (node (lf 9463472261) (lf 114359276273686) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 6510338135) (lf 1179664)) (node (lf 112711552868493) (lf 2056383) (lf 24160051302) (lf 117658213859356)) (node (lf 7822230220957885309074) (lf 14564253833) (lf 140753864687800) (lf 9371810779537410097204)) (node (lf 1279055281468424204) (lf 48933972254741) (lf 3293511) (lf 16846340214))) (node (node (node (lf 2617434119) (lf 13959495760) (lf 2617434119) (lf 2617434119)) (lf 1499191) (lf 1585337444088922192) (lf 86871619387416)) (node (lf 86871083442314) (lf 12685058221) (lf 1957999) (lf 7822284265248361283614)) (node (lf 100615985504407) (lf 59928820162629) (lf 70927023611969) (lf 116561118134336)) (node (lf 1315106069726666756) (lf 48934106488855) (lf 3440987) (lf 138005219033136))) (node (node (lf 1188963496839159814) (lf 9076653869361651826838) (lf 7047258149) (lf 7822284261949826400280)) (node (lf 114358941237388) (lf 17114325151) (lf 9224480056519836713138) (lf 7084369473998944649260)) (node (lf 7896026205551489900678) (lf 7449747527) (lf 3326217) (lf 1130484879860072462)) (node (lf 12282290311) (lf 53332287348821) (lf 3195245) (lf 1130522267014070342)))) (node (node (node (node (lf 1204363) (lf 140746884644876) (lf 1204363) (lf 1204363)) (lf 1062952877763674276) (lf 1827027) (lf 85771570872336)) (node (lf 42334217707533) (lf 1515673) (lf 7986798631) (lf 117658213859356)) (node (lf 117108525670547) (lf 15369674949) (lf 140204310421719) (lf 117661435084876)) (node (lf 972878684850667668) (lf 1712273) (lf 3424567) (lf 1130538756467507222))) (node (node (node (lf 11074117765) (lf 135250937036836) (lf 11074117765) (lf 11074117765)) (lf 99517816152213) (lf 778327) (lf 98965710602256)) (node (lf 6346382602072256233604) (lf 2056347) (lf 16040943819) (lf 6715389548831227346974)) (node (lf 1237015) (lf 14564335753) (lf 2056435) (lf 139650057355316)) (node (lf 990895282651873428) (lf 12544308436063486623764) (lf 3457357) (lf 1130522264866586662))) (node (node (node (lf 10134560903) (lf 140751984918616) (lf 10134560903) (lf 10134560903)) (lf 65424633159703) (lf 843877) (lf 86871619387416)) (node (lf 26939175854093) (lf 1564735) (lf 139654017663206) (lf 116558836432926)) (node (lf 118209782161559) (lf 12249124497688531386380) (lf 2105569) (lf 139651667968076)) (node (lf 15369347237) (lf 103367511432038939215151174) (lf 3408225) (lf 1130522266074546232))) (node (node (lf 84122371432581) (lf 35737953558553) (lf 7852564549) (lf 117657945423896)) (node (lf 10134659219) (lf 11806492703664705601584) (lf 16443547861) (lf 116559775957036)) (node (lf 48929945346069) (lf 5033746447) (lf 3424537) (lf 1130494775867523092)) (node (lf 12416508069) (lf 1549287205854937112) (lf 3449251) (lf 1130537660177088582)))) (node (node (node (node (lf 2483101701) (lf 114358739402766) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 2056403) (lf 6641602564839673528336)) (node (lf 112709673787531) (lf 516123) (lf 16040911015) (lf 7084369465202851627036)) (node (lf 99516071190661) (lf 1468229559387742214) (lf 17249001717) (lf 139652204838996)) (node (lf 237595) (lf 16309199059) (lf 3408193) (lf 16845930564))) (node (node (node (lf 13221798021) (lf 16509747248) (lf 13221798021) (lf 13221798021)) (lf 101716973625493) (lf 8523603999) (lf 7822284257551779889168)) (node (lf 7527046286980976582788) (lf 4362575917) (lf 1639370194860736556) (lf 117658348077086)) (node (lf 47832447000599) (lf 118760544960648) (lf 115457138711704186097745982) (lf 112162400469046)) (node (lf 10551960982613777399830) (lf 134704470204565) (lf 3391829) (lf 138001057775664))) (node (node (node (lf 11208351879) (lf 135255903092846) (lf 11208351879) (lf 11208351879)) (lf 105015777091751) (lf 1925349) (lf 105563317338136)) (node (lf 26939175837705) (lf 4228309023) (lf 15973843152) (lf 112161729380396)) (node (lf 100615985488007) (lf 130305886822541) (lf 3285391) (lf 2056219)) (node (lf 99517413499013) (lf 135804250415255) (lf 3539297) (lf 1130537659237564472))) (node (node (lf 10268844169) (lf 12416639157) (lf 15906676901) (lf 7084261378811794538524)) (node (lf 14161207443) (lf 1153027620231151800) (lf 2023543) (lf 105565196386356)) (node (lf 31337759285257) (lf 12322920488879407054918) (lf 3359007) (lf 1130522263658627092)) (node (lf 12349390984) (lf 1777879) (lf 3359103) (lf 138003205652568)))) (node (node (node (node (lf 4630618117) (lf 140747018862606) (lf 4630618117) (lf 4630618117)) (lf 16308936883) (lf 14832803997) (lf 9371720687753653223440)) (node (lf 95117487743109) (lf 1548467) (lf 197919140266084) (lf 105563585773596)) (node (lf 117108525670533) (lf 14564253893) (lf 140753999134904) (lf 2080894)) (node (lf 1269907) (lf 1089988771796639890) (lf 3293509) (lf 16846274670))) (node (node (node (lf 2617319431) (lf 135253084520516) (lf 2617319431) (lf 2617319431)) (lf 9002857885867424759972) (lf 1843297) (lf 116557896908816)) (node (lf 87420906365067) (lf 4094009373) (lf 15906676941) (lf 7527091324072197799966)) (node (lf 87421443301523) (lf 15772262603) (lf 9445881521099733975230) (lf 7896125303430559924288)) (node (lf 999903581552459926) (lf 9002984002601856041108) (lf 3424599) (lf 138003205521456))) (node (node (lf 13356032135) (lf 7010591510958326464662) (lf 1876069) (lf 139648178307096)) (node (lf 79724190736521) (lf 12953575583) (lf 7986896979) (lf 6715425585324827770924)) (node (lf 6715326495144419672198) (lf 8707800064226900869260) (lf 3547567) (lf 1130511268005314572)) (node (lf 1368103) (lf 9076798002144061571222) (lf 3178857) (lf 138001863475268))) (node (node (lf 13624254603) (lf 1515703) (lf 1892455) (lf 94568469331996)) (node (lf 46731190542357) (lf 1613893) (lf 16577880279) (lf 117659958689846)) (node (lf 10330573028832560988180) (lf 6510223437) (lf 3490079) (lf 1130511268676403222)) (node (lf 128654404575370) (lf 14564368537) (lf 3539327) (lf 138004682096744))))))
set_option maxRecDepth 524288 in
private def p15493 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x125418d429b853608a2485c87b0bc2129a45cc2e7116f10f40e048718bbe236a435c5e3094d17e643d85e1116117d612381648bd7007c2f5446f88de0c22207c40f094d12a610e80f8877710741dd841506b9129e254844f094d070e21e81c28bdf0d04042429b916e22c2114c04511fd080e1018229053517ae1a488b28bbb024c00845d588ca236a2e9c19b10d5037615f80dc8b97121c45c45c9890e129a1e0c04b07810ab629882ac8b8f00fc0f141a5832e06920dcc199037117162108870834f065c0d341a3832e068a0dbc199036d06d60cc81b48a6b14ac29a45338a5614ca29bc52b0a6d164e2ea85d28acf164c2b345598b9615622d3c5cb0b4d16be2f585ae8b1717bc2c545558bea155214dc5f5053516b62fa85ac8b2317e42c8458d8bf21632229c5dd08a510162e384048b87172420245918b8610122aac5c508090a6e2c8829a8007155400145598ab2000a11ac19b046923d602588f4872f14bc1cb420988da0822096c52d025903e60cf80f889cf14bc273453b8a5a14ea29fc52d0a7d06ae0cd81aa835b066c0d641b3833606ca0dec19d0379070e0ce81c2837706740dd48ad85ca22b205bc52d016d220602f88808b0b04fc0084215817e0042108c211054208522abc4850b0a155c46d45a3844e04a22c2c5850b46079418b824707860592484c165120f003c062449f88c6127a482c023116221cc4824835885620d22dfc4050b7e0f4a46ec42111b916de2fa85b6920b11941d3488380ba220a481c01502f20192480c3c7062d16fe2df85ef0b8d23fe24381e280ff01fc20d48fd80b20c6a479c481094523ae06b806291ab118c46d48c390e6236a250c4a10acd17ce46a85668bcf17cc2f345db85c2153417c43c1878e12442ed824911e90efe1df84090781176e2ed8316846b107c0d6422d846a08b415845db91d6169a2cec5f30b3a0f8a27ec4fd08b9123e02088f280d317cc2ed845280cf123c461400180ce000403448fb80320c2244bc183112d23e62b98578917722ec2ce48f780320f8a47ac49103c923ce24683c5062d23c62ef84a291df0b9c476c43d037d23ae2e5858691d31184252445b8926145422d84ce881f17c42ef43e388de0e9418443e187c2103c1f148e7806a062a2f2c3f50adb0e541ef43a7874e0c22127c24f0ad912862c985e509410f3624683cd062d159646d80410bc60194133c5cb0ac9099613282a304cd239601380df1199238e004800502bd17a600281608adb121c02381e4848b17a42b64243848a0a7c12148e1829210ec1ef48df8e4a227e15a82b70dc5059e206840705ca14fa0b1c167001a058a225c507113d1006169842d11490e361c6840108952376007809b10d5236e24284a491b311f40ee48d780fa02ba2a7c2e303d9112e2a7844a91ab164c2f24209803a08240e348d381de04a2468c28b119f154417d445788aa115c26784d6919b01f405948cb85621396272822481ef067407b841a9193126c0f6444d85160bea225c44d080e112a2c7c5ef0b1d231e23c8313083e0edc17841b1833606c2058c07d01610e5e1cb84e6818701f406148c583f60042461c24b03c923060258316917f125c22e48bd8b3615822c0c0630b0222ee2f985629173128c0f188b78b36177a2dcc5ef0b71138e22e852f09c6106a45ac2b905d917c62f885a29167119418348b188ca12922a0c0ef024902de21e82e70a8102d605a8007016d176617185d8914b229422248af883a0c2c1ae48ad8a5a10e4289853e9157066416b8133036d22a6170852d09fa152c29f48a7888e229617782fd8ba617542cc41bf833a06fa096c2e10a81049e093800902590bee17e829d05f5209602e8824914714b427e853f081e139a41ac4470a6e20c62fb85cc8adf17bc2b7482587b2126418d40398082035c01c88348193119c0e3403981ae00f441280d7019a00fc01d8039102620c4440849d0192056c18d48a18502149244fc2e50a79227611182b0913713cc2914899843609822e0c0350251155e2f885de87df155c2e083ee912f03bc0b245438a5a150a44ac3950835224e25285e1111317cc2c044e181de0686019823b025102160d08084846308c423d84e109e915de4448576912315742be488f8a5a07b424b849b0a852236077815e91170b2c0d748898bf21732443c11f021e004208cc10b023200420d7c41f035d221620e83ba9107127418d4879833621e2440c49d03d921fe16282f890fb100c2594877833621da2d8c5f90b6115ae2f4856a90f717cc2ce45bb8bf216ea2dac5730b9d15762ae85b48ab7156c2df4879884221de16281b08b3f167c2e585828ad310842b4453d8a5a14f243ac4a510e716742f985e085270a4c12a4871815606c2437c5970ae717d42b9420d83960b1c10640f781ee06fa2c4c5f50b1121b61c983d290d706c40d682c9025121a608d81948bb306740a381be8b3717c42c240c7818e002c064455f8abe166a2a9c5530bb2114a433c0ef002107060ce81c0877b0e541de48658b2a218e2fc85768aff17f42ea857e8bef17e42fb4861858e083a42fc5f70bf216522b4c19b015a0b2c0d840dd832e022c0d380dd0ae617d42b442f38852111a0d7c19b022a06ba178c19b035d0a46179829105e121760cb82b90349216e0cc842d05a606da259c07b03290ab625982ad0835) (q (ReplayFast.packedGroup 6 0xae44f64a45898e13dc5084a43809a01540c64a41829a0c641f04a3f842e0bbc51ec59510c610d251dc2d3086915fe2bf81b692a7257c4a981b6947315cc10b8a378b2e0bba1b0c40706c107f629881fd0561076616381d909e208fa2c2c1450b09288e0568a22946b152440f48b785ce02e445b4a3389e2090a518c549089528be09f896c934b04744d24a2d83ea01440fc4921870e2482515c1c100fa24ca514c43d0bb12896086811d0021228e172821b0a92228c2258507144a132c45f826086bf0c2c1af490990ca06e2447c88f00ae22da273c9f30a0e242207bc1bf01ee059210fc21f09cd228e10f84ed1145289e10e8010944b13c428f4a23884206ca510c1b105e200b44664a1f93a222aa50ec1fb126706fc49981c0943700c41894909887a0b9c4f981bf0382141402a89089433003c0b24a1786160d6a21ac0bb086a06e2508c43d05ce150a506c4f3077d27d620f8a10877f0fec1df43cd85920f324f5c13b086606da1dfc30b077d142e280850b08b9247e10d891e93d301ec4f54951805a254241ac52b1069270e24388e8803b00744e148dd800e23724b5c42713e9153e02f854e836b10cc0da4961857a258201cc01300710e9e163896a8047008c1d349bf857e26fa4afc4371419256e16c895a926f009449b43a980460ea24abc2cb12ad0f3620f895e809301241e645c58336171248cc47713d111e623c891891b300dc46c4a1585be26ba509c2ed10de26fa508c2f1036201f44434a0f823e06ca506c2db0a69256e218895a9417140428589bc85d70adc10b82ea9413151c2158444940f15340964a058266216a501c50704c52806213844493ff152405b49fd859206ba4fdc433026a06da4fcc3eb089127de2228831906214d24fac3e710d927ce21e82e70a7d27c6282852093df10840d849ed811a069a448c4350a7e14ec16784c7112206e227ec50309f901c6173843d016e14fc26684fc80d7028c16581cb050e08340fc82a900d601c411e810d118927ae0e581f883870b9c0e149e9805e082c0ee49c588e627124f3c01908ca1594242846511b600642f085df10f617c418483e9138d153e24e831b0876153c0df49e5802e119c2b248ff807e23fa4f1c87b1112072248cc0351231278602780ef030205922cfc471004a167a4efc02508e2071a4eec5a10ace00024edc0d300c5276601f85ca927b036c49e45c78922171a4ebc14f031d27560b8800093a710dc0dc49d190ca0bb24e7c38f018d27362f988e8840b0d2400f820508e2167e0e3859f060d224e4498944936f00cc4db49cb8786271a30ac0910c29272612c81f8927b010449e49c780820c5a4e2c4ad117d270e4e1820888df0104230846e86970d2c18349c38b06099c01c48bb860e22ec03149c185a60bb20dac135036926fe04881a6850b046c1428190937b12ec25f845c937710ec286815b07bd26e629884af08350c361c3830d067505660a98159002126de11d8996936b0b8c21d815b037d1d2e213842b0e9526ce1718147037526c621d8149037926be21d8149037d26b61718157037526ae1c184291353267c4d3c5b5088d269605581b2934706e44d0c5770889267e15f808b034d26760f3826493370e4c1f483ae933301d4075499788f607724cac5050a49264e28284390a7d264608a823482270b24089498f814a06b24c6c39d01f1262e16d84370a6d044e08981aa93130a0c17b49878a0e14fa43cc0a510f1261616c8534930711ec291498180ea0a3c0fc497f898212f422e497d85aa14d24aec55112b925ee04f8095002125e610d824086c310441b0497789ee04bc132497583ce097a4b9c0a701d50d3619e834c92e3163c2bd496f8bee14da4b6c39901f125ae0e5823e92d30e541ee49658aa225924b3c33d06f1259614682fa912322441bc42dd85ba09ec17a496385ba09ec17b496181fa06924afc12105e1257614182fa92b713e429a49598686106a4abc0a30361255613d82fa92a704bc27b8262925b11c4496492581de0614016892490cf0154433422581b60002078c0f1044925460ee80ad024d253e25882b0892f015c24b4581802e035c2c089448073019401c8000929b121c1b1446f80c6099c2f188da87530ea4237494b80321592252c487094922c624388b0929300b42ee812a928f0f5418d41c988e207224a2c4671259250e23e8037062525064358000927f21ac031493d890a005c23384a0896312c40ff493b80320192435c26710d523ce23388f2927303bc11b81288943128403145c382fa00022d7c34f0b5e170a0f1c48b03c524de2388306926b086c131493380aa031245ec063117a078a43ac875060d24c6026892f81be01f4062492d803a08140e34249808e09240f2492b8b721012494c40707bd249e0a180f88b4b121c2d143ef92020f1c1f785a49127119c4494925876a04a2491c1130592108417845a3804a119c25185e110f6222418381c7068a0804472436388ce12920e4c025061207241d085a28537121c14d435f86be102c1b145f58b36031447a800f0be9248626184d6892f125c0f6491f85c6098a48ec5e110f60e0445945eb88ca17aa480c0491201246e22285550b9d0e5e111839692330edc189491785be0be248ac3b90251244e1a388b292230b94158490f8ae62172150c2a1036117ae43a85ea921b) (ReplayFast.packedGroup 6 0x1e72123c4a30be62b2a0f2c16911a5078e0be81770eed0786243803f0bbe178c2cd85f104ce23d418b81371275019e243849e809711944a5404783ca012c02387e88097079456b859b03e21ec42f8852d009623d446081e3048e019c1e1845b0ffd011e0f881f303ca2b5c2cd87d10f62011c3c3853108320abc209840d04921ffc192848b03c2093c12584e31005093e23b84d6849320944c140478a6214b4023824903c611fc26787fe83cb2b5c2f8859b03e607c429882a70a5a0aac25385e110f6079412f876f090e0984127852f082614b420b877d0f0a11a43c783050f020f74025851503c6124c3c543058a6210641578413081a126427183a508ee11ec3bf87890f1a0c14192878288d3092c0f0426184c21df4234878f049623d4193878088d314b41938781009623040f183c308b61e2a130c4870a6214b4127c0470492093c0f187d508d21f620f2c1f1094e178443d81e508fe121c13087aa83cb2b5c2cd852f0a5a2b643b781e5048e019c3d4849907b214523d4c5f10b36078c0f282470a5e14b43d4851509261e7a3d4c5310a5a0f0c18b87ec80cf07cc3ca8ad70b36019c3d3476f83e21e42130c2ab054e07c40f987ad04c200ac298852f081a105c1d2845d0f5211ec0e987b507521dbc4f0818101de0f5448a47ad8a6210641578413081a126419384e3074a1ebc192847708f61ea43d687b3060a1ed256ccad9104a2b6a3f6c4690fd92b6e0f8879900961e4256cc1f103e62b6456d8790930707cc19385310a5e12544c1845c95b71e5412587a695b307c456b859b03c21e4256bc5df094e1e72234c493099d0e96298852f08fa1172182c469074a0d1c1824ad591d2127c40247ab890a121c3d541c7840e071a022c0450b952b4e2a3897c95a30b4c21688a6959f02ec1c18aa0959b04cc455826d14c923ae00988ea959700fc03148c189222302551caa312f92ac62158ab0959310741dc4ac78b6a110a562c13305ae268247cc96111f227ea561c3fb0661294e15e81a4945f09dc52948a384ee228a46ec19b11b90bde16282f68beb042c51745578096155a02ac0550be92b0616c86fa92df10ac4b78444957f0b541688702857f0afc0d3421d82120872369c42b085a109c3694abd85a627ea45ac2d3116902be2e784468017002c00280ae95772a942234ab9893a117255bc71507ce1c6206ac42d0ae215cc43185cf037203542234a1b86ae286a55ac42b114d2ace15f81a495472a8c2fe4ab19062111a4b7c96f0b991b7610b86dc8167003c00480b2955f0b5441a4a13857e284a556ca2505e12aae15c81a6805f00bc466421d873a0872554c67f042e1a2a3a2c49d137919a61f687168ccf19a433383eb0e8919a61f683e70cd119b6554866d07d61d42554c3ed07ce19ba4fbc42b13ed2a9e09789a0924f023433940a18142004210ec21d124d16de2db83aa8a870a742a14a1b88ea286a342c2b9056e1a12552c577036d268621689a1036d2446296821b12212a8e2c9844693df02944f74aa1885a0b4c223857703712a7e168825281f3102407c49a3885a0b4c4d14a9d884e0f3a50cc00b14312a6e20f895694f30034002812a89d713ac53c4a9980ea03a24a7c3ff023206522c5c1030b1629ea465c41f0361077646c81dd08ee0d6a272c0f5056112c604088ca8443003c110894e84b702a408881aa81eb096c07a4007800e12c207ac0f509c9095610c82d704a92a5e14781929373108408889b8952b0534026819294470b2c5114a0f883e0b2c0548a0e952710ec2b6422b81f6071411549b9815606b2156c9b905592a4627f850912fd138e24c84e2922f0b1448b41f5839e07d2547c28f03ed2a36007800d01890be628282f89517152c4b14a898a261792530c27114c225821c0c33d07020de2543c22104c50be61f9856c85bf0b7c16182f8950307d454081f6836b02ec0da4a85853e098a467c545089909e613c88ce94c7298c2ba4a838a9221b2540c02b132d29fe16d843486bf0e1c1af4a7d910a105445744ef89de149a53dc2bd020606924f5c2d105d925c616b89ea8b1715d42c5822a84ab04ec219825512e206da53cc4ef08b929de1208033047d274e16d89d294eb100c19d4a7387e20e54442c30b110929c6201833894df0e541f8841d06160ee2536c15702a20042535c2d70869090e20e83bc805f00b40178242912b107444a4a6985ce28aa258c0050189020604084b0934b108416489a494930b2408e8a4894cf0adc1774a658af6298e2b7817e911f0b8c447412189e6107c0904953886e0b6c43185f712a5261e172898692eb0b8c4ba412182420ef61f983bc80e315240384a5585c2295229ec4cd0a7928b604c8a2d0021298643782ec94bf0ae44cdc0ff03490e6e07f899a85ef0b7c17b41a3811a068a10fc39b09fe13b410f4a5d87f20f8252dc1910476148a52cc1bf00aa070252bc2c7023a02a40d54a558a960bda2bfc39f083508f621982db12b604ec2bf422f845e0ac20ebc2c703ae047411e4a538436141c13048c9809e059217ac2df05e901460fc81f500a223224bac15712e921b628389f287d30fa4436488f8a1a056c13144b985a209bc17644b7887a0b9c44744518972114425b4a5183960842527c4030a4d27a614489e8949b072c525c4c3042101c605b84cb00e129260e8823c948f))) (q (ReplayFast.packedGroup 6 0x110a241c0e1119911fe21c85050a7511ee06d894080cb005c01e806488ef03bc0c0802913c511b613589ea881b12141b142f387060bca06ac2d30572069c2b980d5146d0286138840c812f025c050446b813a1772218c0090bd10dc61b8891a852f085c5334047886214ac1c984410b9a17dc2dd85350a660f3c14b804688d3243c2e7445f856a09c417642498572092222dc38f09b10976099825c869710ac1a5444f85b627ea217c28b03f10bde2a882f68833154448b441780ea2a3a209c547155d081e103859e834703fc0d1440d957a21944e0440585722b421dac0bb05a60ed40dc43ef87d60ed455e42fd85fa0bb21eec37f088d0f661c78a9887af0b9c4c943c782022b321dcc4430b6a25821dac57708850b1616285da87630b9413d8507150a258a160c2c10a9a0b844c4438189ee0b8c0a3893485eb10f41c0428385820a0c17a43af884202940d943a985ce26ba1d2c421131d0e8e10d82e514050e06173893286b721bc0d2434f85ca28ba1a5c385088d0c5e097885a860b13dc16bc42b15a50abe20382f084c30b0c2ed425f87f2238212ec42d05ae2aea125c4290889092616a82ec809311940244247890624120e7c46b039d07ae1b4881c838f11b40e341e58786033402a41e3890e036c12341d58bc223a20e9c0d7007e22f20e8c5f907c5073e00f834a809705d41f740498bc2177c2f1887b0be2099c242801911f6074c4e38307072610bc19e85be808f0db42c8403984be079401c804903a2092412e847708f6073c0ea804b008d074e01e81711275012e3ce80cd00321064206804b01ae034c0e9835b0ec623343b541d386461e8400c84a70bc221ec45988f7068a1d94466876c80971f143de8323094e1efc2ce85e0808f092412e81d303aa11ec0f28039009207440f7840d082e011c3e087b70f7a092c19183b903d5011e124825d03a607540e7847b00be12740f2803903a207bc02381e30f3a092c3be803d0096129a125c4a70bc6099c4ea877a83c70984206841706460ee40f580190fa220043fb81e313ba0f8a0f5c01903d61f5c3e7890b07c507ae4a081e382d2234c0f141e58f2e00e601c81eb049101260e88039049207bc024847b04ba1f2c3f487bb01b6092c3ed81e5094d092e124804908f6097401c824b0fd61fa40e88531055e0d141a484c504161d82157c4650032242c183424b8492012423d825d06fa011c19a81d1049200e4024847b04ba1eec06d87e903de1f2c1d2847f11d207962f1826713aa00043c0816902fa05dc3f3877307621382024c1d1049207bc023804903ca097c24e825d074a117c1578305094617842f1887b04ce092c3e487b90efe036c4ea43058f821f7c3c380db00320d1c01e88ba855f017c24e894706fa0cea130c9470675097e01c87988497006448941e5807209240f281eb88fa09743cc41e583d601240e8824903de092c23b81d503a61f4c3f087c3100a2b5406d85e10bc621ec133824f0752275400083a10ef207943c4424b83d601240e88039049214c412e87ef0fb6127c00c85eb0bc21d8443d88b3068a092c3f5425d8a6214bc55c41eb80720924298852f0fd21ff424e82608093074401c824903de14c4297847f074a07ac02482610ff9012612481ef0072074423f83a503d60974298852f0906097c06d804904c311dc22e40498fa6215440284a70bc2178c43d826711ee27543fc80490f11097e01c853108320abc209840d0f761f1c3e1847709c507ae0f5825d8f921f7c3dc87db0906036c3f284a70bc6099c4ea877f07b209720f5c47f089e00641a383070b4221ec2b385e1094e1f443e087e901b6017c000817d02e21fdc4a3878683a3011c3ad4039808e00e43ad404987ae097201cc79d094e07441248039074a126c0f581e90a6214bc23e88bf0f2612142ef85f1138e0f0c2f1826704be012424787a684bf0d9c3cf404980820c1400a804904be00040b4816501de078c194877484bf0334069825f0f360ca40c287748093098402487fb06521fca182c06500c605a40bb8171019a034c12f82618f0a0ca43c1425f9432059406280ef0ecd07461248039074a126c298852f08fa22fc0f787d50fb2129c2ef85f1091e0d9c3e783290f9900e6020824903de097c01c87b70f921f5c13081d103961754025c0190bc2178c43d82671166018c1a280cd01ae034c3ae88cd0ed100e612f84850a5200e400c89e7062e1d64025817706090c5e232801904c208ec2b289e70032121429481770eaa0c162ea85e10bbe21ec2f8824f1166271c1c983af067a10bc495426188f614bc27a83a10baa21cc127403984be1f8c01c816902fa05dc0b887dd0ee21dfc1da84e08073097c3f18485008200e413089c6807316a42d385670bc6019401c88e9002a1d7c3f08771055708ec48c42618786097c3f18249008209843bf825d0fca123c3ee82ab0ebe129c2f1826700ca00543b8823b12490aae435803884bb14bc296849b04ba1452130c3c700921f7428c87e484bf1e5c12481ef04be12140208019049e22cc1d188d50bbe178c2f88267138e24ec031891d0f2a1e4c0b880d701a61d5c19e842f08c614a420285910aaa156c2d585b307d20d3c1c084dd0956154a12fc463118500ce019893884931e44023875b0492166c2ef85c90f39093e23288fa8497082c262424991fe) (q (ReplayFast.packedGroup 6 0x20a440e802d106e224c4064021803a20bc233801311b6210a00ec00d1012005400e8859076e11e44db823b0ad201ec093401d8026210c242800d10120cb4426801d105224042d385e3093d00760068809003a07c4419401d801a202400a80ef0302007442c8463009e004c2ab8842803b0edc0d04013801a0c84404400d90a2005400988330076210c242800d08f2216400e8329109a008441789e511aa05f40b985df107620a42f8805b04b2272c44b4021801a0074194884d002620cc01d8843090a00840f7894300b620ec1d0804b105100760068013106600ec030801510920ce400e83b3128620ba006c013106600ec421800d10920074417802100ae07aa00ec013106600ec421893d106d003600a832906aa0d4c426880d10aa0034417801d02d205cc02f8828801b0d441aa83290616004c4198061002a00d401081ef001a016c0c985d30249004e00a8487002600dc2b18561111217c402a830b00ca0ca418e835506a62134421880d10aa24041048829006620ba032c055061600dc2b0859b0026018400a803500ca20bc11b88d90ad225cc114812b14f2241c40e4065806e099c2f1894c80ab00dc13385e3002a11e40338858806f015401b405f81de00d4185835506a2174c2a040558026005423e8237106e17a4406805506160d544a8884902d2089202ac015002608dc48c885508c220dc022881d005a20a44e185df0be2121c4a183b3109a126c4808490802720dc41d806100aa20340fb80130076210c0208581105e008402b805b103a20a40b8847080ab019402a803b80be00ea032c06103ed0156421883b0192008402b805b103a20a4069817100aa019442640c980c207e2010c8370076210c0208485002a07bc41d8021101a004c06b846f00c6215413385e3093e216423c84c3136d0086421848500c20084414817100ca213419c835500960e844a14065890a00541948165109221544e682248043005401a80ef005a004440e80d300aa21341d981850042250a02ac843090a018400a83e502fa0ce4000835504ce11e42f1849f10b100ee41b831d10920c7c426849d08f605f40b9883b105209640f64037840a20ba010c8dd0a81005641b8851004220bc00a8037108600ec1e181f11066103c460403b802a0cb401b8843002a0084417803b103a214442681f303e220ec41983c1094e20a42ef807903e201ec02a8832806f0c8400ac80900ca20cc01f88511046005401b884901b624fa01bc85100762074010882f104600540328833090e00fc01b85cb03a61184406885506ae082c241406590a221ac010882f10460194424831d0652210c42680411205019606d800102ee07bc41d40218076207442888230042005c233883309422024032885508ea071c2f08889128a0324406820100620d5c2418493109205e442b41c790a2103400b883310a207142e3849d00ae125c25681f904ae0c6c26784d10b91019640480171066214401081c5038e160c44482670bc20d8c03284811052215c4e484968943214425088890bc20c84206c40d108512864a280c9038e2034100885506ae239201dc587094220bc4288823004200ec0b585810b4a158c133880d10aa22242f1847506ae032410084930b8f23cc42b45a5894220bc4118021038e160c133816a8943208c25080150b0d1286250858790120c84421836906562122250c8511046034c2388177107607bc41982290b0e099c565447188e21246421831d08f62122238c0d308de0dd41b484a0840b20dc00bc017101212444218205064220fa102c20508e22122102c5c7103a005c404820510a2169440645c785362142238c017101212441928842802f214400b883f08e22762250c85510ae134c4244017802e1244421885108ce0c740f1884889232144248889310a2203424884a110121d5c2cd85c68eaf119c47844a188ce21c41b3c59b126208a440e41798902036c1b384a10946210c01e85e31052099c0168001104605e444183d51099126e0bc8173104600b441442238a02088c131424d837a06ec203849a82cb0ecc50d4005801200140b2413d81da09340b6813c8eab151c33545a98b522582225c4cd0895177621c85dc8bf313cc52745218a920ffc51882810a0e132c26684eb0a4105be15c85950b2e218c2b9885b02de06922bbc41d0aed0f461f383d081430ad405045f38a960ec22f4c03f11d517760a78a888a2310ec28843a384ee0e8a019c1830065176e0548a2c81ef296407b4221833e08822eac2c91559172621c850f0a7d16fe15b8a3e8a530e2c457440591da14a445c42fd94562642177c2fd0889034615c82d3085a101417780d1121116ae16a85aa8b670af44f645ab8a8e2ad22d4c5730b9e14522d0c54913e5167e21688aa8a6f10ac29b459d87da11122bbc387142d159e1c580ea8acb0af453042f988720be212ac26b04a9154e4e881b68a770e145684533826a0fac4d0453194fe15dc1794529817e219a28cc1c114b227d2288c39d02a60f7a287c5110a1e117228ac3eb1401022e15c808b14720afa27ac54708bd135e2a384d686b70ae41ad824889c7218c42d44e1887214ea26ec2d314ca06da26bc2d513ed00b603e802d10cd12ae0e0849b853a06c2249c4ad098905ae01d89da80cb05ac032448f8a0e22821e8c393084e0f42245c42d154a) (ReplayFast.packedGroup 6 0x57625780830685055617285130596066c52b8911126a07ec0ae8155002108de17384bd0982143c2e484d1142108d64628212809709dc025401d803a189a0f0c3ed0c7d00861f0822906320784010422f81520082114c4091251089616a84f4842b0d04443420d8a2e146c1204039807208ba105c2d5158101061ca84eb00820c44564420787ca2a4a042c40b0109003e007839d12b107b615a846c83b705340f640a98132076a016c2cb08120e7401082f1015204a200ec01d159e1d3400e8acf003a0b6c2b4843510c617341a58740803b007401686b8808b0fb4427402d8e3e1c24016804514ae081c37c40458e12082c21d86f9024608140e582870089082e01682078ad2081c38682d50696175c2af845f0cb5081e15a82d50856081c32c820984e20fb4177420785aa0d2c2eb855f08be19720f8c3f703e2213a102c2a514b223120f8c3f7108a13540f7c1cb10c1007600e86b883db050c00841eb86320cca0f2c37f0c7900b6165841f07e6008401682f083c70264042840b0041078604c85d4808b176c106401d87f20524147807b0325002e1af8577003a002c02241db815200420bfc245000505de1cc8176820304040bf401f827e041c00f41d39502149a0e8c2d1114d073e15e81a683930b5438d41c78596096a0e1c28d05ed06be2ac8452835314bc44e41a183f629b20c4c2d30d6d061616182dc8303130c26d417d85fe0eaa01bc30b07f600da056c0ad1495036610b802481ab09bc50f40d1842e0e0c01240cf81aa034406780d9154100ee01d852482f3153448b4177821e22120b9c2a512a502ae24c80aa82e3076c519416b839626020b2c12f05f1047e2798a6e81570c6c41280590385010628484ff08b900b60d4811f00fe00b44fa80590081026e04d80ab0021054e0d7829d135d05161738404806300c4463412b8a92147207cc38f01d5035e0d78991053e0a7404e809301ad017e1d280a5084226e4083805e803300644d88111020e030a03fc43b072a107c0cd81bd038212ac0ac82a700fd00660a489af13620064151829d01820bc407c846a824f154443f41258a0a1682091c39d02a6043425440e181f60eba06fc4cd08fd036e0a0814b08d5035e2fa80c30b0a06ea064c0c3049903161bf844280bf06c414e80c3037612ac0a2805f0b09030e0608214816726cc032821480cf04540d789b900cd01f610b82d3147a299a033c991053e026c2fa858500220a741ff8a43037500d603282e3083e06ec0e08151082211ac01a806080cb03044d640638a8a245a030c8870469017e208803480a3030402840578a8e0bb202ac98b06d6274a028c0bf110e0e92025c21b111d012603b818c808b0d0408c4041887625a201fc34b007b16d42d9403b8396014201bc387067500d623582a1010900ae276845c804f051c4d9818b017e030408c4025856e16aa011c011024604a404c88ca80430b2c0d8401d8aee10544424019835606b414e8407037d005e16489ee802b17dc4318437036e25dc4af401389d6107c44383bc801b136425684da800320dc00a883300262024006883f0032005c2f1826702d6207402b800110920cd419d80db093a0072000c0151066004c404800d107e006400b85e304ce05ac40e80570bc221ec00081cf101a01f407080c4803f0abc0df400186fa005441980131012003441f8019002e178c133816b103a015c42885e110f622cc12785df0be211943d187a510aa0e3c26988570902007c4218323109a008c411800101ae2034061802d0a9d000600b85e1001a20fc00988090032178c133816b103a222400a88330002170c24d883b101a07bc496882e803f006402089c700c60dcc1b6839301ae16ba00ec063007a0c6c1ea8828802f129c4284015801a20fc4288465094a004c404800d107e0064428846503c6212400a88430646213401f85df0bc6166c1338229127617a440e849b101900560098809007e2144243800d107e00643d187a5062a279c19b80150bbe178c0f080490b3617c41338829107608a44e380630312079440e4015802a2142009c851001a20fc00988331162005c4248851002620cc243800d107e177c01b8367003e203200bc02110aa20dc0098833002e20bc0158851090e003441f85eb003a0a6c4068843103a037c03e89190416014c47288d706b21752010c851002620cc243800d107e119425180450bc2207443d804d039e24bc4064013906e2144006883f0026121442183251092009442a8347040e0082012c851002612144218327109a120442b800d107e12b425385e110f622240f8882f004a24dc4ef83e3068a080442c84730989004e01a800d107e214423284a310ea0d1401b8849068e17ac42a880d00260c9c4218369103a168c472820b105d004e006883f10a200d423284a3006e21242f5880d10ea178443d8889068a21340e8802310b2208c009882f00f6277c1008027039201e40594037801a20fc42884650bc221ec18483a10bbe17c41978325109a210c0e88023120221644118829030211dc07781a1105d00d6006883f004a00860f8882e803b2144243800d107e119446d85df0bd60d9c4064015801a22c441f4013801a20fc1838023068e0d24411885505562032006c851003a20bc006880906562124196884d0026210c24280150042177c2f8890106d2)))) (q (q (ReplayFast.packedGroup 6 0x6ce21483dc835f22dc04c416d82da11a2016c5470059015e16a805681330dfc04c403b81be00ea01cc239007105fe147887c827b0f9c5004023856a008a098c0450e31037e2a480de82430b4c2a9404787ce011a077c43307dd0006000871081db0e0c0f2408985720bba042c26f01dd01ae3658ac50e6901a62a4806b08fd00061bf80850002151438485470cba1ae438f82d308fe22b406f84cb0e0200ec09980690e2901ae06f84cb007501a61f6848a800302141e181b30e1201ac32e86b9085a0b4c22385d70abe117c38f86f90e220484016841305a610b422385cd10c606dc0988aa1008622ac2e783c30e2a000436d84890a5616b40cc833d017a13242aa84df09f606bc2f6834d096a01a2035c06b0d7210b416984470b9a173c2eb88630ae6157c0db81bd0d2101ae32f864705a610b432c8645005a111c55085cd0b9e175c43185730abe06dc42e8aab049203b4021813d003602240bf400180d600020dec2b910ba05b44e041af86060c040d741b3836606f421682d3088e17342eb88630abe06dc097865d140a117c38083a30df106f604286b88367021432b86b5085a111c2e688631156068c37d40038ad6000a0d1c5491159056645586ca825726fc4b086e0810b1c2404285450a8e0f5c38f40858e221c2404281250cba10a41ee85d70abe1c7c08e82d509ea012c37c411d8db61c0415b84b8810b1c2408e8001153602144da8125157e197409585990b26111c224842b0cd104ae22f86f8824726fc36d411d824a1974348842907ba175c2af85cf0ae6258438f86f9049209bc025870081df0ae44f540c9871e136a049c159037d01fe20f843b00fe027425540858876048c042809d0126030c0ac81bc810b10ec09180ef01920564061808481df0b2408e81aa810b070415280850955034e10b86da819f087c278845c81631a1401188de813310a44b340458002011417d828b000101162a880018002189a011c2bd0d3d008614781f480030004384401d8a8e1c7a000c01d0a8e1c7c00e854504020f5c282847f018e00841a284c30046000201dc4eb01a5008e26386b9085a0e0c51d80bb0afa206c2ae845106f620642f3848d03a9008628283d708721c4435c8385067a02ec448401d819e18e400e803b023e008a00ec099019e03bc00e8099004600ec06784f307e6012c28e84f707060084385401d80460074058403b819e18e404c80cf01de0fdc0118099019e1c140228289009600ea022c0450cad03be0638155103d026601189e90132033c3104099819e008c095854907061c2c21584470b9a17dc04c83f3136a2b0429a84f701dd04ae0678639019e008c0d184c3070e0e0c0af843b0255068e1c1801d0a92033c0d984490b9a173c431857303b6068c385815513a5076e011843b03e20a9450e41b38e8e0fb432b415f818e057a0d1c6c70cee19240d186c482bf205c0aac0bb0d6904ae52881ef054a28aa067c0cf0c4d03be143889a80bb0e541ed805d0ad902c621d82c711720b9c11b8a8d000e02c452c823481a70fcc282812a819f057c17985cf0ae62aac0438a470046293438840238c4e007406780d30366008c34f82f30b9a173c43185730b66294c4b080fb14e61b14332853114d61d0c2ee8730804706cc1f8839501a6033c00e83830852055417985cd0b9e17dc2d885730b66294c4b080fb14e6199447084f7137603bc3988985004506ce06780d302aa0bcc2e7857314f61d1a0aac01d019e1a7a069c725019f0e0c1fb801d02aa06cc0ed80cf05e6173c2eb85730abe291c42e8a7b12c207b407d81e114e6192c06986be83c3193406986c083b72b3c33d41b382aa057c1fb82f30b9e175c2b9855f148e21740f680fb03660e5453989bb0e6d06ce17985cf0ae6217407d85d70abe07b44b08a7b07ee06cc0a4828f00f606420d9c9b50cc5057e00e869082ab00740aa8695019e1af20aac15505e6173c2b9885d01f6291c2e685b10bee10ec21483f7003a057c0a480ef03660e542f2888509ee0b5c39541b385e6173c2b98a470e5200c416a8835098e2482077c8b9017203ba0afc2f30bae157c15c89b50e4212e43304155803a1a52077c1490a0a284452e84c7062a0dea069c28113ad026629886ca80830fcc54983f30a120102018c72f0ea629ec354402d88562a8a011c7430e4e16cc35040218856111c5608830803b0074010854907f214141658a41005a14940a181830061008600e80230041013e1bf863a80670fdc1ef4021804200742a4860103c20fdc4274021803a0b2c010841f141e0be4011811503b602640d9402385f20fcc2828439072a0f6c02e841f0242283c1658033021e008a019c2cb05e100c605481aa804300841fc801d0a0a0b2c520802d028602a40d58143075204440ed88c5018e078a016c3f90a0a10e411483df073a08ba010c3f7046615a400e8505059600b401081ab006600c409540338a0a00041c18845107a20841238846804310e4282802101de034c2e08033111a0c64027833881a710e4282802101de14b4165819b066201740af82e5045900ce13b8154805b10e42828021000215a41658549139e22b442784e10a7e14742928853103e238c26982a5118e20e4107884101a600cc0f98247100d00861ef8021005908ce092801c845b0cec01488c5025208b415882330a45) (q (ReplayFast.packedGroup 6 0x41bf871901de1ae2031c005003a016a030c0fd14c5016e02d806100d600142a2805b00c221b40938001016e132c263843d05ce14b44778a190686018c45c80f70172107c3338749084e0264051406380b600142a28061016e132c000886d13e602ac09388ef14320d0c09784fd09ee10f40ce852d087e1d2421383eb018a17342dd83d30722106c211838f061e2b0a030c00100c2016c002871900c604aa030c05b00c20b141608261016a000438c80050a8a04044aa8163011a202a080c3eb084e04bc09b8135076219d40f286ba80c30004002805b00c20b143838101058a04aa080c2c50e0e018e2a285071462131c26584cd0d960fac213813506fe018c22185cd0b760fa4382808f89d6023a031c199084e0cf41bf84430916173414c85b10381018602d806100c60b040008163020204ae1f5842706fe110c2e6886302b21bea080c6c90e6604cc1c7837f104d018e03080010e320dfc031408f87f61472031c3eb084e110c2e688630d720fac21388ab0dea0ee4344406180b6001400088a300c210a438383eb03ae0312030c54502de055a02dc05b011e018c384403580ca00d405f89f500c2221c14f809d08d629b44b6406380c60012047c001000a049c3a48175011e1d3202dc05b000a0004093874b0201049e4678004820305ec34f8749137e0fac0f7405b800a016c080870880730b1c0ce82e304ee086c4bc8a77047e07f40ec80390a160682080c54505bd023e1f5813505b6080202dc0010e320004369808f07d61b5409a837f00b5023e1f5808f01471734062408f90c6113c35c405b89160b6c38f402b8b9a16c40d74005800200ac002808f0a9227cc43684f70e32109c1f584450b9a175c2c6855f00b61c02047c00500021c6421383eb088a17344318abd0d71016e13782d1026e0a4c25c40058056001402d80cd00d71524273405b800a016c11d83eb070a109c22185cd10c606d4365405b80021c641f58385084e110c2e68863035200ac170854d024e033405a81b5011d0016002802b00020404051805b0e920fac09582c90e92109c22285cd0b6210f417386391172296419e837f017202fc1bc8a25098e06ac50880b7013a289c106405b81460404002802b0a5a00040b382c90e920fac03582e507460d3c02d8161044228c20b3c7490257109c1f584450b9e07cc34f40a3814604060808709058a00aa080c00502020004320842707d611142e7857303b608ba080c00500020404095802b117202e421e8a07098e06f2080c00500020404095c749084e04aa080c00500560004080842707d611140b381f10d362b1433d41678a9a055e13d85070be610c428f899700f210ba080c429020206cc2e681f110c619e42cf8698820315344aa400582ce0014051802b0002040438c863107d62b1430882e7087a23bc50c8932820300ac0ea802b0002058c0f486fb026e152441540a3858200aa002c167005600040d481570596028c21383eb088a17442b780050c6218ac09b8ac50202184431b82e7087a1462002c00507d601aa051c1570c8207a4002c0a3059623bc54d800503c107a61bf823682af07a40ab41d58a9201c426080c88353098401541678e12059c163802b04e629520abc1d502ad059e01581a9030a1884283854902ce255a0d4c1a9030a07a621383eb088a075e2e785730dee258434541a9805600040d441ad8a92261a0d4c1b30b9e15cc0ab816f85862a2a0abc69d12c21c8a015c71f000208e4109802b02de055c1c280d90db5055e1c28719005a13e43808719070a03bc10d802d09ee09dc0ec86b90436075c164819b05c6247c0fe889902a2055c46281a903d211720b7c23900560d2c2e78573148e1a42015c627047208ec1f58a090bae157c015811d042608e4015823b048a0fac50485d70abe135c27b816f048e0adc02b826904361ae452481ac848f00ac36d424587d628242e785730db626fc34841a18342247a015c2130472000438c802b07d6090626b84f90e0100ae313821b0e320fac26b84f702de00ac13b81d70d7206b648f8151018606b2015c21b1412175c2af84d709ee0b1c12082690d72067417181d9113207f40f4802b074d09061248690839b021c0e642138472000410983eb1412175c2af82250df1084e1bf842b088e175c2af82250e59084630c89bf0c1504ae1f584450b9e15cc09541fb84f21a6a0e6c21304220aa40fd81cd14da098a11dc0010e3108de364825d0e65070611b8376835b0b8c0e081bb080e06b2023c37f09f2011a0d6c065006a054423585d301c600a40d6423991a21c2211bc3cb0b2107ce2b989bf0dd106fe0df89be83e3173c0f981f0846b256c34d416f85b614ca06ac2d301a905b615c842d05a605bc22282ef02da2682119c2b701a905ee0bd86f2820309b408041bd885206f41ee422f8c0e258430b422d871e01e4075421f842e0adc29d417b8a8e1ba20bac6cb0a8e1b52095c12b0d3d05be15c817b02de27042b8817509c505ee42e82b902de05ec4e0420186fe122a0f1c42d03c507ce2e685cf10c615cc4558961137e1b7a0f8c57312c226fc35641ef86fe2b1a0f2c37f0771078e1f683c680032344000408f811e203a0f0c8d30355076e4df860e811f023c49341d5885206fe2da83dc837b173404cc5b1013102360de808d011e19fa0dec6150c11) (ReplayFast.packedGroup 6 0x29ec2b985cf0b2e15c42fb82bd02b21c244d782cf029226c44da801703da0bb43818269085625f450484f707ca14440c980c380de030a0acc01714f615cc2e7813d0b2e0af4214844507ca1d240e482ed02aa09a40abc14700ee064a0aac1ed0dfd054621f80390e8d051601c873e828310a4477812f117202e4351813987ce0dfc19e84410b9a16c42dd8379148a25aa099c2cd0a9201b2096c6c30daa256c368412b832a062c1f28aa6802b0e3c00a41238a621a1a08fc5310dd5046e56785310d41045e4d58696822728ec319410f82760482086c3830c2503fe0c388ee81e3084431a40cf819e1d1a070c6a90a8e1a7a06fc2270005033e2a38752817b1d54338404386160e24198402f87ee0c3200ec3830c05006e30986b3135619ea00ac40300ee29c429288250321000e37c801512ca006c001816b0029000e00d8015002e000c08d83ff09e627f403a8285025e1ae4384869110b615e42b983bf01fd000e00d8015002e1ae438487150006151400e80430e3200bc4518700805f25c409d857b0ab600bc1e840438512037c05e847f0996033a001c017002a1ae400d870905a61c5421681990512000c38f852b0086038438c8ab70726268c1b8896e81c30a241fc850d029e01d452d8980808701dc07e888103ed000e00a82890a92010c001871901bb0fe44ca40bd87f227c200dc0150512005c00d83ff09e61ae429385450e12024e56786268037005c35c80150512189c3848acf0a8a007402183830035010e1f28995156d006e21683b480070b4c2168199002a05a422289a3134217342e7812f008604e409d88630b7615cc380821b04ea0b941318a3b017a189c04983930e2a27f4348885d1556006c001409389ee0f3c1b4837506de15541c787f50a721fc200ac6f912ba005c00a865d012602ae00e87088127228c38486b90e0200142cf85790ae6024c34882b9034a03ec50680dc81271ae438488a30e02167c431859504de04cc169842d000a0b242b483cd0db6024c17584dd01c2189a00ac0150cb9024e2a483e50cda141406f847f0996033c28e4015802e005435c870902da1a4200ac3cd01e200142b486b9085a001422280ab0e12024c13b85d70abe173416989a505921c7c36d82970c4e0ebc08680148157001435c88a30ad202ac38440f187da1c52055c2d3085a1b6c119870081272b14380408d82aa1882028c9650e11005e00b82830df1005e00b8708807323bc09f843d05ce296445c852d033a05e42a588a9051a04b44a7815d084615fa014c38b005100d601a8051021e06ec46480e4803f06740e382cb003e1764534820503560ac401c80f0810f16dc2de4017802e1be2014c0a5074a051401480ea809723bc45c80bf0b0a01bc09f82e7087a296404b8566805f0c541c7808c802f00bc00b804b0116021c38c871f012602ac55b824081ff048c388408b800a1972042c95b0ca9012e0458000802f00bc025808b010a021c14480170d1e1a4c2a381130bf6156c05580170d1213e4214838b01261a341f38393079e0c54046c07714e10216042808785ce10f4046408581160ae41c58093003a2adc12585cf0ae6069c0438998809700bc02580170d21012e017804b022e0074042866d0496173c2b9885d01bb1c5407f865c810b00742798085049603742e7411d87da1c4a042c65d07d61c62025c125003a012c08e824b023e03ec32e83ed010a1c5208ecabf0572173c2eb85730abe217417680fb010a047437e80ff0ca9047e55f82b910ba15cc2cb82ed0e020476137865c815726cc13a814700ca02aa046c8b911de296405f808d0b0a01c41448170822f0e2c0388549097e136a089c2d7070208d2045c3f9011503762b9885d01f60efa051c1090e79022e051811701460524037818c810713a40be4007800e2332033c8ef027e22e41d4843d0a5a0674210806705ea020c20d839f00731164038402f80721be44f482890116151c38f86270db601c410b84f1070622e405c802f01ba1a42045c6270db60adc10b808b0e3e049454187190e02109c1c181d08117085c16a8a670b2e16642b98593133e0d2c34889230e2100be491802f0225021627982428073197431380851506007437c800515060b8c13b821b00961c6438f82d50a2a17342e785f70ae60b5c27b893512ea05441c180390e2a297c06c86910db6026c5264039879a13cc348803901161b6a042c627010a151c035871e810b1be40028701023e175c2af811d010a1a440e580ac823f001408f871f024a049c38c411f885600ac2ce8719023e1c52093c38313f102de1c5818080db067429682e7016e27cc45c806d11dd04461c580a501cd041e03a81470316041c08880b282130e2c13f84db1416147a082c38b014a2662080c38f14e903f61c78a7081ef0b94283828101df0504543407f80a201fa040c1ff059a0ac2036c08109c90046039806d0021028e4d8821d0185005643180a3002a274c0f380b9012e17bc00840db8676031646c81f8816b04640c640ab817e01d4046818a804f01d413e802681470aa40b9409987fe264408a80db031d024e1ff828900ee21a2046c109022e0042001c0030209018e21d809280c309b4030896080b7152c226402b87d60b6427c89f6800b1c44002800100c6016c1bf8545016e131c38c842707d600ac221405b80b6))) (q (q (ReplayFast.packedGroup 6 0x12e025862e80cb00f402a871901be1c54169842d056e0f9c4d1840113420bbc05c8217027609a4313870100ea105c07b812b01c6079c4a4405f808e1c4202ac055000e011c03e86d505aa0a5c2cc859306961b3202ac62700aa1c6402f80070012015c36980df056e019411e870080cb1cbc012873c80bf002400380df00bd0156004804700a9017e02b86d50da21af409686c30bf6086413584f90b1e025c54f40578502026202ac077071e03f408080f9013a0c4c22a88fd01d1014603b838f01fa23f4072404b804a18ca023c0df051e0e1c03d80c514e9010616a82ee80130024384401b80ea2a5a004c01b0d2210b400480b905a606e44318595116a15e42b9885d13460f9413480fb0965006e003801b0d22002401e842d01720b4c0dc88630b2a268c1f28aa1116a09a406f837d00ea036a01ec0070d7100e606f801980ea00e44c04009800e0f6402380090032010402586388033182c025867680130f640498019008e001c1ec80510012001c02a89ab007a0bca004c05500120bca02ac0df13561ab2028c0070c25006602383d90032183c025c0bb1469011e00383d9008e012c02086391356047a005c5710ae6002c057404b8c16046c33b4047800e0f6402386ab159e1872023c04707b2024a024cacf0c5d011e02389ab000e0f643094047800e0f640238607024619ca023c3d9008e01f41ec860e808f001c30280d10cf9010635889ab0c2100f62eb855f03da1484357403991b20402012c26b021d0066003867a801300242e7400b90c617dc02a40098ae629ec36740078016001c00483ff051a0062004c00b05ce10f4004800705fa002400580df059a001c01c8a8d004a168201cc8b900150096173852d033a148425889fe803301c42a484ee8017002c01c800700161c6421d81490bca054c0128019070613dc286802d15620b6408b86e68073285438c4025801200f40058719000e03b40a98025085200e4343402580161c640038153004a26ac354403d800e002c38c8149033a10741ca843b008212ec19f82ac8017002c0038027822a05fa012c0090c85002e0058025004e0e0c004837f0c35009e01389ab004a002c1bf80090c45009e01283830012002c012837f0c19009601380250016109c00480390012037c371861d007e1b5a01cc0df0c3e1bb4372803d088d009e01286870012181c4b280df0d021a0c15a8aa90b5500964b28427004e26a40cb800b0012037c01c84470b9e175c2b9855f01e226fc55982bf004a18f201cc9a90c5a18ac04889a71555009e4b280270d3e0364354400b8db6259400c83830032037c01c8047000e109c4d480090d3e0b540b382970d3616542cc814705c60a042fb859304460b5c22484f7078a0f24132838700161d144164047884e26a43544039884e26a434a4025857614ac16a80250406015a013c0090c110066004862680170ff40054009801223bc45c80bf0b0a01bc003801901ae037c21f8027007204ca013c04b001100664d880c1017e04640a483f500910026004800707fe009c3804009808e0144004801900be005c13580890de10026004804700a2005c02f80650e322854384406585b209ac0448a130e1d017e00380d70d2101463798065000e014400b800905a209ac509874e80a3035c35440478e3e005c4ad85ff0abe07b402840278502055a004c007004e002200cc6f1142a1ba2004c01700be1c7c380869112ca1c24135808902ce1c62003c715000e0ea438c84270012001c47788b9003204bc05c81390e21006602f8066800f011c00c8009000e070c382838301b21b62023c0070ea5006600c863f000f0064004871f008e001c38c8009136226bc14e8a21081226d450a820b0856097c27b85350bfa164c1798626800f189c1c183e7085611042e685f712b61c042ec814705c626cc1408407000e288443b829f0e120c14131404780320024210804700121c7c00c87190166070c38440b387ce10ac06f82d5113e189c06988a4808f26c44d783f9151a0a740d8809b051e2a5200cc019008e25943a3406592ca1d3200cc009008e00643a88065002e2afc38b86fd12b613e410c826b0bf6163c129809783be105a023c009008e006438c404780ca017c380871f008e1c42032c281020d002603280090db218944d5868c80cb025c0928064812f1c6409e85cf0ae61a4453d801680cb1a44032809713561bba04bc06500121892032c0090d22019400b8a7b0ae6173c09e8719142a0bcc31c40658d22065c004801714f615c42b985f70b9e04f438c80650a5610ac16a82d71412111c29b84f707ca23841c883650b21019600b8a7b0ae6173c17986288013025c0328009117202fc477858500de0ea4059804b02a102ce00b8a2900961b6437e815d0e19025e3528065801222e405f88ef0b0a01bc00b83a9145210fc0328a7b0ae6165c2e7813d02aa012c0d9814480cb00241d486a70012012c0a04009818605840ac85d9084a037c36c8009037e1c32004c5d90822101c140838b00ca00240ee898080cb17642088407028e0194059809700de239c1ae40c382b205844b2816d0e0a005c38b808904d61bf2044c42b135e0b3c151814913620d6c04480fb07ca2634061818c82db005c38287130e2e1bf40b3c95b10be07b20b0c1590d190576168826b142505663488965002e) (ReplayFast.packedGroup 6 0x606f8001002e000435e80130012003c01c80570082000402d842d0a9202dc46f86610e5a03540d18720801f000400780138002016c392400f8d7a00240244001802600142a481690002089c02d852d001e067417389ff024a2a0c03589f311de132c05b805e801f003c000805b0012004c011801b08be165c2cc85730b26258400e867b0d4e10b40d18069004d003e009816900b6007c01e8125034601a4007401f8a920024009816900b601ac01b401d8012028433d40138026002400e812500d600ac337401d802600240038071150612dc01040138012016435c80090a92031c40f80bb0c4d000600f80090002015c01580290716029401d82b5003a004c03284290da2035439d401d8012006c22f85990b260ad400e81a30852009a00fc00900b2000200ec271056a00242148189023a0bba000c01f000100562c98126801b222c0034001800200ec004801d000e00343278015000900360048007085a0034329807d0c050076000803b0ad204c435c84270012001415a8227159e012c301400d856a09c4050812102ca1c62000c2270012003421c8505008a000400384210a92264c14e85c505e2234c09480f3006500362a48719007600240068007008600241c3884b003a028408640438012001c045400d80761c642b48427056a0024006801b088e17342eb88630abe07b417682690d72152408981b705ca141c518812f0099004e2828439033614b41ca889507e60f6c19f834100ba004c44384950a860eba01ec00900b600ac3a4401f803e01aa01dc05b0e11007e173843d044e14b4004801f000d00de063808d103d00462948341002100c613e80ef0152052c4ce4001801200040228006804f00242ce86cf01aa1ce2008ca7307e20c2c0bb801103d6221a00dc2d30d710066004887900ad00260018009119e02aa00ac387006e0c2c1fd81770662014c04d88af042a29f2004c8cf002a00240358009003218e400c80150706006c335838700090066004862700120064063802710260ba413f8814803300240638383002a009c40b8019070e0002013c0bb0d7100661c180150e32058c32e86b9000a04d405d8387102100562a2828f01ba005454184b7051e006407f81f6803301c40fa822703a500563848545002a0a3c38c85450806149427b86b904aa1c0200ac403091d00361c1804e801323440558003001a151400483d7034611fc265803b0d72197438081e30e29003e36587350e8e078c335400d800600342a287090012068c23f84cb00761c043488715043209ac01e81c5130100260048718801b151400680a513de0a744c98050801b14b402183f90872141423f8993001a08a4265829d14ba003c0d8831908d500364c9829d0286053423581ab03060052004c8d1001a015400480bd000a01e401b400d80aa15140138009017a001407080df016e02c41f580cf133615d42dc839b09d200342a3872f00c2028a006c055004e038400480bd019e0fac06f8545000a02dc058899b0aea16e41cd84e90e4a018408487348013151400482890bf200240b58055019e002414487090a8e15140bd800d0e9e0e2c036400d80aa0024144802701c2019c4df400980aa1c242a385450e5e002400c804702ea0e3c03b845b019229c4006849512fe023c27b850104aa1cf2004c7090a8e0154397802701c2033c01883e70726040c2ba85b900120eb2036c39307ce01dc2018a4f14e2149453a84e9062a13dc17f80871539019e2b985cf0aea16e4213854507ce0e4c221837d00ee293c0418a74808f0e3c03b804680ab015401380670e120b4c32e869111f2000a033c0270a8a037c03380b7059a1ae405b806c80c304dc030404d8a3e09941118263138a0a7c1548231041d010e03b845b01fa0f6426688fc804f009c052822c804f010c002802711a202f2013c105071e01dc53a802712862602021c06700520154021838b014a2374073804d0195010e1c580a5006e0c2c1fd88af0086014c10a83ba80a30144281853c80cf022c02ac54500ee0e3c2018a71091e015201cc02b000500d64f7829d074a029401a402b80b2015c0158039058a00a438480a10d7100e602c85a90d2100ae38f802b00ae21e402c83eb0e12015c4f782b304e200e2015c0590b52019c34f86a9005607ea033c0590b520fac13882b500721aa2032c549146206b4283844b09960d8427583971379017e50c80f501010136052838b0222013407540598082197202bc041011500562a48014808f0ffc0234015802a293a02ac881082d005603b810108f20052023c0e901d602fc060809f0b0a02d2020c0070082152403b810107b2100c1c7833908b6032400680eb00b213344868a1b1522023a020c00700ee04041ec8403071e03f40758059014e027c04a897b019604fc0c6810b0626286c22b403d857a162a012c6dd0e1500160b48004803703340af400f833e003a003c965000e1c22004c2ff00ee0402003c6db007a001c012821f0c4d001e0128009000e0fe4216837f088e173443183170035001e004800707f2006a003c02501be001c00486bd025e053c0d980070b9a163436182d1043209ac04b8250807310ac02040258072001c02386cd05a616fc31d40098e3200f402f821f085a002402a8065056e037c012804b8a42012a012c2b7085a015c00180250e01)) (q (ReplayFast.packedGroup 4 0x25842b284290ae62afc2e7815b0b3a111428682070e2d0016003800502d2000c00787090022189c1c5800b001e1c240088627000e001400189ef053a0b54215800d02d2008446e806300e600ba008c0070006005c11285990b260024179400d800e000c00b80090072003438482250b320054313400d801200e40008007000a000c00b870b0c520ad4138838313f2173c2eb85890abe117c1488295004a02b41158a22800f003432e8009000e0104098400d800200242138039001a00444b2865f0c8a18044d58383088e19442e685f7030a0212008c0030832003632e800f001a00240018039002e001c38481670022130c31386910012001c00180170e020b8c0a3828107060bcc01685cf09ee15cc13181cf053e0732008c003002e00243138691007e1c42006c011001a1972008c00f0cba1c2438a80090006005c0b3800705960f9c38084d705c6176427b8407006206c2005c07f0069000e35c800f000610b4004801f00161a4400d800f003e004c00480570032004438c4019801200e2009c69105b61c5421680190006004c384402180061c4c0098706803f002402c801a80270ad40094011814a0e24008401b80361ae2006c00900190076001800100121a4c2d4865e8017002c4b0401b8012189c298800e80270024104400f8e3e) (ReplayFast.packedGroup 1 0x38d0e3a23440038003002e00140008709044a165c2b989610d210006002800702d2000c00b800100120074385871b0d26)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15493 : (runProg 6 (evenMask 217) (s15493,get4 s15493 0) p15493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h23 h39 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u84 := (R (R (R (R (R Z5338 u20 20) u23 23) u62 62) u87 87) u126 126)
  have good : Claims4 f s15493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6664 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1095,(R u124 (R u100 Z2285 100) 124),(R (R Z4737 u23 23) u87 87)⟩,⟨(R u65 Z232 65),(R u124 Z1449 124),(R u49 Z2576 49),Z5089⟩,⟨Z475,Z1729,(R u124 Z3029 124),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z593,(R u39 Z2034 39),Z3489,Z6260⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7194 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1292 93),(R u109 Z2364 109),(R (R Z4815 u23 23) u87 87)⟩,⟨Z286,(R u93 Z1486 93),(R (R (R Z2650 u20 20) u56 56) u60 60),Z5147⟩,⟨Z504,(R u100 Z1848 100),(R u124 Z3101 124),(R (R Z5596 u62 62) u126 126)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2136,Z3641,(R (R Z6340 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7452 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1356,(R Z2456 u46 46),(R (R Z4892 u62 62) u126 126)⟩,⟨Z331,(R u93 Z1527 93),(R u120 Z2773 120),Z5251⟩,⟨Z541,(R u109 Z1906 109),Z3261,(R (R Z5723 u62 62) u126 126)⟩,⟨(R Z774 u80 80),Z2188,Z3729,(R (R Z6472 u88 88) u116 116)⟩⟩,⟨⟨Z141,Z1408,(R u49 Z2523 49),(R (R Z4989 u62 62) u126 126)⟩,⟨Z383,(R u93 Z1583 93),(R u113 Z2928 113),Z5432⟩,⟨Z560,Z1974,Z3351,Z6068⟩,⟨(R (R (R Z958 u17 17) u20 20) u23 23),Z2239,Z3794,Z6552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6791 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,(R u109 Z2314 109),(R (R Z4754 u23 23) u87 87)⟩,⟨Z256,(R u124 Z1455 124),(R u49 Z2586 49),(R (R Z5103 u23 23) u87 87)⟩,⟨Z488,(R (R Z1736 u33 33) u36 36),(R u124 Z3033 124),(R (R (R (R Z5540 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z601,(R u100 Z2069 100),Z3564,Z6276⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7305 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1310,(R u45 (R u39 Z2384 39) 45),(R (R Z4825 u23 23) u87 87)⟩,⟨Z290,(R u93 Z1493 93),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R Z5192 u62 62) u126 126)⟩,⟨Z509,(R u100 Z1855 100),Z3105,(R (R Z5623 u62 62) u126 126)⟩,⟨Z714,Z2156,Z3651,Z6412⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7466 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1368,(R (R Z2461 u16 16) u46 46),Z4926⟩,⟨(R (R Z351 u87 87) u103 103),(R u93 Z1532 93),(R u39 Z2801 39),Z5262⟩,⟨Z545,Z1937,(R u124 (R u120 Z3295 120) 124),(R (R Z5741 u62 62) u126 126)⟩,⟨(R (R Z907 u17 17) u20 20),Z2199,Z3738,Z6496⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z1413,(R u49 Z2527 49),Z5006⟩,⟨(R (R Z404 u80 80) u88 88),Z1624,Z2946,(R (R Z5462 u62 62) u126 126)⟩,⟨Z565,(R u39 Z1984 39),Z3393,Z6128⟩,⟨(R u84 Z971 84),Z2246,Z3823,(R Z6580 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7060,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R Z1144 u88 88),(R u109 Z2319 109),Z4773⟩,⟨Z267,(R u29 Z1468 29),(R u49 Z2591 49),(R (R (R (R Z5113 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z496,Z1755,Z3042,(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z615,Z2083,Z3591,(R (R Z6300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1342,(R u45 Z2394 45),Z4838⟩,⟨Z295,(R u93 Z1499 93),(R u113 Z2720 113),Z5211⟩,⟨Z513,(R (R u100 Z1865 100) u116 116),(R u109 (R u93 Z3151 93) 109),Z5654⟩,⟨(R Z721 u80 80),Z2176,Z3680,(R Z6428 u116 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1381,(R u49 Z2491 49),(R (R Z4952 u23 23) u87 87)⟩,⟨Z357,(R u29 Z1554 29),(R u120 Z2868 120),(R (R Z5301 u62 62) u126 126)⟩,⟨Z550,Z1961,(R u124 (R u120 Z3308 120) 124),(R (R Z5841 u62 62) u126 126)⟩,⟨(R u84 Z923 84),Z2211,Z3760,(R Z6512 u116 116)⟩⟩,⟨⟨(R u84 Z179 84),Z1425,(R u49 Z2532 49),(R (R Z5056 u62 62) u126 126)⟩,⟨(R u65 Z440 65),(R Z1631 u16 16),(R u124 Z2987 124),(R (R Z5497 u62 62) u126 126)⟩,⟨Z573,(R u39 Z1993 39),Z3451,Z6196⟩,⟨(R u84 Z1018 84),(R u100 Z2270 100),Z3866,Z6615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1255 29),(R u109 Z2325 109),Z4802⟩,⟨Z281,(R u29 Z1476 29),(R u113 Z2615 113),Z5132⟩,⟨Z500,(R u100 Z1800 100),(R u124 Z3081 124),(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2116 109),Z3618,(R (R Z6316 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,(R (R (R Z7433 u16 16) u80 80) u88 88),Z88,Z88⟩,Z1350,(R u109 Z2420 109),(R (R Z4857 u62 62) u126 126)⟩,⟨Z300,(R u29 Z1503 29),(R (R Z2760 u56 56) u62 62),(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z525,(R (R u100 Z1869 100) u116 116),Z3242,(R (R Z5691 u62 62) u126 126)⟩,⟨(R Z748 u16 16),Z2183,Z3710,(R Z6456 u88 88)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7486 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1394,(R u113 Z2508 113),(R (R Z4970 u23 23) u87 87)⟩,⟨Z369,(R u29 Z1566 29),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z5424 u23 23) u87 87)⟩,⟨Z556,Z1970,Z3325,Z5942⟩,⟨Z927,Z2235,Z3765,Z6528⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u84 Z1444 84),(R u113 Z2556 113),Z5067⟩,⟨Z455,(R (R Z1656 u80 80) u88 88),Z3018,(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z580,(R u39 Z2001 39),Z3462,Z6216⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),(R u124 Z2278 124),Z3881,Z6636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6668 u116 116),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1098,(R u124 (R u100 Z2288 100) 124),(R (R Z4749 u62 62) u126 126)⟩,⟨(R u65 Z233 65),(R u124 Z1452 124),(R u49 Z2577 49),Z5091⟩,⟨Z478,Z1730,(R u124 Z3030 124),(R (R Z5531 u23 23) u87 87)⟩,⟨Z594,(R u39 Z2039 39),Z3495,Z6264⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7200 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1293 93),(R Z2381 u126 126),(R (R Z4817 u23 23) u87 87)⟩,⟨Z287,(R u93 Z1489 93),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R Z5163 u62 62) u126 126)⟩,⟨Z506,(R u100 Z1849 100),(R u124 (R Z3102 u116 116) 124),Z5602⟩,⟨(R (R Z693 u16 16) u46 46),Z2144,Z3642,(R (R Z6341 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7459 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1357,(R (R Z2457 u16 16) u46 46),(R (R Z4903 u62 62) u126 126)⟩,⟨(R Z348 u103 103),(R u93 Z1528 93),(R u120 Z2776 120),(R (R Z5256 u62 62) u126 126)⟩,⟨Z542,(R (R Z1920 u97 97) u103 103),Z3263,Z5724⟩,⟨Z776,Z2189,Z3733,(R Z6476 u88 88)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1409,(R u49 Z2524 49),Z4995⟩,⟨(R (R Z400 u80 80) u88 88),(R u93 Z1591 93),(R u113 Z2933 113),(R (R Z5441 u62 62) u126 126)⟩,⟨Z561,Z1976,Z3352,Z6072⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),Z2240,Z3799,Z6560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6917 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1140,(R u109 Z2315 109),Z4757⟩,⟨Z261,(R u124 (R u84 Z1457 84) 124),(R u49 Z2588 49),(R (R Z5104 u23 23) u87 87)⟩,⟨Z489,(R u100 Z1749 100),(R u124 Z3034 124),(R (R Z5541 u23 23) u87 87)⟩,⟨(R Z612 u80 80),(R u120 Z2072 120),Z3566,Z6280⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7306 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1328,(R u45 Z2385 45),Z4827⟩,⟨Z291,(R u93 Z1495 93),(R u49 Z2682 49),(R (R Z5208 u23 23) u87 87)⟩,⟨Z510,(R u100 Z1857 100),(R u45 (R u29 Z3121 29) 45),Z5624⟩,⟨(R Z718 u80 80),(R Z2157 u46 46),Z3671,Z6416⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7467 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1369,(R Z2486 u80 80),Z4928⟩,⟨(R (R Z352 u87 87) u103 103),(R u93 Z1534 93),(R u120 Z2815 120),(R (R Z5266 u62 62) u126 126)⟩,⟨Z546,Z1943,(R u124 Z3297 124),Z5742⟩,⟨(R u84 Z920 84),Z2203,Z3756,Z6500⟩⟩,⟨⟨(R u84 Z173 84),Z1414,(R u49 Z2528 49),(R (R Z5010 u62 62) u126 126)⟩,⟨(R (R Z405 u80 80) u88 88),(R Z1627 u16 16),(R u124 Z2975 124),Z5463⟩,⟨Z567,(R u39 Z1987 39),Z3417,Z6140⟩,⟨(R u84 Z972 84),Z2249,Z3830,Z6584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1145 u88 88),(R u109 Z2320 109),(R (R Z4782 u62 62) u126 126)⟩,⟨Z275,(R u29 Z1469 29),(R u113 Z2612 113),(R (R Z5114 u23 23) u87 87)⟩,⟨Z497,(R Z1763 u97 97),Z3044,(R (R Z5566 u23 23) u87 87)⟩,⟨(R Z616 u80 80),(R u45 Z2084 45),Z3613,(R (R (R Z6304 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7421 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1343,(R u45 Z2395 45),(R (R Z4847 u62 62) u126 126)⟩,⟨Z296,Z1500,Z2731,(R (R Z5220 u62 62) u126 126)⟩,⟨Z518,(R u100 Z1866 100),Z3232,Z5657⟩,⟨Z722,Z2177,Z3682,Z6432⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1382,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4964 u62 62) u126 126)⟩,⟨Z359,(R u29 Z1556 29),(R u120 Z2869 120),Z5302⟩,⟨Z551,Z1962,Z3318,(R (R Z5852 u62 62) u126 126)⟩,⟨(R u84 Z924 84),Z2212,Z3762,Z6516⟩⟩,⟨⟨(R u100 Z180 100),Z1440,(R u113 Z2553 113),Z5058⟩,⟨(R u65 Z441 65),(R Z1632 u16 16),(R u124 Z2988 124),(R (R Z5508 u62 62) u126 126)⟩,⟨Z574,(R u39 Z1994 39),Z3452,Z6200⟩,⟨(R u84 Z1029 84),(R u124 Z2271 124),Z3868,Z6624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7077 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u93 Z1281 93),(R u109 Z2328 109),Z4804⟩,⟨Z282,(R u29 Z1483 29),(R u113 Z2616 113),(R (R Z5136 u62 62) u126 126)⟩,⟨Z501,(R (R Z1817 u97 97) u103 103),(R u124 Z3085 124),(R (R Z5576 u23 23) u87 87)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2121 109),Z3619,(R (R Z6324 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7442 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1353,(R u109 Z2421 109),(R (R Z4874 u62 62) u126 126)⟩,⟨(R u39 Z309 39),(R u29 Z1505 29),(R u120 Z2763 120),Z5235⟩,⟨Z531,(R (R u100 Z1870 100) u116 116),Z3258,(R (R Z5696 u62 62) u126 126)⟩,⟨(R Z771 u80 80),Z2184,Z3716,(R Z6460 u88 88)⟩⟩,⟨⟨(R u65 Z128 65),Z1402,(R u113 Z2515 113),(R (R Z4972 u23 23) u87 87)⟩,⟨Z372,(R u29 Z1569 29),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z557,Z1971,Z3333,(R (R Z5972 u16 16) u80 80)⟩,⟨Z929,Z2236,Z3767,Z6536⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u124 Z1446 124),(R u113 Z2557 113),(R (R Z5071 u62 62) u126 126)⟩,⟨Z459,(R (R Z1657 u80 80) u88 88),(R Z3023 u60 60),(R (R Z5521 u23 23) u87 87)⟩,⟨Z581,(R u39 Z2002 39),Z3463,(R (R Z6236 u16 16) u80 80)⟩,⟨(R u93 Z1076 93),(R u124 (R u100 Z2282 100) 124),Z3883,Z6648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6680,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1107,(R (R u45 Z2312 45) u46 46),Z4751⟩,⟨Z244,(R u84 Z1453 84),(R u49 Z2578 49),(R (R Z5100 u62 62) u126 126)⟩,⟨Z483,(R (R Z1733 u33 33) u36 36),(R u124 Z3031 124),(R (R Z5535 u23 23) u87 87)⟩,⟨Z595,Z2045,Z3498,Z6268⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1304 u81 81),Z2382,(R (R Z4819 u23 23) u87 87)⟩,⟨Z288,(R u93 Z1490 93),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z5176 u62 62) u126 126)⟩,⟨Z507,(R u100 Z1851 100),(R u124 (R Z3103 u116 116) 124),(R (R Z5606 u62 62) u126 126)⟩,⟨(R (R Z694 u16 16) u46 46),Z2150,Z3647,(R (R Z6343 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7461 u16 16) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1359,(R (R Z2458 u16 16) u46 46),(R (R Z4907 u23 23) u87 87)⟩,⟨(R (R Z349 u87 87) u103 103),(R u93 Z1529 93),(R Z2785 u126 126),Z5259⟩,⟨Z543,Z1924,Z3264,Z5732⟩,⟨Z883,Z2197,Z3735,(R Z6484 u88 88)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1410,(R u49 Z2525 49),Z5003⟩,⟨(R Z401 u80 80),(R u93 Z1592 93),(R u113 Z2934 113),Z5442⟩,⟨Z562,(R u39 Z1980 39),Z3357,Z6076⟩,⟨(R (R Z960 u17 17) u20 20),Z2242,Z3800,Z6564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6944 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1142 u88 88),(R u109 Z2316 109),Z4759⟩,⟨Z262,(R u124 Z1458 124),(R u49 Z2589 49),(R (R Z5108 u23 23) u87 87)⟩,⟨Z491,(R u100 Z1751 100),(R u124 Z3035 124),(R (R Z5552 u23 23) u87 87)⟩,⟨(R Z613 u80 80),(R u120 (R u100 Z2073 100) 120),Z3572,Z6284⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7362,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1336,(R u45 Z2386 45),Z4829⟩,⟨Z293,(R u93 Z1496 93),(R u113 Z2708 113),Z5209⟩,⟨Z511,(R u100 Z1859 100),(R u109 (R u93 Z3147 93) 109),(R (R Z5641 u62 62) u126 126)⟩,⟨(R Z719 u80 80),(R Z2158 u46 46),Z3672,Z6420⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7472 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1370,(R Z2487 u80 80),Z4930⟩,⟨Z353,(R Z1552 u126 126),(R u120 Z2818 120),(R (R Z5283 u62 62) u126 126)⟩,⟨Z547,(R Z1945 u46 46),(R u120 Z3299 120),(R (R Z5752 u62 62) u126 126)⟩,⟨(R u84 Z921 84),Z2209,Z3758,Z6504⟩⟩,⟨⟨(R u100 Z174 100),Z1416,(R u49 Z2529 49),(R (R Z5040 u62 62) u126 126)⟩,⟨(R u1 Z408 1),(R Z1629 u16 16),(R u124 Z2976 124),Z5480⟩,⟨Z568,(R u39 Z1989 39),Z3427,Z6144⟩,⟨(R (R Z988 u81 81) u87 87),Z2255,Z3852,Z6588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7071 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1147 u88 88),(R u109 Z2322 109),(R (R Z4799 u23 23) u87 87)⟩,⟨Z276,(R u29 Z1473 29),(R u113 Z2613 113),(R (R Z5125 u62 62) u126 126)⟩,⟨Z498,Z1765,Z3051,(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R Z617 u80 80),(R u109 Z2110 109),Z3614,(R (R Z6308 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1345,(R u45 (R u39 Z2397 39) 45),Z4850⟩,⟨Z297,(R u29 Z1501 29),Z2753,(R (R Z5224 u23 23) u87 87)⟩,⟨Z519,(R (R u100 Z1867 100) u116 116),Z3234,(R (R Z5661 u62 62) u126 126)⟩,⟨(R Z746 u16 16),Z2178,Z3684,Z6440⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7481 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1383,(R u113 Z2506 113),(R (R Z4967 u23 23) u87 87)⟩,⟨Z363,(R u29 Z1557 29),(R u120 Z2880 120),(R (R Z5312 u62 62) u126 126)⟩,⟨Z554,Z1963,Z3323,Z5886⟩,⟨(R u84 Z925 84),Z2224,Z3763,Z6520⟩⟩,⟨⟨(R u84 Z184 84),Z1442,(R u113 Z2554 113),Z5061⟩,⟨(R u65 Z446 65),(R (R Z1653 u80 80) u88 88),(R Z2997 u126 126),(R (R Z5509 u23 23) u87 87)⟩,⟨Z575,(R u39 Z1996 39),Z3454,Z6204⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z2272,Z3875,Z6627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7080 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1286 93),(R u109 Z2360 109),(R (R Z4811 u62 62) u126 126)⟩,⟨Z284,(R u93 Z1484 93),(R u113 Z2617 113),Z5142⟩,⟨Z502,(R u100 Z1845 100),(R u124 (R Z3099 u116 116) 124),(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2122 109),Z3633,(R (R (R Z6328 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7445 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1354,(R u109 Z2424 109),Z4875⟩,⟨(R u39 Z315 39),(R u29 Z1506 29),(R u120 Z2764 120),(R (R Z5245 u62 62) u126 126)⟩,⟨Z536,(R u45 (R u39 Z1873 39) 45),Z3259,(R (R Z5707 u62 62) u126 126)⟩,⟨(R Z772 u80 80),Z2185,Z3718,(R Z6464 u88 88)⟩⟩,⟨⟨(R u65 Z129 65),Z1406,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R Z377 u16 16),(R u93 Z1580 93),(R u49 Z2895 49),(R (R Z5430 u23 23) u87 87)⟩,⟨Z558,Z1972,Z3335,Z6060⟩,⟨(R Z934 u81 81),Z2237,Z3773,Z6544⟩⟩,⟨⟨(R u65 Z221 65),(R u84 Z1447 84),(R u113 Z2558 113),Z5072⟩,⟨Z471,(R (R Z1658 u80 80) u88 88),(R u124 Z3026 124),(R (R Z5525 u23 23) u87 87)⟩,⟨Z585,Z2030,Z3464,Z6252⟩,⟨(R u93 Z1077 93),(R u100 Z2283 100),Z3885,(R Z6656 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6749 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1108,(R u109 Z2313 109),Z4753⟩,⟨Z247,(R u124 (R u84 Z1454 84) 124),(R u49 Z2579 49),Z5101⟩,⟨Z486,(R (R Z1735 u33 33) u36 36),(R u124 Z3032 124),(R (R Z5536 u23 23) u87 87)⟩,⟨Z600,(R u120 (R u100 Z2068 100) 120),Z3505,(R Z6272 u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7299 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1307,(R u45 Z2383 45),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z289,(R u93 Z1492 93),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R Z5181 u62 62) u126 126)⟩,⟨Z508,(R u100 Z1853 100),(R u124 (R Z3104 u116 116) 124),Z5607⟩,⟨(R (R Z695 u16 16) u46 46),Z2151,Z3649,(R (R Z6344 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1360,(R (R Z2459 u16 16) u46 46),(R (R Z4923 u23 23) u87 87)⟩,⟨(R (R Z350 u87 87) u103 103),(R u93 Z1531 93),Z2787,Z5261⟩,⟨Z544,Z1936,Z3274,(R (R Z5736 u62 62) u126 126)⟩,⟨(R (R Z906 u17 17) u20 20),Z2198,Z3737,(R Z6488 u88 88)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z1411,(R u49 Z2526 49),Z5005⟩,⟨(R (R Z403 u80 80) u88 88),(R u93 Z1595 93),Z2942,Z5443⟩,⟨Z563,(R u39 Z1983 39),Z3359,Z6104⟩,⟨(R u84 Z970 84),Z2243,Z3811,Z6576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6945 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1143 u88 88),(R u109 Z2318 109),(R (R Z4766 u62 62) u126 126)⟩,⟨Z263,(R u124 (R u84 Z1459 84) 124),(R u49 Z2590 49),(R (R Z5109 u23 23) u87 87)⟩,⟨Z492,(R u100 Z1752 100),Z3037,(R (R Z5553 u23 23) u87 87)⟩,⟨(R Z614 u80 80),(R u120 (R u100 Z2075 100) 120),Z3575,Z6288⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7409 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1341,(R u45 (R u39 Z2393 39) 45),(R (R Z4836 u62 62) u126 126)⟩,⟨Z294,(R u93 Z1498 93),(R u113 Z2719 113),Z5210⟩,⟨Z512,(R u100 Z1862 100),(R u109 (R u93 Z3150 93) 109),(R (R Z5652 u62 62) u126 126)⟩,⟨(R Z720 u80 80),(R Z2159 u46 46),Z3675,Z6424⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7473 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1380,(R u49 Z2490 49),(R (R Z4935 u62 62) u126 126)⟩,⟨Z356,Z1553,(R (R Z2839 u87 87) u103 103),(R (R Z5296 u62 62) u126 126)⟩,⟨Z548,(R Z1948 u46 46),(R u124 (R u120 Z3307 120) 124),(R (R Z5816 u62 62) u126 126)⟩,⟨(R u84 Z922 84),Z2210,Z3759,Z6508⟩⟩,⟨⟨Z178,Z1419,(R u49 Z2530 49),(R (R Z5045 u62 62) u126 126)⟩,⟨(R u65 Z434 65),(R Z1630 u16 16),(R u124 Z2986 124),(R (R Z5492 u62 62) u126 126)⟩,⟨Z569,(R u39 Z1990 39),Z3434,Z6184⟩,⟨(R u84 Z1017 84),(R (R Z2266 u36 36) u60 60),Z3861,Z6592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7074 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1215,(R u109 Z2323 109),Z4800⟩,⟨Z277,(R u29 Z1475 29),(R u113 Z2614 113),Z5127⟩,⟨Z499,(R (R Z1789 u33 33) u36 36),(R u124 Z3079 124),(R (R Z5571 u23 23) u87 87)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2115 109),Z3615,(R (R Z6312 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1347,(R u45 Z2398 45),Z4852⟩,⟨Z299,(R u29 Z1502 29),(R (R Z2758 u56 56) u62 62),(R (R Z5229 u23 23) u87 87)⟩,⟨Z522,(R (R u100 Z1868 100) u116 116),Z3235,(R (R Z5678 u62 62) u126 126)⟩,⟨(R Z747 u16 16),Z2182,Z3708,(R Z6452 u88 88)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7484 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1391,(R u113 Z2507 113),(R (R Z4968 u23 23) u87 87)⟩,⟨Z365,(R u29 Z1565 29),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z5422 u23 23) u87 87)⟩,⟨Z555,Z1969,Z3324,(R (R Z5894 u16 16) u80 80)⟩,⟨Z926,Z2225,Z3764,Z6524⟩⟩,⟨⟨(R u100 Z185 100),(R u124 Z1443 124),(R u113 Z2555 113),Z5062⟩,⟨(R u65 Z447 65),(R Z1655 u80 80),Z2999,(R (R Z5510 u23 23) u87 87)⟩,⟨Z579,(R u39 Z1998 39),Z3460,Z6208⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),(R u124 (R u100 Z2276 100) 124),Z3880,(R Z6632 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7081 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1287 93),(R u109 Z2362 109),Z4812⟩,⟨Z285,(R u93 Z1485 93),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z5146 u62 62) u126 126)⟩,⟨Z503,(R u100 Z1846 100),(R u124 (R Z3100 u116 116) 124),(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z2133 u97 97),Z3639,(R (R Z6336 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7451 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1355,Z2435,(R (R Z4887 u62 62) u126 126)⟩,⟨Z328,(R u29 Z1508 29),(R u120 Z2772 120),Z5249⟩,⟨Z539,(R u109 Z1905 109),Z3260,Z5719⟩,⟨(R Z773 u80 80),Z2186,Z3719,(R Z6468 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),Z1407,Z2522,(R (R Z4978 u23 23) u87 87)⟩,⟨Z380,(R u93 Z1582 93),(R u49 Z2907 49),Z5431⟩,⟨Z559,Z1973,Z3339,Z6064⟩,⟨Z936,Z2238,Z3793,(R Z6548 u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R u124 (R u84 Z1448 84) 124),Z2575,(R (R Z5088 u23 23) u87 87)⟩,⟨Z472,Z1712,(R u124 Z3028 124),(R (R Z5526 u23 23) u87 87)⟩,⟨(R Z588 u16 16),(R u39 Z2032 39),Z3465,Z6256⟩,⟨(R (R Z1091 u81 81) u87 87),(R u124 Z2284 124),Z3886,(R Z6660 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15493 ok15493)
