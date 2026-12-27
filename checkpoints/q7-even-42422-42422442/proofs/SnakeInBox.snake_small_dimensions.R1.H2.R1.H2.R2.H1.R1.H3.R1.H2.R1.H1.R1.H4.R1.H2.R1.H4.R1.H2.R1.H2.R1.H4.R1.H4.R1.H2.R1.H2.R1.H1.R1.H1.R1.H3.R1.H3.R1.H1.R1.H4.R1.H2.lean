import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s18433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084306414808068325404) (lf 57349) (lf 57349)) (node (lf 846771849111306380) (lf 134149546344456) (lf 846771849111306380) (lf 846771849111306380)) (lf 122610110881991) (lf 3195235)) (node (node (lf 2751537159) (lf 810734802801426462) (lf 2751537159) (lf 2751537159)) (node (lf 9076653869361651925158) (lf 135253218738246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980353181) (lf 1008895937198424092)) (node (node (lf 117108525670547) (lf 8265006130714777223212) (lf 117108525670547) (lf 117108525670547)) (lf 12953575607) (lf 139104664576181) (lf 12080144436)) (node (node (lf 319523) (lf 8265060179407863906358) (lf 319523) (lf 319523)) (lf 630859) (lf 3227941) (lf 11274616856))) (node (node (node (lf 1597579) (lf 7084369465202851627036) (lf 1597579) (lf 1597579)) (node (lf 1581229) (lf 82472901722126) (lf 1581229) (lf 1581229)) (lf 53332287348821) (lf 3342711)) (node (node (lf 11476787339) (lf 117658348077086) (lf 11476787339) (lf 11476787339)) (lf 11511025036863824265240) (lf 1585320401457348696) (lf 1134993975838007326)) (node (node (lf 84023517546404981246148614) (lf 138550008840236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 565315) (lf 135805928259766) (lf 954873083104755784)) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 614415) (lf 3359035) (lf 11677319192))) (node (node (node (lf 10000343173) (lf 112160655638556) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593337364) (lf 135249863294996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311374647496) (lf 85766403489816)) (node (node (lf 918828892453707914) (lf 8264961092519480180776) (lf 918828892453707914) (lf 918828892453707914)) (lf 104466222563498) (lf 1892515) (lf 783720904101576748)) (node (node (lf 48929945329673) (lf 116559910174766) (lf 48929945329673) (lf 48929945329673)) (lf 7822338331541218279556) (lf 3449251) (lf 14362894422)) (node (node (lf 31338833174537) (lf 116561923440716) (lf 31338833174537) (lf 31338833174537)) (lf 64327403610133) (lf 3211591) (lf 1008911876090232856))) (node (node (node (lf 4764852231) (lf 8264898036627138740254) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 108862791794726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510321693) (lf 548888)) (node (node (lf 18253725708) (lf 138549740404776) (lf 18253725708) (lf 18253725708)) (lf 12685058205) (lf 24159780904) (lf 864786796906020910)) (node (node (lf 120958896808084) (lf 109963242962996) (lf 120958896808084) (lf 120958896808084)) (lf 5973286983) (lf 3326231) (lf 918820090991050776)) (node (node (lf 828755251310133384) (lf 14362329174) (lf 828755251310133384) (lf 828755251310133384)) (lf 134705007206597) (lf 3539287) (lf 117656200593432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6420241642551826022428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 81373255860236) (lf 11745452199) (lf 11745452199)) (lf 135804250415255) (lf 3309929)) (node (node (lf 4899282953) (lf 7896071241543333707806) (lf 4899282953) (lf 4899282953)) (node (lf 9076653868811560468630) (lf 1769560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8523620447) (lf 756694358199435294)) (node (node (lf 117110136283269) (lf 8265042159511796252716) (lf 117110136283269) (lf 117110136283269)) (lf 12819292319) (lf 1135041812513980596) (lf 12215148598)) (node (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (lf 1679437) (lf 3211559) (lf 819749693805658136))) (node (node (node (lf 1089541) (lf 7527136358968959959068) (lf 1089541) (lf 1089541)) (node (lf 7717953587) (lf 107761669537806) (lf 7717953587) (lf 7717953587)) (lf 48934106505241) (lf 3375485)) (node (node (lf 3020136461) (lf 10604232734) (lf 3020136461) (lf 3020136461)) (lf 864792845495992488) (lf 15101321433) (lf 783718705078321192)) (node (node (lf 118208171532423) (lf 98967723868206) (lf 118208171532423) (lf 118208171532423)) (lf 1614019) (lf 1711436585662906428) (lf 1135017068199903304)) (node (node (lf 10846928731713944436742) (lf 963875881829974080) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1679561) (lf 3375425) (lf 954862082686615576))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 108861718052886) (lf 99517816152213) (lf 99517816152213)) (lf 761939) (lf 98960543219736)) (node (node (lf 253967) (lf 8265006128515753967656) (lf 253967) (lf 253967)) (lf 4362575901) (lf 1990851) (lf 900814488306475052)) (node (node (lf 10330573011789929414664) (lf 123156980039726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 5839069255) (lf 3178761) (lf 123156242088032)) (node (node (lf 3825541157) (lf 963882478899740748) (lf 3825541157) (lf 3825541157)) (lf 102762974726248130400632852) (lf 3391821) (lf 13422362648))) (node (node (node (lf 9597689991) (lf 6641602572536254922782) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 107764488110136) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 756694358065217564)) (node (node (lf 10134659219) (lf 8264925065921484406828) (lf 10134659219) (lf 10134659219)) (lf 16980091037) (lf 24428249132) (lf 95668451393582)) (node (node (lf 1288063580368977934) (lf 954862085505450036) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 5973286921) (lf 3391773) (lf 1134992876326060056)) (node (node (lf 11611234443) (lf 5239505895649074839560) (lf 11611234443) (lf 11611234443)) (lf 8117540287063797563540) (lf 3440987) (lf 1032216)))) (node (node (node (node (lf 1335429) (lf 9297933718055750565916) (lf 1335429) (lf 1335429)) (node (lf 855780147877691534) (lf 91268860657676) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804116066455) (lf 3309933)) (node (node (lf 900812293645844612) (lf 900806795349000222) (lf 900812293645844612) (lf 900812293645844612)) (lf 31339772813337) (lf 6376054815) (lf 819744752982736926)) (node (node (lf 954862087049461892) (lf 112161729380396) (lf 954862087049461892) (lf 954862087049461892)) (lf 1441187619047702584) (lf 1135041811574325428) (lf 918839888039215168)) (node (node (lf 29140078370853) (lf 1135007170112225334) (lf 29140078370853) (lf 29140078370853)) (lf 12249052438445024641036) (lf 3375413) (lf 963864884028997656))) (node (node (node (lf 4630585349) (lf 9298023790048298139676) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 135249460641806) (lf 1482805) (lf 1482805)) (lf 53332287234073) (lf 3506557)) (node (node (lf 95118293049483) (lf 8264925063722461151272) (lf 95118293049483) (lf 95118293049483)) (lf 105565532881064) (lf 1892581) (lf 900812295390167080)) (node (node (lf 963870385950048390) (lf 7527136368864564609070) (lf 963870385950048390) (lf 963870385950048390)) (lf 46734412161093) (lf 139104597278908) (lf 13691805772)) (node (node (lf 6715398561535624495238) (lf 12885934144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5839167571) (lf 3506497) (lf 864791188308672536))) (node (node (node (lf 13221798021) (lf 963856090620674076) (lf 13221798021) (lf 13221798021)) (node (lf 134702859493557) (lf 101166076067876) (lf 134702859493557) (lf 134702859493557)) (lf 1810643) (lf 109962102112280)) (node (node (lf 96217938911367) (lf 8265060171711282511912) (lf 96217938911367) (lf 96217938911367)) (lf 8389107765) (lf 16443547813) (lf 954870334929666092)) (node (node (lf 1286173) (lf 1135002772065714222) (lf 1286173) (lf 1286173)) (lf 1035945575462789314) (lf 3408145) (lf 1335422)) (node (node (lf 101716168335525) (lf 13691240524) (lf 101716168335525) (lf 101716168335525)) (lf 119311307530389) (lf 3375445) (lf 13690830872))) (node (node (node (lf 10134610055) (lf 94568603549726) (lf 10134610055) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 135252279214136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101305037) (lf 810737553593761820)) (node (node (lf 945853788350218387) (lf 810742499382820908) (lf 945853788350218387) (lf 945853788350218387)) (lf 4362592287) (lf 7986913395) (lf 900818892459933748)) (node (node (lf 122606218043535) (lf 1008905281033994292) (lf 122606218043535) (lf 122606218043535)) (lf 110514274869385) (lf 3359007) (lf 10603446296)) (node (node (lf 1417261) (lf 81372987424776) (lf 1417261) (lf 1417261)) (lf 9003002018649834291348) (lf 3375457) (lf 6715326497336932417564)))) (node (node (node (node (lf 1335431) (lf 8264925057125391384604) (lf 1335431) (lf 1335431)) (node (lf 1433769) (lf 118756651761676) (lf 1433769) (lf 1433769)) (lf 9076770979996205891734) (lf 3539315)) (node (node (lf 1006739467) (lf 8265096195010743402526) (lf 1006739467) (lf 1006739467)) (lf 35737953542185) (lf 15101321375) (lf 963857187447791646)) (node (node (lf 30238650343447) (lf 117659287601196) (lf 30238650343447) (lf 30238650343447)) (lf 175926223011896) (lf 69826975031351) (lf 12885450816)) (node (node (lf 6641602578041397330052) (lf 7896125303430559924288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14832738501) (lf 3408183) (lf 864786790262095896))) (node (node (node (lf 2483200005) (lf 900805695837372444) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 107762072190996) (lf 64325255864341) (lf 64325255864341)) (lf 123709622509769) (lf 3408255)) (node (node (lf 112711552966797) (lf 8264952085320225423400) (lf 112711552966797) (lf 112711552966797)) (lf 1548467) (lf 1876131) (lf 1008898686447255592)) (node (node (lf 31337759301641) (lf 9298023799943902789678) (lf 31337759301641) (lf 31337759301641)) (lf 117111747322053) (lf 3219847) (lf 1135023665269669972)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 8929188018558074372242) (lf 3195205) (lf 12214255640))) (node (node (node (lf 2617319431) (lf 10470015004) (lf 2617319431) (lf 2617319431)) (node (lf 103915996881045) (lf 135250937036836) (lf 103915996881045) (lf 103915996881045)) (lf 1810525) (lf 116553870237720)) (node (node (lf 95668115988618) (lf 954855488435683368) (lf 95668115988618) (lf 95668115988618)) (lf 12953559221) (lf 2949192) (lf 13087637548)) (node (node (lf 1279072875734867980) (lf 819754096684089396) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1035945575395639430) (lf 3522833) (lf 774704900767711256)) (node (node (lf 101716168335497) (lf 14228111444) (lf 101716168335497) (lf 101716168335497)) (lf 121510599237781) (lf 3490133) (lf 14227767320))) (node (node (node (lf 13355901063) (lf 9297942726354516951070) (lf 13355901063) (lf 13355901063)) (node (lf 105015777091751) (lf 134153572876356) (lf 105015777091751) (lf 105015777091751)) (lf 16980353237) (lf 918841536836894748)) (node (node (lf 46732801155093) (lf 9297978762848117375020) (lf 46732801155093) (lf 46732801155093)) (lf 8523341879) (lf 68727329415253) (lf 918841538447507508)) (node (node (lf 122058542669966) (lf 7896071254737473241142) (lf 122058542669966) (lf 122058542669966)) (lf 13490495625) (lf 3490079) (lf 819747494782369816)) (node (node (lf 11068316684945203691532) (lf 101164197019656) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 103366625961301253300994070) (lf 3490145) (lf 8264852999531353325596))))) (node (node (node (node (node (lf 286727) (lf 8264898035527627112476) (lf 286727) (lf 286727)) (node (lf 1433647) (lf 135249057988616) (lf 1433647) (lf 1433647)) (lf 122610110881943) (lf 3260771)) (node (node (lf 4899020807) (lf 8264961087021922041886) (lf 4899020807) (lf 4899020807)) (node (lf 9076653869361651925142) (lf 1622086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 10940022812)) (node (node (lf 99516339626117) (lf 105564659515436) (lf 99516339626117) (lf 99516339626117)) (lf 12953575599) (lf 139104664461493) (lf 13087703092)) (node (node (lf 352291) (lf 112162400469046) (lf 352291) (lf 352291)) (lf 15772262603) (lf 3309861) (lf 92367432777752))) (node (node (node (lf 1335443) (lf 8264961085922410414108) (lf 1335443) (lf 1335443)) (node (lf 1581225) (lf 90169483231246) (lf 1581225) (lf 1581225)) (lf 48934106603545) (lf 3449251)) (node (node (lf 13624270987) (lf 963857190132301854) (lf 13624270987) (lf 13624270987)) (lf 106115288719541) (lf 193520556818524) (lf 89620801896478)) (node (node (lf 100615985488019) (lf 11543756844) (lf 100615985488019) (lf 100615985488019)) (lf 581699) (lf 135805928128694) (lf 13423108168)) (node (node (lf 1368103) (lf 9298113881832055013440) (lf 1368103) (lf 1368103)) (lf 581647) (lf 3391803) (lf 95665967710232))) (node (node (node (lf 11074084997) (lf 9298077833243826683932) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593222676) (lf 1212436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 123159866687688) (lf 94568939094040)) (node (node (lf 918828892453707908) (lf 100066832859176) (lf 918828892453707908) (lf 918828892453707908)) (lf 1548349) (lf 1990891) (lf 810742501865848876)) (node (node (lf 48932092846101) (lf 9298113871936450363438) (lf 48932092846101) (lf 48932092846101)) (lf 8412634141899923931268) (lf 3482023) (lf 15033720928)) (node (node (lf 3825541159) (lf 9298113888429124780108) (lf 3825541159) (lf 3825541159)) (lf 64327135043605) (lf 3293511) (lf 12885426200))) (node (node (node (lf 2617434119) (lf 92369580261406) (lf 2617434119) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 118758396592166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241820749) (lf 1597464)) (node (node (lf 18253725704) (lf 11275321384) (lf 18253725704) (lf 18253725704)) (lf 16980091061) (lf 15772237994) (lf 1008901984982138926)) (node (node (lf 120958896808076) (lf 112162266251316) (lf 120958896808076) (lf 120958896808076)) (lf 4899528713) (lf 3424537) (lf 963856087935844376)) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 121510330671253) (lf 3178841) (lf 15033171992)))) (node (node (node (node (lf 1106053) (lf 7084324429206577840156) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 7231790286609372577804) (lf 11745452175) (lf 11745452175)) (lf 118211661586583) (lf 3342697)) (node (node (lf 79791760605869319544422404) (lf 8265006123018195828766) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515577) (lf 135256305746036) (lf 1515577) (lf 1515577)) (lf 6510338079) (lf 774708756708950046)) (node (node (lf 810733704834072708) (lf 109962706092076) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819226783) (lf 1135041812513849524) (lf 12214362166)) (node (node (lf 1400995) (lf 1008906380545622070) (lf 1400995) (lf 1400995)) (lf 42336231399437) (lf 3391789) (lf 864785690750451736))) (node (node (node (lf 872488965) (lf 7822284264148849655836) (lf 872488965) (lf 872488965)) (node (lf 92487031301390908245950482) (lf 108861181181966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53332287332425) (lf 3391869)) (node (node (lf 5167620109) (lf 1134993975972691998) (lf 5167620109) (lf 5167620109)) (lf 864792845495992488) (lf 15101305049) (lf 810740302842593320)) (node (node (lf 118209782210711) (lf 8264961095818015064110) (lf 118209782210711) (lf 118209782210711)) (lf 1630403) (lf 16980541628) (lf 1135017065582231619)) (node (node (lf 100617059377319) (lf 123158187999296) (lf 100617059377319) (lf 100617059377319)) (lf 1843405) (lf 3408193) (lf 1008905279020367896))) (node (node (node (lf 13221601413) (lf 9298113862040845713436) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 118757322850326) (lf 134702322573461) (lf 134702322573461)) (lf 778323) (lf 100066497314840)) (node (node (lf 385039) (lf 105564391079976) (lf 385039) (lf 385039)) (lf 8389140541) (lf 1990819) (lf 918828892922937388)) (node (node (lf 10330573028832560988180) (lf 1008901982499110958) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12027664485213765386246) (lf 3211529) (lf 16912769148)) (node (node (lf 2751766537) (lf 123158993305676) (lf 2751766537) (lf 2751766537)) (lf 102762974708232082422267924) (lf 3457357) (lf 954875276826345496))) (node (node (node (lf 10134560903) (lf 7084324430306089467934) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 108863999754296) (lf 31339772796967) (lf 31339772796967)) (lf 6241755165) (lf 774708756574732316)) (node (node (lf 14161191059) (lf 95669054717996) (lf 14161191059) (lf 14161191059)) (lf 1564735) (lf 1040431) (lf 819754099167117364)) (node (node (lf 1288081174635470870) (lf 963869284760207412) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 12101460469257547055112) (lf 3440925) (lf 85770362912792)) (node (node (lf 11745452171) (lf 76974940848136) (lf 11745452171) (lf 11745452171)) (lf 9003002018649834406036) (lf 3473755) (lf 138546921832472)))) (node (node (node (node (lf 1597573) (lf 774704906270769180) (lf 1597573) (lf 1597573)) (node (lf 12953444525) (lf 101164465455116) (lf 12953444525) (lf 12953444525)) (lf 9076798002144061571270) (lf 3162479)) (node (node (lf 900812293645844612) (lf 7822338308443889827870) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737953558569) (lf 778271) (lf 864780749256523806)) (node (node (lf 954862087519248516) (lf 116559775957036) (lf 954862087519248516) (lf 954862087519248516)) (lf 1441187619047702584) (lf 2023543) (lf 1008911880586788928)) (node (node (lf 10773096719422698307588) (lf 8265042170506912530496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13758980293) (lf 3391797) (lf 11543085080))) (node (node (node (lf 1409392645) (lf 864776898818342940) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412517) (lf 1163278) (lf 64324987412517) (lf 64324987412517)) (lf 12691760790363645214744) (lf 3539325)) (node (node (lf 112710479093899) (lf 783718702595293224) (lf 112710479093899) (lf 112710479093899)) (lf 516157) (lf 1925349) (lf 900812289283219496)) (node (node (lf 13745439023113) (lf 7822284274044454305838) (lf 13745439023113) (lf 13745439023113)) (lf 11953832472922519257092) (lf 1720444884563509310) (lf 14228414548)) (node (node (lf 8486285992611741450374) (lf 112163608428616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7718215763) (lf 3522881) (lf 900819985864507416))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 108862657576996) (lf 101716973625493) (lf 101716973625493)) (lf 1827027) (lf 112161125400600)) (node (node (lf 783713206178758790) (lf 112161460944936) (lf 783713206178758790) (lf 783713206178758790)) (lf 4094009373) (lf 15369543845) (lf 1008900885470511148)) (node (node (lf 1279055281468375052) (lf 7084369478396991160372) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 963880284776317062) (lf 3440913) (lf 1032259)) (node (node (lf 92919941079177) (lf 117661971955796) (lf 92919941079177) (lf 92919941079177)) (lf 134704470319301) (lf 3391829) (lf 1135019264605519896))) (node (node (node (lf 11208351879) (lf 9297933719155262193694) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 1507384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980386013) (lf 878300893853155356)) (node (node (lf 1220629) (lf 7084369473998944649260) (lf 1220629) (lf 1220629)) (lf 8523358271) (lf 13651122103080490516530) (lf 900818886352986164)) (node (node (lf 104464276177038) (lf 12080627764) (lf 104464276177038) (lf 104464276177038)) (lf 14564270279) (lf 3408159) (lf 86869874556952)) (node (node (lf 24741897609229) (lf 82472499068936) (lf 24741897609229) (lf 24741897609229)) (lf 1761367) (lf 3408225) (lf 7084261378811794538524)))) (node (node (node (node (lf 1597575) (lf 95667980976156) (lf 1597575) (lf 1597575)) (node (lf 1581231) (lf 134149814779916) (lf 1581231) (lf 1581231)) (lf 9076798002144061472918) (lf 3277173)) (node (node (lf 9597722763) (lf 116558836432926) (lf 9597722763) (lf 9597722763)) (lf 35737953542169) (lf 14967038111) (lf 10940039198)) (node (node (lf 47830836387863) (lf 963864886713696300) (lf 47830836387863) (lf 47830836387863)) (lf 12953575609) (lf 1684411689229533238) (lf 13087801408)) (node (node (lf 8412526040113757855906) (lf 8265060184905422045248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13758931085) (lf 3424567) (lf 918829986595848216))) (node (node (node (lf 4630683653) (lf 7822338307344378200092) (lf 4630683653) (lf 4630683653)) (node (lf 64325524299813) (lf 108861583835156) (lf 64325524299813) (lf 64325524299813)) (lf 123709622493385) (lf 3506559)) (node (node (lf 774704907278172292) (lf 98967321215016) (lf 774704907278172292) (lf 774704907278172292)) (lf 1564851) (lf 1925351) (lf 1008913530189774888)) (node (node (lf 48929945346057) (lf 864786794422992942) (lf 48929945346057) (lf 48929945346057)) (lf 125908377247941) (lf 3260675) (lf 1135023662652096579)) (node (node (lf 31338833174565) (lf 138551887888456) (lf 31338833174565) (lf 31338833174565)) (lf 1744981) (lf 3293509) (lf 1135007169977434136))) (node (node (node (lf 4764803079) (lf 1134992876461064220) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460757) (lf 1343524) (lf 134702859460757) (lf 134702859460757)) (lf 6510321749) (lf 123158389325848)) (node (node (lf 95668115988614) (lf 117659019165736) (lf 95668115988614) (lf 95668115988614)) (lf 12953559197) (lf 2949160) (lf 94568939765804)) (node (node (lf 103914386137229) (lf 8265006135112823734324) (lf 103914386137229) (lf 103914386137229)) (lf 1646665) (lf 3277077) (lf 783712100156669976)) (node (node (lf 12416524453) (lf 1135023662786642004) (lf 12416524453) (lf 12416524453)) (lf 134704738771141) (lf 3408215) (lf 1135023662652096536))) (node (node (node (lf 13356032135) (lf 783713205037154334) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 135253084520516) (lf 101717107859607) (lf 101717107859607)) (lf 14832803997) (lf 954852741669879836)) (node (node (lf 46732801187861) (lf 819749698637578284) (lf 46732801187861) (lf 46732801187861)) (lf 4228243487) (lf 64329148440629) (lf 954862087988478004)) (node (node (lf 999903581552427150) (lf 8265006136212335362102) (lf 999903581552427150) (lf 999903581552427150)) (lf 119310502109321) (lf 3522847) (lf 864783491727163416)) (node (node (lf 11611234469) (lf 107761266884616) (lf 11611234469) (lf 11611234469)) (lf 103367511432038939215151126) (lf 3514795) (lf 86871887822876))))) (node (node (node (node (node (lf 548871) (lf 92369446043676) (lf 548871) (lf 548871)) (node (lf 25841409253391) (lf 1114120) (lf 25841409253391) (lf 25841409253391)) (lf 135804250415303) (lf 3178857)) (node (node (lf 2751668233) (lf 100066161770526) (lf 2751668233) (lf 2751668233)) (node (lf 9076626847213796245654) (lf 134154915053656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338135) (lf 10469531676)) (node (node (lf 117108525670533) (lf 9298023798844391161900) (lf 117108525670533) (lf 117108525670533)) (lf 12953575583) (lf 139104664330421) (lf 864791188308672547)) (node (node (lf 417827) (lf 116560447045686) (lf 417827) (lf 417827)) (lf 13758980235) (lf 3326245) (lf 783720896249823256))) (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 105564794618024) (lf 91268994875406) (lf 105564794618024) (lf 105564794618024)) (lf 53332287348809) (lf 3187075)) (node (node (lf 909820592747806859) (lf 123155906297886) (lf 909820592747806859) (lf 909820592747806859)) (lf 101717107974313) (lf 193520556818520) (lf 86869874860062)) (node (node (lf 118208171532435) (lf 1135001672554086444) (lf 118208171532435) (lf 118208171532435)) (lf 614467) (lf 135805122822326) (lf 13422362691)) (node (node (lf 30239724216359) (lf 954868682575216704) (lf 30239724216359) (lf 30239724216359)) (lf 1504253957554880526) (lf 3506491) (lf 819754091852234776))) (node (node (node (lf 13221568645) (lf 918820094346887196) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740197) (lf 91269531746326) (lf 101716973740197) (lf 101716973740197)) (lf 123159866671304) (lf 107213926793240)) (node (node (lf 1171471) (lf 7527136365566029725736) (lf 1171471) (lf 1171471)) (lf 4362575925) (lf 1925315) (lf 878300894926897196)) (node (node (lf 48932092846089) (lf 954858786970566702) (lf 48932092846089) (lf 48932092846089)) (lf 8412670170696942895236) (lf 3514795) (lf 15033172035)) (node (node (lf 2751782921) (lf 954875279644983372) (lf 2751782921) (lf 2751782921)) (lf 102762974726248130400632900) (lf 3408201) (lf 1135012667535654936))) (node (node (node (lf 4764917767) (lf 9297915704756752678942) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 135251071254566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8389369941) (lf 138546787147800)) (node (node (lf 18253709320) (lf 7084333445201925619756) (lf 18253709320) (lf 18253709320)) (lf 12684992669) (lf 8389238829) (lf 11678277678)) (node (node (lf 990895282651824268) (lf 918833288486420532) (lf 990895282651824268) (lf 990895282651824268)) (lf 5973286981) (lf 3473689) (lf 1008892084880637976)) (node (node (lf 3154485291) (lf 15033417824) (lf 3154485291) (lf 3154485291)) (lf 134704470204565) (lf 3359067) (lf 123153758814232)))) (node (node (node (node (lf 1138821) (lf 7895981168451274506268) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 7969660049559096819724) (lf 12819226791) (lf 12819226791)) (lf 135804116164759) (lf 3195245)) (node (node (lf 92368171745412) (lf 105563719991326) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737953558581) (lf 1998964) (lf 35737953558581) (lf 35737953558581)) (lf 778327) (lf 783715955963707422)) (node (node (lf 954848892909928580) (lf 7896125292435443646508) (lf 954848892909928580) (lf 954848892909928580)) (lf 1581121) (lf 1103514964915290292) (lf 13087719478)) (node (node (lf 1466531) (lf 138550679928886) (lf 1466531) (lf 1466531)) (lf 6241755205) (lf 3457325) (lf 918828887084204056))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 118756785979406) (lf 12282405043) (lf 12282405043)) (lf 53332287332377) (lf 3416479)) (node (node (lf 5167751181) (lf 8264916056523206393896) (lf 5167751181) (lf 5167751181)) (lf 105565532897460) (lf 123709958095064) (lf 819747502097350696)) (node (node (lf 819742003734659206) (lf 100067235512366) (lf 819742003734659206) (lf 819742003734659206)) (lf 1663171) (lf 139104597278908) (lf 954875276826345539)) (node (node (lf 100617059360903) (lf 9298167925027583557696) (lf 100617059360903) (lf 100617059360903)) (lf 1843401) (lf 3440961) (lf 12080021528))) (node (node (node (lf 11074183301) (lf 954848891365916700) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447589) (lf 135249997512726) (lf 103916265447589) (lf 103916265447589)) (lf 1558297154291384394) (lf 105564055535640)) (node (node (lf 3154370575) (lf 864783495888109608) (lf 3154370575) (lf 3154370575)) (lf 4094074925) (lf 8929278100447367282850) (lf 918841537910636588)) (node (node (lf 10330573028832560988168) (lf 138550143057966) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 127008023060679) (lf 3293449) (lf 16912449603)) (node (node (lf 3825541129) (lf 9298167931624653324364) (lf 3825541129) (lf 3825541129)) (lf 102762974726248130400518164) (lf 3359055) (lf 963882476215304216))) (node (node (node (lf 11208302727) (lf 7527046288075924013086) (lf 11208302727) (lf 11208302727)) (node (lf 31339772698647) (lf 118759604551736) (lf 31339772698647) (lf 31339772698647)) (lf 8389369885) (lf 878296495806578716)) (node (node (lf 12013723795) (lf 8264952087519248678956) (lf 12013723795) (lf 12013723795)) (lf 4362592311) (lf 24562876462) (lf 864790095440904244)) (node (node (lf 1288081174635470862) (lf 123157382692916) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 13490512069) (lf 3473693) (lf 783713199668314136)) (node (node (lf 15772016811) (lf 78074452492296) (lf 15772016811) (lf 15772016811)) (lf 9002984002601856041108) (lf 3539291) (lf 6198817663272125448220)))) (node (node (node (node (lf 1138823) (lf 7084333436405832597532) (lf 1138823) (lf 1138823)) (node (lf 1433773) (lf 107761535320076) (lf 1433773) (lf 1433773)) (lf 8191327264458147414166) (lf 3285391)) (node (node (lf 109962438189190) (lf 8265060166213724373022) (lf 109962438189190) (lf 109962438189190)) (lf 35737953558553) (lf 8523603999) (lf 900806791725080606)) (node (node (lf 1237015) (lf 9298113870836938735660) (lf 1237015) (lf 1237015)) (lf 175926223028284) (lf 69826975260759) (lf 1008913531800387648)) (node (node (lf 10773132748219717271556) (lf 109964048269376) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 13758980237) (lf 3424565) (lf 1135001672419213336))) (node (node (node (lf 2483134469) (lf 8265042150715703230492) (lf 2483134469) (lf 2483134469)) (node (lf 31339638464533) (lf 82473304375316) (lf 31339638464533) (lf 31339638464533)) (lf 123709622509781) (lf 3359103)) (node (node (lf 95118293049477) (lf 6715425583125804515368) (lf 95118293049477) (lf 95118293049477)) (lf 1414164371881738282) (lf 1990885) (lf 918826693899681832)) (node (node (lf 31337759301653) (lf 8265006131814288850990) (lf 31337759301653) (lf 31337759301653)) (lf 11953868501719538221060) (lf 3187075) (lf 14227767363)) (node (node (lf 8486322021408760414342) (lf 116561655005256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14430150867) (lf 3547567) (lf 918834384642424856))) (node (node (node (lf 1006706695) (lf 1008892086894460956) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 118758262374436) (lf 134702591025317) (lf 134702591025317)) (lf 1728715) (lf 112155286855704)) (node (node (lf 86871016292486) (lf 918826691416653864) (lf 86871016292486) (lf 86871016292486)) (lf 8389107757) (lf 16577781959) (lf 11544059948)) (node (node (lf 1279072873654419468) (lf 8264961099116549947444) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1035937878814244998) (lf 3457297) (lf 1597566)) (node (node (lf 12416524455) (lf 123159530176596) (lf 12416524455) (lf 12416524455)) (lf 117112149942421) (lf 3424597) (lf 112158642372632))) (node (node (node (lf 13355835527) (lf 774706005782396958) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 108864805060676) (lf 101717107957927) (lf 101717107957927)) (lf 15101304989) (lf 819744752848519196)) (node (node (lf 29139004497941) (lf 8264961094718503436332) (lf 29139004497941) (lf 29139004497941)) (lf 4228309039) (lf 16577896691) (lf 918833290969448500)) (node (node (lf 122056462221454) (lf 7527136373262611120182) (lf 122056462221454) (lf 122056462221454)) (lf 13490512009) (lf 3440927) (lf 783718697226534936)) (node (node (lf 3020251149) (lf 90169080578056) (lf 3020251149) (lf 3020251149)) (lf 48934106488855) (lf 3440993) (lf 7526983236581629083676)))) (node (node (node (node (lf 1204363) (lf 8264952078723155656732) (lf 1204363) (lf 1204363)) (node (lf 12953428137) (lf 135249326424076) (lf 12953428137) (lf 12953428137)) (lf 9076798001593970114710) (lf 3211639)) (node (node (lf 11476770955) (lf 9298113863140357341214) (lf 11476770955) (lf 11476770955)) (lf 31339638497305) (lf 1843297) (lf 10603749406)) (node (node (lf 47832447000599) (lf 123156845821996) (lf 47832447000599) (lf 47832447000599)) (lf 12953559225) (lf 135805189939383) (lf 1135014321366990912)) (node (node (lf 8412490009117514285188) (lf 112163071557696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 121509793800333) (lf 3178809) (lf 954858784151683096))) (node (node (node (lf 4630814725) (lf 7896125283639350624284) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 118757188632596) (lf 64324987297813) (lf 64324987297813)) (lf 1008925627905638600) (lf 1335363)) (node (node (lf 918820095354028164) (lf 7084369471799921393704) (lf 918820095354028164) (lf 918820095354028164)) (lf 1564843) (lf 1990887) (lf 11275624488)) (node (node (lf 48932092846103) (lf 109962840309806) (lf 48932092846103) (lf 48932092846103)) (lf 117111747289221) (lf 3350935) (lf 14362632278)) (node (node (lf 22542605918217) (lf 13422805064) (lf 22542605918217) (lf 22542605918217)) (lf 64327403610181) (lf 3342661) (lf 100064014286872))) (node (node (node (lf 1543626759) (lf 6420223629252828135454) (lf 1543626759) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 101166210285606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510321741) (lf 286744)) (node (node (lf 1006739465) (lf 123156577386536) (lf 1006739465) (lf 1006739465)) (lf 16980123837) (lf 24159780904) (lf 810743601377476654)) (node (node (lf 103364630315148) (lf 105565196386356) (lf 103364630315148) (lf 103364630315148)) (lf 48933166964805) (lf 3162391) (lf 819740897712504856)) (node (node (lf 11342749833) (lf 123159664394326) (lf 11342749833) (lf 11342749833)) (lf 119311307415701) (lf 3424599) (lf 116556688949272))) (node (node (node (lf 1122313) (lf 8264952079822667284510) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 1605700) (lf 135802102669463) (lf 135802102669463)) (lf 16980353229) (lf 954848888547205148)) (node (node (lf 83418980840614172431630340) (lf 7527136367765052981292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8523341871) (lf 68727329169461) (lf 1008905283517022260)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (lf 14564270217) (lf 3178789) (lf 900812289282998296)) (node (node (lf 12684992677) (lf 108860778528776) (lf 12684992677) (lf 12684992677)) (lf 119311441748167) (lf 3539297) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 286739) (lf 756690507761254428) (lf 286739) (lf 286739)) (node (lf 3154436111) (lf 78074720927756) (lf 3154436111) (lf 3154436111)) (lf 119311441649815) (lf 3211625)) (node (node (lf 4899151881) (lf 7822284265248361283614) (lf 4899151881) (lf 4899151881)) (node (lf 9076653869361651826838) (lf 135254426697816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794719) (lf 13087506460)) (node (node (lf 117110136348821) (lf 864785694911365164) (lf 117110136348821) (lf 117110136348821)) (lf 12819292335) (lf 1135041812513980628) (lf 864791194952532022)) (node (node (lf 1351843) (lf 954863185017077814) (lf 1351843) (lf 1351843)) (lf 1053954476615417994) (lf 3162407) (lf 810742494416699416))) (node (node (node (lf 7158066364012550996100) (lf 819740902544556060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 101164599672846) (lf 3691421747) (lf 3691421747)) (lf 53332287348761) (lf 3219847)) (node (node (lf 1155085) (lf 138549069316126) (lf 1155085) (lf 1155085)) (lf 106115288719529) (lf 193520556802136) (lf 774711505823563816)) (node (node (lf 100615985488007) (lf 8264952088618760306734) (lf 100615985488007) (lf 100615985488007)) (lf 680003) (lf 2072701) (lf 13423370312)) (node (node (lf 10846892702916925472774) (lf 117660629778496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 15101173961) (lf 3350935) (lf 864790088797028376))) (node (node (node (lf 10000375941) (lf 8265096193911231774748) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740181) (lf 101165136543766) (lf 101716973740181) (lf 101716973740181)) (lf 778333) (lf 98966985670680)) (node (node (lf 3154370575) (lf 7822284270745919422504) (lf 3154370575) (lf 3154370575)) (lf 4362575917) (lf 1925283) (lf 819749701120606252)) (node (node (lf 10330428896601853558792) (lf 117659421818926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8412670172895966150788) (lf 3547567) (lf 15033983072)) (node (node (lf 31338833158153) (lf 117661435084876) (lf 31338833158153) (lf 31338833158153)) (lf 102762089264516544363790356) (lf 3457353) (lf 105561572507672))) (node (node (node (lf 4765048839) (lf 6420241643651337650206) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 1359910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6241820701) (lf 734173611149213724)) (node (node (lf 1543675923) (lf 7822203208151649861676) (lf 1543675923) (lf 1543675923)) (lf 16980091053) (lf 24428642380) (lf 13087653934)) (node (node (lf 1302559) (lf 8265096207105371308084) (lf 1302559) (lf 1302559)) (lf 4899512329) (lf 3375389) (lf 10469212184)) (node (node (lf 11745468587) (lf 16912466044) (lf 11745468587) (lf 11745468587)) (lf 9003002018649834406084) (lf 3391835) (lf 16912449560)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 11745419407) (lf 90169349013516) (lf 11745419407) (lf 11745419407)) (lf 135804653068439) (lf 3244397)) (node (node (lf 109960357789828) (lf 109961766567966) (lf 109960357789828) (lf 109960357789828)) (lf 31339772813353) (lf 8523604055) (lf 810737553727979550)) (node (node (lf 954862087519248530) (lf 8265060173910305767468) (lf 954862087519248530) (lf 954862087519248530)) (lf 1441187619047702584) (lf 9298262528114529304756) (lf 100066497904694)) (node (node (lf 1351717) (lf 12214845494) (lf 1351717) (lf 1351717)) (lf 5167947789) (lf 3277107) (lf 954857684640038936))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 134149948997646) (lf 12148170899) (lf 12148170899)) (lf 48933972287513) (lf 3441021)) (node (node (lf 42334217805837) (lf 94569274638376) (lf 42334217805837) (lf 42334217805837)) (lf 105565532897448) (lf 194621209067554) (lf 864783498371137576)) (node (node (lf 963857191810515078) (lf 819750798149206062) (lf 963857191810515078) (lf 963857191810515078)) (lf 1728707) (lf 16980345020) (lf 13690830915)) (node (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 15034056904) (lf 3473729) (lf 98964502642712))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447573) (lf 91270471270436) (lf 103916265447573) (lf 103916265447573)) (lf 1827037) (lf 107215269134360)) (node (node (lf 96217938911371) (lf 109962437656616) (lf 96217938911371) (lf 96217938911371)) (lf 4094074909) (lf 16443547845) (lf 954857689941966892)) (node (node (lf 10330573028832560971784) (lf 11677974574) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 118210990497927) (lf 3326217) (lf 16913031292)) (node (node (lf 11342766245) (lf 138552156323916) (lf 11342766245) (lf 11342766245)) (lf 119311307530437) (lf 3457359) (lf 1008918473160097816))) (node (node (node (lf 13355786375) (lf 8264916051025648255006) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 134152767569976) (lf 65424767508503) (lf 65424767508503)) (lf 15101305045) (lf 783715955829489692)) (node (node (lf 14161207443) (lf 98967589650476) (lf 14161207443) (lf 14161207443)) (lf 4362592303) (lf 1990771) (lf 878307492533633076)) (node (node (lf 105014031999119) (lf 9298167918430513791028) (lf 105014031999119) (lf 105014031999119)) (lf 119310502125765) (lf 3490077) (lf 963857187447488536)) (node (node (lf 8633859947400709554314) (lf 81372987424776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9003002017000365523092) (lf 3318163) (lf 6346391615862070296604)))) (node (node (node (node (lf 1204359) (lf 7822203199355556839452) (lf 1204359) (lf 1204359)) (node (lf 12953444521) (lf 108861046964236) (lf 12953444521) (lf 12953444521)) (lf 9076798002144061571222) (lf 3482023)) (node (node (lf 109962438189188) (lf 112160789856286) (lf 109962438189188) (lf 109962438189188)) (lf 31339772715033) (lf 15101321431) (lf 918823944785068062)) (node (node (lf 17044108140563) (lf 954857687458938924) (lf 17044108140563) (lf 17044108140563)) (lf 175926223028280) (lf 69826975260727) (lf 12886237248)) (node (node (lf 99517413531813) (lf 900825487046672448) (lf 99517413531813) (lf 99517413531813)) (lf 112713566560397) (lf 3359031) (lf 94566456066072))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 101165002326036) (lf 64325255864357) (lf 64325255864357)) (lf 119311441764553) (lf 3383707)) (node (node (lf 112710479093893) (lf 7084360464600666636328) (lf 112710479093893) (lf 112710479093893)) (lf 1564861) (lf 1876163) (lf 963862690173468712)) (node (node (lf 48929945346069) (lf 105564793733166) (lf 48929945346069) (lf 48929945346069)) (lf 11953868503918561476612) (lf 3195139) (lf 14228676692)) (node (node (lf 8486322024707295297670) (lf 117661166649416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14430134419) (lf 3178821) (lf 1008906378532012056))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025301) (lf 134151425392676) (lf 134702591025301) (lf 134702591025301)) (lf 122060556353738) (lf 116559171977240)) (node (node (lf 95667109314694) (lf 9298113868637915480104) (lf 95667109314694) (lf 95667109314694)) (lf 8389107741) (lf 15503777959) (lf 11543273516)) (node (node (lf 1279072875734867988) (lf 100067638165556) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 8486466154191170060422) (lf 3490065) (lf 138549404876924)) (node (node (lf 11342766217) (lf 138552693194836) (lf 11342766217) (lf 11342766217)) (lf 121510599237829) (lf 3473749) (lf 1008922871206674456))) (node (node (node (lf 11208417415) (lf 95668115193886) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 118760409858116) (lf 101717107957911) (lf 101717107957911)) (lf 14832804045) (lf 918823944650850332)) (node (node (lf 46731190542357) (lf 100067101294636) (lf 46731190542357) (lf 46731190542357)) (lf 4228309023) (lf 2007157) (lf 918833285130903604)) (node (node (lf 122058542669974) (lf 7822284278442500816950) (lf 122058542669974) (lf 122058542669974)) (lf 14564270277) (lf 3473695) (lf 810740295393411096)) (node (node (lf 3020201997) (lf 91268592222216) (lf 3020201997) (lf 3020201997)) (lf 65426781003799) (lf 3473761) (lf 7822131141761518780444)))) (node (node (node (node (lf 1335435) (lf 98966515908636) (lf 1335435) (lf 1335435)) (node (lf 1417385) (lf 1146892) (lf 1417385) (lf 1417385)) (lf 1777753) (lf 3252619)) (node (node (lf 13624254603) (lf 954849990877544478) (lf 13624254603) (lf 13624254603)) (lf 35737953443865) (lf 1585320401457348696) (lf 13087522846)) (node (node (lf 47832447049751) (lf 1008900882987483180) (lf 47832447049751) (lf 47832447049751)) (lf 106115624304824) (lf 135805928259798) (lf 105564056043584)) (node (node (lf 8412526037914533249156) (lf 7896161332227578953792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 990904631520952460) (lf 3211577) (lf 1008901980485435416))) (node (node (node (lf 9463472261) (lf 8265060165114212745244) (lf 9463472261) (lf 9463472261)) (node (lf 93089501971846011145191444) (lf 134150351650836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 123159866687700) (lf 89620666875928)) (node (node (lf 918828891447050372) (lf 7527091329569755938856) (lf 918828891447050372) (lf 918828891447050372)) (lf 1466539) (lf 1892547) (lf 92369916510248)) (node (node (lf 31337759285257) (lf 112161863598126) (lf 31337759285257) (lf 31337759285257)) (lf 8412670172896167502018) (lf 3416479) (lf 14362001475)) (node (node (lf 2751782949) (lf 1135017065716875336) (lf 2751782949) (lf 2751782949)) (lf 48933972254741) (lf 3162439) (lf 954868679756480536))) (node (node (node (lf 2617368583) (lf 7084306415907579953182) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759972) (lf 107763280150566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389402717) (lf 1335320)) (node (node (lf 149534520999944) (lf 1008898683964227624) (lf 149534520999944) (lf 149534520999944)) (lf 12685058221) (lf 24159780904) (lf 819750800632234030)) (node (node (lf 120956816359564) (lf 8265042163909842763828) (lf 120956816359564) (lf 120956816359564)) (lf 4899528773) (lf 3211543) (lf 864776894657298456)) (node (node (lf 12416524425) (lf 138552827412566) (lf 12416524425) (lf 12416524425)) (lf 134704738771093) (lf 3490135) (lf 14362001432))) (node (node (node (lf 1677795335) (lf 98966650126366) (lf 1677795335) (lf 1677795335)) (node (lf 7010591510958326464662) (lf 118760544075846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738461) (lf 963856087936163868)) (node (node (lf 99516339626131) (lf 7896071249239915102252) (lf 99516339626131) (lf 99516339626131)) (lf 8523341855) (lf 1675403390463148084) (lf 12080930868)) (node (node (lf 303139) (lf 8265042165009354391606) (lf 303139) (lf 303139)) (lf 972888033719779464) (lf 3195173) (lf 1008898681950502936)) (node (node (lf 11611185293) (lf 118756383326216) (lf 11611185293) (lf 11611185293)) (lf 119311441748119) (lf 3162467) (lf 711654511487467548))))))
set_option maxRecDepth 524288 in
private def p18433 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27c22b442b8c16153a1e8c3d108ad1046195807908220d5a090c42b0fb1001e28d861d0c42189c2d386010ac212bc00381208c1b189c3064b3b8082024a59cc3db0881168631b85a10569189616f82648bc7010404744338b7e18942f1843287e3062456b43ed87da11441f8434586520d1259bc47b02bd1576312855c84db09b40d44247849e091c1604b3581ce04821cec20301ad0e5e1ce839708ad2cce3138601095d2cc60c481b4965f0c8401883348b7307b4160454b8a9616e2596c18103512bf60ef80948b3b182426f435184da08e42ce83508bdf09b41a885c395fa137a229c2570221100e2e1845309b10ffe20183ff08ad114e2f7860888370c841de833488331064229841a95c301ec5704b2b876a105a594c3bf06692bee26783db15f52aae1948aaa8a9b137c02d860901160a1e2f7854c850b0a1415d828694c305fc530435183020d42593c00f001604b21aac00b025d0d4603181a885730cac1a8426780ea0d52131c2670572098a56bc07b15ad10162028350964b00fc0468015017d2c8e5918a37028229b2591c13f028a28f2590c299162d2c7e58f81cb039a294258fc9f9039227d258ec9ef140208f44fa4b1b830e01240cc4b1985e2122c29c428f853a0a3c14c87b0962f1eb414f895c8a2303a4085450b8a2212d42854b15803a02cc558458d8c2e1632589c15f01d22ac20d0c4d303410f561ea845689eb13d42844b11856e2c3e24c8178961b0c1c13f4b0b81d204ba305c5a70c1514d60bf80350a692c260748110960f041c1304b058136035a292c09b01a5148e04d80be897b148c25e852496030404580459b8c46166a581c329099e0d1c23d83e502c12c0623d816083d3062c0f4802695ff0064266461b8c2a186a1dcc22d058103be07783ff077115fe2bf854b8c4e152a57ecaa90c0915262df86250a91175631185d495f70ca41bd8045068918ae15a85a90c6e1682188c2ef062114fe315853f15f317cc250433386420cca505c035007a282a57bc6250b7d064e0bf819295d301ac0474a61846a00e40ca4a4586ca137a2cec2a10b0e18942ce47b38a0a14b2061c0e902190306060800d018514e629c84a08f070bdc08c816a8eeb0bec066c0cd02d917fe1778ae88ac70b2c22f84850a7b128c29cc3150a6f17e42fd85b086b30fec089c5410ae9043e23e852e812f043c0078112812b025c0058094836f013c1a040db801214e429b4083813e0e5405f40818c6a17c2002c6230ac5000e02c805b00aa020c03f8081000a28ac530820f00061dd427587828007000c00085fe800b015c02c805500a60cac0028a21148a083c26b80db06b206dc24d8353861205da002c32b000a020403f808300b201540298af915ee289429e80db14be0db41a9812b0f652bde02984d715ee06dc26b832b01b604ac1ac4af98102020c02c805514ce083c26b805315ef2b9c1b6853d14510f861ef843e87a70f4c1f0845695eb08b41404af3809e0442574c2cb0629167e3bb859e959f1894302431986322104056880e8c2703a4098400580ae016402a805304d2184c0028a21148a083c0db461384d20204041805900b601540298003000228ac530820f031206c42ffc1cf14a6137c30385390afe14d60fb8192800b0204041805900aa014c1958535144a001406d80d702e20034051853d14be0db457383530962102c1a1839908ad001629a805900a601540408083040614f4574836d15ce13540028a648a7b0e3c567453580a609a40db84d700b2015429a8ae906da2b9a29ac26900a6062426b81b5036e02040418055041e073c29e8a228a2f137c3bb860689db134c0288342800b001400184df0c0a14d42ff8613095e145c27645bb8bde16ea3bbc6270afd161614687768a7b000c0008acf09be02b43058193041b14f42c24209841a08241604af1800a000426f8acb06692bbe05180d495db0cac1a94ae786560d52570c32b15cd15c6570857095d70e942a1857695d328a41078a5e95cf135c1aa4ae581d204b2571c47515292b8631b85f095bf0414080802695bb11dc1f44adb86560d620dbc18909ae06da30fc3b507dd173631b85cc8ab718542ad460f8c3e183a56cc6270b712b5e26b81b48b9f155c2f945438a86173a2c5c62d0b15177e2fd85de8a8315042ee4ad588fe2b4e16d8162952f11fc54b4ad18b2a188c2b54ac989022b22567c00500020ccc566c4df159716e4313860695930ba40b14a91952218c215fc289057e0842563c0b702c52b160c5818d05812b0e1738530958306fc52c4aaf85da2aba2b4c5ab0aaf18b42b445458b6203842a28556957f03440bc4abd84822aee2d585938c5a164a55cc32d065e115a55bc0f309ee0faa0f3c22d03ce0b7c1604ab588da055a559caa30b552ac60b1815f05c20442557c22704e52ab623685289557133c1a24aa98c4a161a06cc0d9002a036a2d9c3110a8f151c2d94aa781d2009a552c3b507d52a8e316862a95430bc418a816d153f16a454ec6370ae115e631d85fb0af118d631b8634953712bc30286250bfd2a6631a86370b512a5e05c8a9585ca058a549c2c9062a02a42d88159152315142b745518152056407085690c5a154218cc0a90156244218bc48709450ace18c82b3062d129e23082c902ad129624582f102d5111e253844709492a3e14a82ed062d) (ReplayFast.packedGroup 6 0x2dd426a4bf588ca03dc16b815697e706ac5864b69891e2da25f8c2c7061d2fbe24a8a9d0c6a05ac137853297c711ac5f14bed89121282553c48508c212821acc35902d502660b68aa701c5002604c803300112fae248811b02d52fa6213844681031284040853297cf11b40ac4be588fe058a5f1c0ab02b12f86018854d09be00c4303860515b22bdc19a842317952f7e017854c87b301641ec459995b21ddc2cc4bdd807a0cd25edc1c303512f6611e819497af170c0d34aff80362bfa12ac4d104a92f5633780a90d8115fe2bf8a60979b133c5e6450d87b614325e9c27b03612f4624a816c81fb2a7c1894009801203f25e6c37717992f3e1f98bca979b0f6c19f4bcb80b60d2a5e4c1c1028a022a5e3c5350b060a1c0014bc589162e6a59ac3f304d2015c0998b3497870bc418944db8eee181c26d47b388f20b8c3d94b4d89ae01ec5a64bc1815e05625dfc47b0146115a5dec46116e12eee5648047172104a60928129004d2ee624484610a752ede1da843707d1140e280850309992ed604280e497670c2424d812b02ed2ec62308b96975f0c240938172975b11845cb8bab8b9e12825d4c487174f11845cb8ba58b9e128a5d1c0c902da15c42234ba1888e03845cfc5590bf92e7605b8164973705b45ccc57109412e5e16980a902b12a6e54d84dc972b0ba42964b938762108c1e44b8b89022e2a5c8c48105d205825c7c2e9021d2a6654c8532970f0b74297462f970e18ba5bac0f316e92b9613d807715c92e3616c831e96cb11bc5b24b8b85d214ba5c4c3df08812e1e2ea83c8970b06b45864b8385e614ca5c0c2d109fa14a22efc5df07f52dfe1738b7a96fb08b4130459b8b3615d25bdc4730a5d2de6240852e96ef065c12f4415876a10525bac4f704c12dce079826296e303d40ab4b6f876a0f9a5b6c10702c12dae23a861896d314642994b67844e16825b2c49716c918ee31d839096cb10d4256463b8b9615b22efc5df0c75066e268819a96c70e1c22b4199809a0662141c1150a260a0a2a1c54307492d8623a8ad28367066c0cc84b1001606ca5afc47502c52d7603c8aec96b702b40638b5982da2b3e0708aa78aaa15da126c383046e0932305c071154d18062868507045a182a001c0030115152e01686010a962b3a5abc23103292d562d483148b3f134c2cf4b53893605e25a6c4d300a22d325a8c04b06812d3e016813f0a990d1e2698051068d180e018808a84ab076c12a819e8b3f01441a2440187260e641fec40107fa115a2cec2870b390e16027838489c7012c301425384a6067a1c1c23703290a861c184e284f308b4141424d8b3e0a820dac24d036a12c40cf819d048a07ec10482c104f206c2126c1fd049a0662313c1fb0581024e0368092873b2b34199426d80d2026c1ce403b807608d40ca406380c609b22decb3f0c0d083601e8627046a16f41068194969b2cc40d9819f03ce06725a5c1ff033910ce09b83f580ca0fd421940db81ce026401980da969301ac04640db8646036c0324b47808606625a0c51714c12cfe3bb8194967b0b842eec47f02c1166601e8335032a0eec59e43d9838a069a139c2b50b3209ca1cec06715520e740d343d187b20f42032c0650bb92ca6250853b0be52c860f684cc8c6f2bdc31b4ac79596136255fc3bb087d2abe2ab84a684ef09dc09845bf80c616fa555c03f011918de30284dc8c5b04741a5462380da2cfa30cc2db02c1185e184817281e308bc078455b893205d21c2c3e5155502961c280a4857f0c1c15f415f88ea057a004c55b0011185626b8356836b07540da454d86c615322a8c2d30aa117be0e185ee8c070ca45a045fb807e2ca22fcc36109bd17b61868b208bd711fc563419582fe065219bc321066d17a61468aae86970c8c1a541a78302069a2dac30b157d16961b285a48af716d42bd45598b6a15622f3c5fb0bf117662fd85d88b97185c2e545c78c2e171a2aac6170aa9165631185948a7718b429d42b58c5a0ad22e4c62d0b91163e31b858e8b2f18dc2cb422b8c2a08aa279c61909e512be30184ae889b17b422645e58bd211322d1c5eb0899163e2f2844c8a77179c22642b58b460ad2115c58f0455002629d8008968b019c59642678656099a0d0c187034103be19780ee941700e45054aad89261dd2530c1c914c106de19481b683df062c0f741b3831206ca1c3c32d070d067e0c3819e8337061c0cd419d830e06720d8c18903610d061948340868f0ca41a3435786560d5a0ccc1870331135616b8aac86870ca41a1433f86520cfa208c4d5082113b619484ec968711f45614b4187360d0a59fc1d7012117061b285c0835306042e181a888a703a42294acf86ca189a2d2c03b0c4d161e2c38acf09bd079e18381e68adf15bc15a85fb0b492cf611881108b7f070c136441388a2104a2c3c1810646161c2df81a9069609a41f981309653077c04645c180762914565862686a3070c1a845a7889a169c1fd4275811a003406b40db81b617020dac189036a06cc13a8208962b11fc58a440589aa101256bc5f30ba718b42e9462786422ca22b0c1d50ac110ae02c84df08561802310c569061d177619185dc87c7083c58243d587c60f5219ac321066909b60c0826c8c170b8c160456183121582300c02d0282022a2eec3f50695169e2ee86230bd1158613d8ad68a9f)) (q (ReplayFast.packedGroup 6 0x144c15f4ad195a2054a609c0d9140d2fc61848c728adf15bc0a94bef8b522fc211cc2d704712ad61768bf08473155c5518ab5047213525e8c2cf08ce03ec0ab4add8082042a48fc55702ad2346007801701191f9600f801101791f3e197832907cd1aee1718c6d063d00fe01f8b8b0f9e314435d47cf98a200fc06087c185c6043a3dbc98913ca1c5628c89dc8d77322450f465b8b16314c05f458b802a002c05f41e3892a0bfc0b5418f85fe2fba093c2ff17a100fe4f18c4b192a063c0938c9918a20a945d98c71051600fc1708c0d03c610fc5028a8909ca31341d48c92807f00fc61482b2807f32144168a05015200fc50f420b867a042456e41e38616078a104c477073e11541f7412793c6312c3db822d031e049c1858c5118e2162c17082090432315c56284e50416196c4fc8c93010a1aec5c9465b98a2313c14f8b9311a1082662587b7045a063c2c58c71024e325427282088b1731c46258c950b161f0410c865b0e270a7c539465b85aa279461388028b1731c464a8c4b105a02a4605856d0aaa086464280e48417196c5c987ce84131c543898b931335078e62b80d100d605ca0c7c9e3192a32640c789e5114a312c183822d03c60b84160820b019228ca0f1cc51054a312c183822d092a0bfc0f18c9b0f822a7431a816b17ee045428982890412093c5218133026e2814544837d0129078e6098900831f32546258c99060e08b462889e50fca0b8448f886f11160b5463d84e50b56162c55182c103c6063a48fc9e505c2312c183822d0412319a3f2c91f10de222c61b82d50fc9247e48f828319370b542b385a9181631ec416491f9202247c16582f1062a0a0c2d44c99992a1edc6258c9784320aba626cc4d0fc51f962b48c7a8f830b543e087650fca309e6138c7a986330c44d547b7989608643db4c4986262a7c62447b7992a1edc5394c958436312a649c8d1010a1f3a052c1eb01660292648c2ed061d2dce27b8b7298f3031463c4575800a15d22cdc437076a0ce456e4127824e2e12138c59b04e1134612e84d10339323e1da843708ee0ce41f34c8d824e048c0134c8b8016035a636cc6d1729322648e80a910a5321e01784db032932163e08085119100fe555803f002a02ea548c47f05c22a42641c2c7062930962ba800502952e4e60682e108fe17ac58a8c251809226627b80f31725063e60682e111322254232847f0a52058c27b80a7031d0a0e24a82ff153a18d414144d184ba134413045598ab20392640c3090501303e1168c0e98ff01fc04381a898fb11f42984c7b85e60c520fcc0710259063e0c781f898f3126c0bd4c779566135263ac30502f131ce24d812b02f5149629281f898e3314448e40e181960382636c25717210d66248835898ab119c63647b78f6e31544644c6f88ce0b24636c0f702ad31ae0df8a5c98d30c1418f4c5598aa2622633c49505fe08b41408c5f1877144c08a8c3a98cb02ac0aa4c6385ae2f8a630c2d71569306e0638c1a98bf08b413f4c5d819628c262dc17700e205e262cc2df020602d40ae4c57811a2aac020815c93ef2c140b94579807e023a08fc49105fe2da408f8578838327dc0e381c1149d27de4fb81bb13e9092612482c098ab0a5c3f1427580d209d2510c07300ee2882629c00f02612cc60368b3098230d6c26f4633982218ca628c2151895313e32d829f0d75312e62589e4989b26e421789d4989713ac4a44c49892a1e0a623c2ed052a0c4a5b6c0f316d92306064849301311ede3db829f052a23023dbc7b705261dfa622c2cb0a51310e31081529883186c0648ace831f063c12f4aa1818e2a8261fc2c917c530f654e82f10c35304e1658c1298772fdc2bcc57902d50a0e5fb828302d511462288455073d30e60c6822e819b12540664c2b80d2024205cc0b9185530de4378c0b0ff1163623682d70b1a055a616c0d118592a460818b9c8b1b2a4426a45258b1a15b2291c5250016148a61ac1790136189a211c9dd08462752619c0ff0206009a618c989052a1f8a617c56906292c1e27b82e1160d30b60678026845f08bc0134c2b88fe0592614c853184f16ac2ab8c0a96db13dc13245b588fe0b845b685eb02c216d458a8c2581fe009a610c1611842058a590cac516420b02611c2f105da220a60cc2ef1831308602380be983f058c0b080470a4530762b482b291a322b427288d0983706945124c1985da24aa60bc0fd0f05189e0bb817900e2035a122c2df048a189a60ac01d0261186e064849302d913fe27f861b095d2fee23d8bfa9827124c0648aa09823151c18a4c0f86120b025a5c049169530361708b6c981711b45cb4c09853e0aca603c4f916653016170816097c302b45da4b5b85f62d6a0dac1d103692f261af8be09747121c5d14bc780b22f2201ac035178d152e1b2854a97b70d945ed4b15801a2c525bcc2e716f12dc61678b70800700ac0014b778386291213bc2df16ed03b60768276845706141154351826a0d425e0c2d317812fde24a8bf696d30be45b44be785ae2f9a1f1c07307c5300e03381a6970311945c04b6d88f62db2202c32b080930061828b0e96f70b745bd4b9589022e5230ac07b0c29068602881a0978311ac5e04bff88d60c4c2b48bc097fb058c5dd80be97f705840b1809b15bd2fe6082816497ef0bfc2994b7585ae11b42ab8aa302ae) (ReplayFast.packedGroup 6 0xe7a339c2a315e9191653282071461006e110801a865b1224251401b80361a1c336872705ba294c336874700361c9c632867914aa127c2f98557172e19141968d0f0e6219cc3d986d094ab121c3a34a538e8e198c216873708f214ba393c01b056913161698c54873f0a8c13c40218eaa342c34f401b803619b41cf872714a60c1416d8021075230842278d1e865710b45d041ef85fe2faa04cc085013103b652a8a5a803711ec5698ab9098a006c010821b03de0cac16d830509362ef44fb80ed0581294e10d832a897f285c0fb8a52865712fc26284c9096e07e41958a83074628ca68fc21b0c4d29e61d18a308cdb29e43364bab9756036a68ec2f11905346e17783148f9f11ec3e74d19859614e268bccd7153e2f0a68ac461059233a2689c45f1a250e7e1ad839e9a270b2c674439f888a0e7a37cc53706251b160568a1e8ce71be43628bc10ce5154623085509a2308543134d0f893e173c06d467988c2117433c42fd85f60bf23a0c663084e1d02295c2e70a553436173852e992b13f451f432f88f22e1a194c329065e3252684c2e902c90986171826087df0ca4197850508f20fba683c329065e0fa623c83e899ff120455c45698ad2055a659c2cb188d2eae2e7844696a70bcc29c4a55940a06f45334a39950a29b411b8a548833045428984188e6303dc5d5466d875a19b215ac2b50e9d1b360658a068cdb0e7c3934575860a2d4a1e1c49908ea12b21cfc39f06c20d94195832914e90e7e1cf835f065229da1cfc32b14fd0d76194832f0ae90cb633680ab0d990bde24582f719650ad6343818599fe061451c832b15060d7453c8a88830b0ca40c2832b14ea33fc1b189fb06b6006c009808e830b33fc1b28747088e17cc2ab83c31a0e2f9c39b8731014e0cb41948477073d060e0c18185056933fe67f8d090e8d342e06481269a130eb43934d0585b22dd611682a316e933fe67f8a391a0a17cc683c557071e2f9a682c46d062d18ee055863a9a07155c680c5f3062d33fe39383a90e6117562b585d5078d33f624384a099f70bcc1894cf38e6e10b433143c38aae2a8c63083c309a933c627b80f30b1929e625484ab157128e61948a7c8b4f0d9c2d3462d80da2cea1dfcaa915ee18b459643bd877e28e41de8a3e877f0f041df8a78959711cc6784a4584060f6220dc41b15962912603c37519692cbe01b8cf287eb04f41fa45a78c0e18143048ad915ee0a1c0188b2f180e2f2c19983b1091a0e0423185a684a7016c016813f011501360268252980f015c09c86028c1b183460384e699f3181c2704cf786ce2cba67ac0590c0a18245548af7050e2d141a5811d0c0533ce1c783328c070d9c3014b5d880e2d72678c2dd0a59074e036804303a60242677c4ab07f933b62678aa499d70d7c26f415d85b60572674c2f1091614f2650c0c91941184624c830502ed0cde19b861099cf1ab4357828d0d553396034808e966309a45984c2f985e129a54cc2f3091e2a6463d4ce385b6133219bc5bb066d0c7e16c8ccf063d2eae5d5815499c30b742954c6982320bdc5cc4aa588de10d45524c6585ba043a317cb8109fa18ba30ec2cf02ad146e30e851a97bf11ac6324bd983962f7a5dec2db18d1161e01c8bd881b70b3c5de406780ce161a030c06101b524be17982ef05da24ba66fc793084e2462090c4310241337616a852899b70074086415985a6056266cc489091612144514c9b818e326a66bc2f117d52c2e03b8b0a996732cc2514cd58fd210c44de4cd3859614f2668c4890a79333e15d82b704bd333624482f30a79332e29b82b29993021c0a64c7b859631ea663c4811592026c5fe4cc588be116c4d14cc38a32269a660c2c9058e203a65fc2f30c6517662ec85b09077118422e845b10752ffe1698bfe997b278421089d88a630b8c2818530810312240404c3985c230e4130825f030e30ca635c187031207823f7c0ab0fdd26de4358bc10fe510962128427086226da528cc6b14a1212e22f846108b6212a65dc99d12062f044174cb983ee294265bc2c9058e0b2c4084cb580de010c0484cb38ae205aa5ccc48b173205aa3fac0ad01521fd2658c9d30fbe10843ec4caf85de18ca656c42d086226d2655c07100e6317a654c0c70dc1329e170822f958a08bc1604ca589ee18ce16586331889328e3b8842d1135328624582f1193f128c2b8816c993b1f0c21689a099370bec5e2487385de17fc64188729387117c22e845b13852e6e24582f1173510963ef84250f91274e213842d13a53266218836b810e0daa60ac015182931b627b8c6c95ff2c6c0cc815c899b11ec0b141f998a22bfc26640d381a607e264ac47b07d1322e0068c8a81a7007400b80d295ff2bfc01080d297f30644464457588f20f9a05cc2e50171051e0a3857502d12cae23d82e5016a2fe217ec0c70131033617e80cc908f03d4423420989362caa0cdc19b163606840cc820899270b141204c89858a0b1c4764c85858a0c52639c2f705fe262a638c1e5059a0ad2636c0f30481319e148824098772e445dd8110984f03146134bf3860e06ac17f849517e630ec1404c5385ce043a628c01f0032034a627c01d002e035a5b3c2f516cd312617f8c488e2b1c544c44c4b852208fa423c0f9108d30de14d862116e130a617682f3131515162a282b297df2a745f74c27822a))) (q (q (ReplayFast.packedGroup 6 0x13d2066c011003e035450d80bb017e0e9c00f80110422035450d80bb1a1e0f9c153830718a228bc0668ca90d2503363a587510d36033437244838d1e031c36e42a7803e004400c8a9f030e295c537818b031a0a9a1f3c01f0022006454f818714ae29bc0c5818d06120a9e160815b147e08d437f4211837a12e426582a5042214241538a8c8423004400f826901aa06f410880bb171e02fa153c011003e09a406a81bd042202ec05f84f7054e0e9e1748c7c854f13dc008801f04d203540de82a5054e084405d80bf08fe197c36a874b0dfe1c5c16a84fd0e66120c1d38723086210a43a1873d076a125c1cb8354874f107c19c83e7076a0e9c39e84270e85120e14581b9031214cc1ad848314c60ce41f684bf00b206a2299c0110032061c0478723010e2c7425fc0f302b6053c0028ac50b5a0bac1874483887610dc3a1873d090a117c60e82b28423197c0c48a110372077c63f89ea83831b0c32180f50cd506f606a8189002200640c3801f04221a9c0e080bb141e28440de808d13d5070606a821103821a9c008818b0032007c6878225060e22ec67f41c18d4e113c52886a7031200640c381c084231af410880d5089e062400c818714a2070655581c0889f06240c38a0f142206ec509421181aa06240c38211141e28440df86bc84231af400c81870422113c2fd89f4889f061c0c481c5149d0846008801f0176084417081910dfd0846008801f0176343c26084b90996063411283070e81035667486bd01aa084436a816718a2061c6798349818e1b92108c0d50daa02a40568653014e006400f821101ae0d243138b0f089e120c56282c3194e029c5648ad3097e1c7c27586e0897f006400f80d7097e1d5c374874905de117c29e44bf83120634179830f0b5218d42998513050228cc0ef80dd14090d2634684eb0d45084615b83090cce2f9434b40d5860e06240c58019003e0d2406a821086931b540568ce9014e130400c818717662b6c10c86b50d6e12fc1d483490d61194e36a828b19d206240c5818d015a02a468c828104fe1bd416083a90ca51bd60c380a7002200640478411097e07dc0c389f518d60d8c35846538cee194c17082db0dea0a6c3884d1999d2346406e8189002200640c381f7149e27d4047835b040d3466184830718a2061c679c1f7144533a66798ce89a1f0c04683c2db158933a65288d0719d233fa683c301063b0c745624cff83720ac2679c1b90312004400c8187011a0702528c189030e2942674cce9194e06e400c82e118ae2812674c0a7010a33a432182e102c602b423f865299d318fc0548642994f1a0c05486d4902702b405588129923005400580bc85430c2c58741ed83da0a82646c45d19d131c608d842717312ef61858bbc98c30f1c0798c049893342c2b8c571062d30e65cf80e29867109c2504b9d85b611d45af8b9d02c130b60bc8c5b0e6d3096242860a882f0edc0928416954f109c5534c1d8a6e12825cec611169a300256bc2e9090204145ce453f8912116c29f8b80879310841d8849f15ae0f222b4c2c90ad2294a603c0f30aae31825fdca9d09492f4e17982c508da30da5dec499161e004c0bb4b93984a05aa55bc5571546318455b852897130bcc0404b4d8136011c0094b3b82f20adc0b14b39983a2e5a590c47309320ba40b08b5f17762c3c0bb809b00252bce09986e695bf01d4576460b88b61282004cc6100122f9a27dc321032a13ec54d439d871e0e72009c0130c152a7e0098c388a63004c298422f802608ba45dc013194d1f3e0098c328eab004c646474f80262e4a2dac0130b691d1e0098c2c8e83004c590473780262fea094c0130251140e00985028b7b004c56f41e9802607a2013c013004d071e02c81c7005e1cdc596859d01160a442de84de8e6f071c2e1472795ce12ec1c344ed872613b2203c40706de0f74220471d839e2d3238dc1dd180d1c361bb8bcd16720e641c983fe8e070f74579406d80da075c59d462f88ca18ba377c04506811b9e017805701151b6607480410b311b462a3869f851a3242343c295189119b61b488ce8cc7083c5e94207840e017c5eb464f98e216aa264c04115d112de14d8d1686ab0ed421a83e682ab03dc0aa40cd8bfe2a7c0664329948e27e40998a3680431e0445d829b1195006e00783548027004c33687468027004c343801b083e00843e78cf28043006c20f802119e6041c19440218da2006c25b84c90e8214243938cff09360084381869f153a0b142d48bc2856b0bc45d1401b80361c6c3aa866307de1d3c15a873708b62fb42fe85470c9e0b1416387030db22a3c38681e709d61b9a327c3ef0e9e0ad439b845b16a50fbe179848906bb117c68c42b580261a1c1798b890e4e1c0c1628313030b16c4012c5e7088d004e0a88bbd002606146874013883e0ad401280131a0e0d74282810a830b2ef400d81850be6155c1f7864f0e3a036c3d986ee87df11842f985570bfa151c5de81510592055c07982b30e4e0fbc15a4d0f88c233f262ac46117da14dc5294b5389122d4a5dec663177a03dc39b4bbd8da233cc23084a70aae17cc67e4aaf955e17ca5c4c10707dd2ae61628ab888332a7431a84a508322e0a55cc29b062529561658b1894a70b2467d473197222e245ca47278036198c38d829b0e051b4600d871a8cf30214071439f8602) (ReplayFast.packedGroup 6 0x8361068ceb0b8218145208af700820194526420d83be07740eb8a7114b229942f7820d16ee293452086d90c0d16360a0813b14822d34526443d88ae0ff4254843c8087010c049458381b6173c5534569859214e22a8c2c90b5216ac54e8557094a04dc0ab4533839a2d3a25bc2c5096d055623381548a5f122c5ad404180822d2220bc49b082d0e9e1d38b208a2b0c04339435588de0d520ecc1d90c590f9e60a865a85572a74685415988be238205ec6f9094100ee05e803b0e2d043e1468227192500ee01d83a705d62b240538c41021e0562100cac114c9056601d82e90902007c0ac8b791841056601d8ac9014e0e9c1758a9702b21b6c64185af0aaa14520acc4eb0dc9043e01d83a706161a6a06ac2ed019b121c29e403b817a00ec008818b031a007c06682150176080415580d50432056417182c105d6061c5078189142206fc08742e789122e92155c0cd042a329c066821508fa00ec05e820104320564108c2e30a5d05660c38011003e02ec507800102b20aac22741598d5e19a435386ad0d56339c164846105da089c0ac8ab48403004400f80bb030e1a0401f86fd0da602a4507821903221ae2066c0cd017a00ec100800104220b9c24380cb0dc219bc36f82ed09fd0b9e06586e28423080400c8187003e035c5118a0703ee1b6c27586c08403062c0c382e7040102f601d80110316063400f82dd07ce319410d851f044202f406a822305820c6c22786b90d520844344451f89022e1a28ac0e10dd11426065855089ff1184164853c879f19d405486c6847b0b3c5f1410f8d721abc35386b50d7e0b1c22e8cd08077007c239803b05d22dfc0878bfc81ab147c06a40ef879e03ba0e0c307051100ee5bd8b7f047a004401181870002142427f810b00760ab45098a3719720702284c473056e14ba27fc0110316006400f82e3045d094618d8a26847b004400f8b7f0175084620780c7159d07ce164846b02ad06f616b845f185e08f4319417d82fa1a0c0de874b04a2061c10881f30ea1084610883498cbe0a5438442118312061c1a482b718be084413142518e9605f434184b90022008c265850902162a9420684fe837b0a2c0be86830972004401184cb037a1a0c0be865f0ea20a2c1798a5309c216ac2ab82510e950a16095820884a30a2c1428c0b05be093c1288aa50d9d084617682f3042204ac38741bd8a12042c5528515037a1ce43ab84670ad1098e23682c9062a098c319451f815202ac3654515881213fe0de858c89eb06340c3862484c713dc2d58c0704c50d260c6818704be33c412e41f385e60b2423681f2850b0bcc1424313862616a431a8b690c96345c3484285859206340c3846d09ea2db42b441f389ea2dcc2b441598b5216ac2d0855703e605620bec683059213040be84cb0a3e14cc3a882f30c7a1d2c39e848f050a197c2708bd314a613d42d486351706145427f428583120a2c1a482848a671d443a5873d0e12146454c450f88be311227acc7706251386164862118dd120e17882ed0d210ef60548152872f10b430541bd837a0ef432b41bd837a0e5c37d44378902342201dc03b0dd61c1c14d864a8823117c66e440f89161dd21f6c37906fa0fb2206c74b08131bfc27e873287cf0c1416e8ac4877b191c07d863e872f03d433d434983120064011818d025e320409842a78022008c08884b90996143c32887290de21c8407c8c948503126400c801f0ab605dc18580d684ff186c351425b8312061c52d81bf14cd084617882f30d4507865c08ab3157106f607b80f90ce1035633580ad0ced0336008801f0176314c3f240bf97de186a02fc2cf186d00ee01d8291051a193201dc647052a1bb2000c189002200640c3801f04d203540de8211007613dc02f80bf019a2a7c05d8a0f1422023c1ad81b909c206a43038001167d033637f80bf807613dc10880d50022008c0c3801f0462096c15380bb017e11fc0668349147209fc15b81e102220ce45b7427f83120634140827f158a1034207847f09ee056c1cb8bb7077a1cca1a4c1890022008c0c684370222078415b8281081209fa066c211004600640668349025d0e9e1748ac4869306340c4830905021304265851e819b084401d81870312063413f8b0d06120332153ca0f046e284a12dc3e700bd08d606580c90d19033662880cd0692061c108803b031206345868c51019a032c34640cd944e08dc511405f837a0844635403b842206f406a8269019a00ec184830700bd0786008801f0176177405f405f98a20adc0dc823504b60a9c1dd83e503c20d6c20883a706b6017c208c1890022008c0c38a4f14be166467c43a7944e28b41d38a2883c306240c381e107cf004400c808e854f0adc11a84b90996141c00f80110046043456480bf056e043a02fc05f0351096e00c8c6b06fa178a11acc5109720044265818d030e007c12e8509172202ec5078a13140e282411a84828077033410881bd0372035425c81890022062c265818d030e007c134828104fe0a9c05d8a0f1422284c30083bb04b60f7c1ed8a09142a282c01d857d0b062aa42dd8b45066a285c1ad841084b70354008801f019a0a9c05d818b042206340c4827f0582284c50c825b1412050c32f425b84b61442153c189042206341538280874f2bc45ed42a7897200440c58019031a007c45d82c105d2)) (q (ReplayFast.packedGroup 6 0xae0e2803506b629c40e38a5900a200ac50e81ff03420e6c1a38c0d0181014601a835b0b3900ae015835b178e0ddc543404d83a20132021c02d009e010c0e681cb14e206d452c404380722a040c4803506b600b40278051150e010c53881d5036a29640308a1d00da293409d80650a921b9a036c189005a013c0748ae504f606c43a380d280c301445438bd90b1a29e2028c3770069010e0a28bd914b2134c0e78b4b143a00ac2a6403986da00d60168385151600e401a80511406010c52c802f09b60e0a021c051140600b401a859f07ba2a1c1b4804280a30144036802c80a300b401a8a6500c20f742cf8a59012217bc0e38a4d00a2280a048c02d00c20f742cf8a5914ca00d401c8385151602445018363005e2a041c184070afa293455485be81232994016806107ba00d40288a4d0b7e16243bb809080a3013c1a284b901d201ac0288026812300b403083dd0b3e29640db80390a6a0e6c50e4061805a013c543806106d20d845018a8100f301bc0474061806a00b4532804f0bde29340308ae9140501865438043828a1f2201ac02d14e200d452c803383b600ca01aca71008600d40ea8a6480a3013c0db8b15018500d65388061008600e401683851516077c501802f00b200d454384df0352181c30286090eee2aa41438193032a069c045823304760bd40f2813b04e500d602181df140601640308039005a0f740db805107360e4c1cc80eb01d2287421e8a4d0a6a00d454083bf0af90186021802d03be280c1b48363150e2a041ee8051036e03ac1c983990879010e04a8a030086299403083630b81018601c88ce808702545018039008619b4543404380860254501802d009e0f740db8345096201841b18a8108020d5a030c02d07ba06dc04a8a0300b200e43be805107360e4c1cc80eb143a10f429a8a810afa0efc0748a4c808702545018039005a005c0218a8100f229340308051150d01861b4813b0ef9014602783dd0e0606dc086824f07360e640b14043802e01640178039005a0d8c3be83a3146201c4526813b077e2a1c2be8b570e0500e601681b9007229c40198a59039606fc50181d914c900ce269804c805b00cc5388061005a00e60dc81cd0392070c5018a5900862992016c039150201840288a4d006629c4520802d151614cc1a88a0314ca0114311402d80c200e4540803314e200b45208afb07b6280c2cf836304a615fc52c406186ee00b2028c03314e2290401c8a810a66280c0228ae8807300cc538802d14820dbc01c8a590e3a167c53283db15160d44025cb5d149900e6016836f006629c452080390392012c501804515f62a2c5748a4d06a204d4532824d09ae075c598404b806629c40258a6502de071a025c02d06de2b82019c02d006629940ea80911406012c52c805109a606d45a5807301a62872025c02d006629940ea80911406072c0308a1d00960ddc049404b805a07540488a0303962904025855f0eee0e6c2c38bcd1515024e0198a6503aa00b40488a030396290401c817f0d66137c30387771666161c0ca84ef151608c4267850c812301141bd809280c300cc53281d5005a29040308a8b15f6280c048859d15e603745268a311442198a048ca410096157c3bb853480c300cc53281d51482161c2be855d0346012c0488a0280970d6c0ea8363150215841f88615166a2932019ca41006629640df8061140601640e9800d0016012c50e819f1516161c2be8aa9034e037410180d71461067e0198a59037e067c0308a03005a29042ce8af30e1a29320e9c03314b2067c01681d31516133c1ed83770689074e0df81a39482145c2c3406180c200b20cfc03314b205bc0ceca0303be02420b7c35b037e068c02c8363150205bc006800b0096287429a857d1552069c10180d70c8905be016816f03e207dc50e84e3073612c45a8858b01060f5c1fe835682df06fc52080390346064c2be85811552183c0d3864509d2099c1c484b1068500ce01684d303b62d2c50e803306b6167c1eb809114060d8c54084ed07fa2b7c069c0dd146102461ad8094806700b401981c5012100ce02884d303b606740cf8245169628740168a4100660246501806186f62bf2019c0590066137c0d486050c1209a45548287034e022c06e8203026628c4526816f01a500b65208a8700c2280c1b4802d1502024452c871d14ca07142154091950e018450183691482072c04880611406072c0168a8103a629c45208a8702820da40ea836d0ef9074e543806114060da452081cd03a62d0452c41d3950e018450181cd005a2a041b48a410e3a02462158a64805b2904543806114060da40168a71039a1674129402d94822a1c0308a0302820da4016809114b2014412a8a8b0782153421981c5149a299403b81b4812305045ec4061950e018452c81d3150202445208371080601140328b491499074e543806114b2024452081d306e306e40ef8b4114e1074e543806114b202441b888cf037e2b845324091808a29041ad8361150201bc04881b903be29c426d8a6080c32a1c030836103a50186543806103a71c6c540406189a607745a58a1d008a29041bc8c2b03a602445188a6500d606040308a4c84cf0db413345c195c22a022ddc1cd140516961be83790b332a1c0dc835b14f60dd454084d90c0e181456c8af70b4a019452080411499) (q (ReplayFast.packedGroup 6 0x174423a841f06423182076c41f086a1984076873e80f3011403c40ed892203b40898cd683130eb439241878d0a060639a866106420c9c23380f70baa31ba0bfc4bd0a32000a0b8c1710cc105f603985db07f105c62368321064e03dc2ea8bf482df11b41908327078e03dc330416d80961a120b5c321064a30fc235863a829f0c8c192849315d605b20a5c327064a11342bd816a828b0c8c19280c9074904c62a185a2825f13dc64741298922042e07685e10af607ba076c3270646046c1fc40eb89361052074c085053a053a069c3cb08920f32061c487017902ee018817a812713ac3cc4091888e2e7c5da408d845a0982045c06100f7173c11e407788d20cb2039c325064e14ea036c42d170218bc318844b0bce0e5a033c06705220a544ae40678f5a0a343e1406592da275427e89e280c7126401c817680c31174196405b85d2331a02cc2c71999015e01f895e80ab007c085811101621332000c001169901460008bbc809b0004616404b80022e72009c0010025010e0008530807700043e7403980021d5201ac0010e9d00ce00085b4806300043a3402d80021cda015c0010251009e0008502804700042de401f8002009a00cc2c51999004622f831680030064110821b098e130425c81890022132c00f802b03f200c400080330176008c01683cf18362f52016c02d0636113a011c00103121a2c346866700461a42019c0190056132c25c84c7043613040fc803105b608d40c48187144a288c56281bb04a100c611186bc8057006411186bd003208841828011003e00ac05d8ca7005900ae1828d06804702a40d28a1080331c5c015802308be061c1658a5b0032087c10a80310d06096c35482ef0c6606f461784f70dfe03cc27a40318596117c1728ac505d6033200cc02300560b2c22f8001006203540c3818900220064356808d01d900c60008187004600ac52d8011003e00c434180bb143e0f3c17681bd0dfe00cc1458262806308640008187004600ac52d818914ce0b2c22f80310daa00cc14580350dba1bac17781e50bfe09ac31540358022062c00c818d030e007c170822f04be0bac6524033837229cc0ef8c87140900c610c8001030e008c0158a5b08be00c41468237195e1b7a018c0230056117c159802f8b62179c18b40238e8600ec3a5803b0e2e0b2c0be8023078600bc000848306920c3c2d48a9d0692120c0be8475059612b413f849706261cf2017c03b02fa0f0c26384c10972132c10a81f9046a28ca011c65f005e107c01d871702fa11d4011843508722ecc1a48281022a00c400285ad056500c60a58cc901e630141534023805e126400c8023003e0a04098800106123442017c65f00761c5c0be84b900220064265801f005e0234047821f03be10ec000850706922a7c2048a6e805f107c01d871702fa11d416584b90022006401184cb003e00bc018873d086a2ac42838a01081a301454f828b097d00c600c802307e604bc4f9811b0d3500be04383ad0e4500b618e844e805700ec3a54003805629ec001835b06be0d9c5408a03005a2b8438d8200805b00ac53d800306ce280c1af8a81005a1c6c52c402d805a29c4001835b005629ec1af8a8106ce280c0378365150e2b8453285e3148229842be8aa900c6012a016c02b14f6000c1b3819c800700cc56680351406000c540805b006600ac53d80310086022c5e4802d06fe33dc199846309be18142d3838115ee29c45e583f3076212342f2854107f6045467a811b023a29940ea8abf0952218c1a988c2800700cc2e1802d06e62a1c019802b14f600d4501803108362a2c01c8a3100ea010c0268a1d0006051409d814114e22934520802f04ae15840748a6507b22cb4101826901ae0364309800d02e2102c0888bbf0a21013601a8a0307c62c145228a64808700cc2ce4039805a0dcc5438033005629ec01a8a030062106c545803919ee0eec2ce8035140600cc0158a7b00aa152c52080dd0c0628740a2813b008e29c42298a4c807300cc5664035806600b40158a7b06fa0dd4543820d150100ce016802b006629940e28034806700b4015803314b2072c01aca0306fa1662019c02d006a00ac53d8033036a012450e8ac7165d00d653885a50b7500ce039807b14620e8c540402d805629ec0168a03006200cc0e681c5039629c45328a5909b2181c56c8333165e0e2450e804903fe162c0da4033805629ec26f860715b200cc5978a1c806700b4501802b14f6233c018860715b20ccc1c4821f121603042728b8b137500be02c805714ca1584526402d805a29940eb8094805b00b40e18afd14e100b60168a59005e2a040ee8cb4805f00ac53d84dd0c0e2b645978a1d0c0a2aa4601826d18b900b60df8cf9037e00ac53d803d0eee065456c8bdd0666060403e832115360e3c27d83b304521564279402b8056280c1bc8034805700b401a835b0056299401c8a8106ee2a1c0178a5903962f642fc8145027618145388a4d15ee01dc13d8bcf0c2500be016802f006a0ddc543802b14ca00e4540835b09a6010c026834700ee29c41dd83f5149900be1cc839b006a0ce40158a65005a013c021801715620432015c02b050e18240e28c11006900ae02c81c5006a0d6c016802b14b200bc045837706da2a1c540813b149a03a42fc860500ce2aa40388c5d07b100ae01580330059) (ReplayFast.packedGroup 6 0x6bc0e041c99392228c48d80ad1881071e05680b2834300cc0bd8b7f133223fc05681a1111202cc4d441c3853603d462141a193520e9c18481a0837f0c2c1d3417b82f627720c0ccb101a505ee4d38181032627840bd8447037b0ea42124181832627844d3818102f70bcc2fe854719062462082c0c102f6287a00fc0b5003d008e011810483770f8454441b58a6e01820d8c511146d06a616286d080ef318c2e78076834f142c50d41a3856e30d20d0c979097a330c001417382e616c20cfc0b715a906762b8840e831307ec0fe82c0830301844e3417b82f602b4055880c82f72434054883c816703240c4403393be1f7c0598033059606742d48a9d11420bc430d88a08067061c0d0819302f602cc48c8033034631ec4f04033893200cc0c085af0aaa067a0d1c5ab0aae302c42741a1832605f20cfc2a1018a080c10780e314ce021c042807f17ad06061598c7b0301067618a819585e222820c9c21502f5014623a805080e7021c071400980e600220c6c0730c19001e0398006831701cc2574189959e049a031c2e100c5061e4ee87df13be02cc0c380110bfa151c159829f0432236a0c3c2cb08be251c066c2ef0199060614d896a8167269c10d817a80732b542f58b01016600e40b5417d923213944e3417b93c213ac4a3416f852a305a0adc45f0946053e15585f08133031c17d8098813712640a783ad0e61018e23a8b5f02c2011c184806301362c3a082c0a7086d034e21f8a8880f308b41528bf280e71d4c03c807308c20c9c1928bb91a0101ce03980d30e8903ae182849b02de15d205fc29b05e202fa016c15b020a03b4000802d00ea03aa0b6c49b005605ea0a2cabb021d034e34280d3028a060205bc0b3016e007a0a2c16d0e9a034c0be866108621c94174841f06420c8c5c881450d3a061c53a834f005a0324514418787ca2e520c0c661085a1cd20b6c16d0ea505f639f84270cc105ce2f3801082db122422f8327064a163c2f884a2828b126c1da8101020a03b45df802b003e0d3c07540ed89360ed423d81751676153c01540d38ea601e4076845f0912034a076c0ed0e7e01e434281450e9a05c434e8c650e5e11740b641458e9a1d4c03c81730e320514190832302fa1ecc22385f70bfa171c2a381810c9232641d486f283030bcc55c866082fb111c07985f30ba61cd4190832708b60f1a0a2c2f301e612241938325028a117459441458caa0514223872d0bfa1ecc2a38ab90ded05ce5c88684828b0c84193814482e3126c2ba830515922e440b7c00102ed05b6193832509162ca2078c3b7024a03fc078416b861600c40b9414588b60f1c2e98af881db19843428145023601e424280ed02da1cd434e811d022a1d34385816b0c2d05b6193832508be2ca20b5c2e9172200b403a8321064629d41ee8a7e828b01e42428323064e0fe42a085f5088d04c622f84a08253008c59b410b85b60c1402640ed80f21d4c22d848f01a70c9c1928b2880f31d14039c75301a61cfc039813101da04a41d6872500f21a740858660826303b40b680728253034c24784950cfe012c34c40ed80e6034c1d687250e7e19840b5848f02521a743088b7b022a1d34236817c81a7034c397818900e6060421a841f06420c94098865901da17142e481450cfa2d84053839108d22dec39d414586420c94055846b072104c60398181083e0c841938463028a175c1e380f316d61a140b78130828b06240398181083e0c8419285c70b9603b41c880a701562d8432040d3830210d439a8181083e034c0b8807318ca1d32098c46700e6060420f8321064e0f1c1e280f709ee2b2c33240d38d0a04c403984710c3203cc0c0841f0642051406984f715961d320a2c5d10b9a01cc0258b8f0d42124c0a2413180e611c430c80f30096060420f8321064e11941e385d70b8e04c40768660826311941d68695064e0c8c19280c9092604c20c0c07306420eb40c08389030e2a2453e8b65068201141b48a04830f125c0a78181075a1cac27282210d91060624b83ad06422a2453e84ad16ca0e6419f81b70e5a133c52183c1151901ce039871882fb0c9c191817c80e701cc1d5872e82ff0ae457684b100160d0a089c34306a901ce039817f05e6044c34e417f8d4a0bc4089416b8e7e01e6214866080e7126403c846f00e612b203cc3ad00f21c92028c2e515c602c40b080b500a1053e23984ac80f3053c03983ad0cc20c84191808713fe29dc03c8a7e829f1cd41d68725085e1982089c0c9029d01ce039875281db0c84191836a80e7107c0768113086a1a74330849905e60c9c191873f091e052c385830902ee04541fc85db0bc2151c55c8701181a1a142358072829709a40bf411382261d341d6844101da0bcc20f84690e6a0c84193869d0302198434281e108ea1c046028bb301e61c2c1e385d91965044e0b58b8b0d0903b624a82f3083e0c84193832501da044c0a584750316163c2d485d10cb20f1c079816105860c520a5c0ed029611ac231867c829703b424a82f3083e0c9c192858f00e6052c2b385a90ba218e45fb8321064e1a1439a81f31782294c5e883c501e61b5c145826f0e0213dc16f8b7d0e15044e076841f030e03b424a82f3064e0c94089818b0b1e16a455c87008317118c2348b8b0e75044e076811308c61cd2089c0ed092a1cd419283270b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x117413089030912128c2fb855517c20864465412b84c204ac272821b135d04ae10d890281770984009845d043606ba024c2e917e20344067812b09360c2c078822d008609ac01d81f3017616e4024851d004e0992173cbb3013906be4d882e71975027604e81af0ee10aae3c98bc10ecd0a9e1638c8c835f027418d82610916117425185fd0a8e1e4c68e87c2834308543c9414f812e28220a1c2f31905027622e83170556098400985f70bfa15542a3814306360c8c24082e91592308404e88a9029e0a9c446414f864e053c5f08219035e217a0a7c1a110d5050e18d85f1153a122c3c182ab04c2004c18f848105d22b24610809d029e050c4c78327860e0ee20a1c5fd0a8e050c4d8431f84c2053c16042ab88ba0c5c13080130be6155c155821b136e30fc3fd42ab80260c7c2f985570bfa151c2f88a9d094a0aac10c82b3053e201218fc31b0be6155c1308cba8637086c00941af85660a6c43f41a183e221a2021c2e9060e08b42dc8481035e010a0a1c2f1034104f6164814306362f0c2b3813d17f5050e25382c90636050c5e142eb856229cc010c021053a2c5a160c9e709ca248a140cb71178223ba133cb71178223c212dcbe7178224920aec0ad0156203a009c01302ba24fa124c4611081091e1cb85cf0989057600982808223032c5d0410b8f2610b4489401384b6098400980a1929a1394475401d815a1fba009c01304ce007454483270936042c27581d2803b107c133826104b60bac24d801318ea322c182801d05b6013461a862702ba028408882c10492092c123831e85d7111c2f88a9d155a13ac45584e510e9099e12d848705d613ac2f9855704cd0c9e061832588ba0672191c8a709ca21c2139c88f08621dc2131c2630f41096e009845d04e605c412d427384c2004c22e80c1064a122425185f30aae13ac1398323170e11e41938b9710350c9e404815511cd0c964098a1e864702ac05688088643206c5d488ea824332b409087c8863b04d4557431b88c21542175c45d0945096624282ea84770b3c11d424984b20922189c4211849052e1f9814a848b0b14122419384c2064a188c06915550bae22d83c885cb122420c42c3852a260a15ec2ef05e60bc443d42b985960b2442142ab8592129c09a8bc2854f2a3c442428988ba116c3e54287885a2122009c013127e0a0627589d0802708dc140894f08ba016400988ea8503004c11b845d090e13ac25185fd0a8e09fe491827b85de320a139c78517821d6a137c0ad01c109b6163831080c3248c48880610bfa151c3c98a8f11ed09ae01d843684cf27444f38c6310b1098e218893c84c30884009425f876a0fa212dc0c3189222a40ce894e84ab0324065887a803b00740078c4f02d904e609c89ee84a72c8c4f789f9028627fa128cc910af1093e22f845d0fa509366068c9c848b0b4416788308477089c07a8c6681fb0bc407e840e8027004c10a823783a226c211ac4eb1361004e10a82350026345416482370026118401742379a3621da11ac21500260b2423083170bfa151c5d9892f062908ce4e280f70fa9004e009821510b213ac40d422f88fa010a114cc8f19e2166a02fc2ed00bd030e06188a8841f116c424420d88be1184418420388c2116c41541fd92e607f44ec420188c2117442041fd97a2216201bc03706ca0e720fdc48b193d019e0fd806712f907ee03387b90536255a0fcc28d0179063e17985f10bfa063c2d941f3845a0a220f8c2f315710786065893a816b30e422340b1816202d20ecc1b50f7a0a343d740bb861602ea0dac29505362562036c0f900d902d605a802a824b00741db8b6281af0b1434f401f8162007a009c01301ae06d409241d38fd210b44ec41b5952e328422e89d083431fa455c8972824b26c406bc0131892116454a80a70165024e22d845d1381004e00988a9002622340498c0d19462a5c0ec8bed0bfa151c3b88a8f110a079c061c4eb10ed024e4468a9705e6225c0da8771157221fa009c49b0126004c06b80c318b2078456480a7016200ac0ba80c50fd20cac4ec40c38026035c04987e91766004c4b989d9131e0b1414d845b085a015617680c280272ecc24d8a9705ca0ed423d8c0d16022cac0d08bbf02c20154009807508ae10741c384c30976148206bc0930936035c0928c5902f207a40f881d31592029c058802b02ea031419581cc83e305e40f7c4eb0f4107a6165845f199904965d982ad14e61eb414a895681af024c5d98231055a035c0f48bbb02f204920f4c231055a29cc14d828d0f75035e11885270a1629cc546829b0391024e4d88093165607a2049c0d7012507a60bc81d08127327424e83f3151211141ad895d18b205e4049837306fa2a0c5028bcb010a18da06bcc9d093608c40f489af17222b245dd8c3b032a02c40bc80d683d314fc4d041e197662a5c0bc892f138607a40f08991062e0a5466541e98fd607862438cd2824b08c424d8a9703c22e445648c3b032a02c406bc12501ad07864e18018811f023c574806902e9076e15e8c5b03d105e624d830b02f205dc092803081af035c0ba41d988b6117444941d389d625320e8c4eb126d07362758940839313f43ec41a1965603b20cac017001604420bdcb8b0065026e0bd83ab02f600cc5bf8105006605ec5bf81a1013606540e488a11232071c4e341c1845a) (ReplayFast.packedGroup 6 0x2343b68785054e1e6a0c0cca31942327205ac81b176223aa01ac79900c224c2017c0b5005e24a401a8163811a1e8201ac7a1093a31940c08187006a0884213848510362eb44754035806a058c25e8003129e1464496418185b203ac1308320805f02d40178936816b02d40c042c3961206544fb42c19916339215cc5f306250ace47984c512ed0a965f380a708a108fe28c8824816b08fc01782a5046a02d43b383050d750a9611a80b50533319404640b589d602d2149c45f08b630344d140b5936202d40c5428181d60c6a05ac4eb0169058e18282a319562eba05ac08d05b202d40758858816b023424e8033084e02d421f8427151102d660680cb016a021c1d4883881d711fc30c80eb02c509de5b487b0847f00bc28484eb047e1e5c11087c6847f118418b85f70aaa13ac06585091246088433c821f1199083e4a78947029624b20f4cbc10f2100be0178929005e07a410781930f4202345f48b430be613dc2828557128231bc12c823f1035083e47582c7129e333422d87b3128107a6017894d03d2253a017c02f030313ac4b9402f841e00bc130849d0f660602107c2ef061a083c017826b04ee09ec2d885e7062e116c27589d884ef13ac491426b85c6141463e420f8026026c242808d0f261f44163845d0a790336230820e805f0334017819304c20bbc2b18c0d19621f9c06580b5010a087c470402f84d6117c01785fe84d70bbc606892113ae0b1c243845b0a7902863f380a11319033606684eb10b1099e008885a84b7127421284431511033616484610199092642d8bb1124908fe07980b8846711842b440d3890a0bb4165845f052a034a115c431088d04ee51e8a35027627ba10ec04f068507de43781f710f907ae11381ea834b252c4c581a511bd08464f284bd0e2a000a0f7c2ed058e0c3c2d580f5044e07ba0fbc19110c107be2c9855702a607dc11f41eb85362af455c41c78a321ee20c6c2d705aa1d6208ec11d044206320ddc3f70fbd063608e87e304361f440f78b7b0f2e13943f5411d831a085408e41b5836a0a4c2c241b58ef20a643d241af85ae2ada0c6c7e3023a1f443e18793031a065e27287e6831b1e4c23987e9031a0bcc10c87670f022ffc10885ec831b06fc3b881c70fd1062e27587e882fb13ac3f540af815e14945e0417385de0a34113864f04d902ae0558a1e82570a343ae411d83de1fa2073c14b0f7102ee3af87bf01f61e9a055c0ad01561d62004c0e700110286213848905f214640508449010102865b4811d014102360468b8b00c2274405d80610026271c21383ef139d02ee03089d100c226742758091843624fa046c06104920184420801300c2024409589c7084e05542f98557094e2dc404689650f6608ca046c5f30aae129c07982c90bfa151c6238c6f18aa0a2c05d8983011a2702095c9c713a20ae42138b5281230184124806102e604ac0be8013093a109c048417d8256267442081550be617c431a89d116d20b644e78b75130504ae095815482e7004c03089c682e3019c1568a4682ab1214619410585de2ae2072c49d030103560da82b281a7109c05e40d1845a0a940cb825d113209da03bc22b031501860308013061a01da048c7b301a50186009806100ef026c213849d1512110c21f837706fa0d6c1dd8a7d140a02145668cf680c3018403b801302f6088406882c080ef004c03b881301ca035442884270122088c40340d581aa2f0412d81550f66245a072c85908ba099c06ac5570be62a9c4f0407788ba064c2138485093e17dc2aa8077043a238a03bc08510b202ac072406180c2004c0bd807701a3109c24e8b9503762e42050c5190bbd01de110821b0141018603080d5044201dc06086c5101d01de22e8489084e12842f8863516d22e9c47b842708ba12242508ba70be601dc2ab8bdf01e6022c16e88ef12260a8c06840778ba6155c213845d076203dc0aa8bb907160f1a030c0d50442004c0308221101e139442b406188ba122421384a10be218d45b48077174e018447c408d8a0a023206ac01303260412068c50516f9033e5dd8b091721028627580a081270bfc638406188ba018455385f30aae2f041408cbb1a0a2482030c17d13bd013617d8c708027004c06a40498b52320a011c4f1031a146a009c17100920ba403081af00460b0c0f5849b00260c2c13089831222274455a84890b62179c1cb804d1381012603081af00460b0c13089cf130624440b98ab4804707ac0d7817100c2004c1358bf101a2033c0628261009224444e8896300b20a6c04980230a8909ae13081af00c2273c48889d108be01620f5c261035e01841358013035e09840b8806105ce12041748c2103d60c9c44b8911017e258a173c8971a26273a135c911058e225c4c1848b04cb0bc40b741af863601844ce417180c22104030826102e204f40d78bb308c20b0c59c8910835f09845d4886c82e30c6c130806111fa2ea4414413d8592118424582f1027a128405e831d173104ae2f985570175035603087d0817721045b88962813b1e345d3876080c30b9c030845d01760354163848700b202743de40d584c201843c940bb80c20c6c3e1409d85da14f2030c09d08ba018417380bb058e03544c740bb84c2248c030c2e708ba027402c826100c1027605d809d002604ac0b889b101760274009812b02e2)) (q (ReplayFast.packedGroup 6 0x319401187c3056a00ee01287708047009403b8b3d181a0b8401d8023046201340c1810b058e074c6668d13009101de01d802319820094218842d084e08c40268183091604f4178816f109e212441b8077026a1c4a01dc02301e209340788023084e10b4218882f1342269c4ca826b045226ba011c14300460a9c01d4077904a216403c88048077050c011813d0462013403b8859181a2cf401d845b13b100ee09e885905c231a45cd80c5014a00ec24584a10bfa151c1788b99022a024c1168b850516095c05e8c7d058e248203bc023028608c4026807705c2303459e81170093116c17889d7122631f4163824b04ae1a1c4c283070506012208bc231009a050c0118077167a0bc42458c6909422e245cd8b990bfa144c06281150a8e029401d817d0127347447b4077827a01dc066826b10ad01de09e848b094217f42a382f11906203a011c02301e226c2011c143091604e422f84a10be62a8c2f88a9d18d203c41c48231009a0bfc049808103c6049c2898115022e031403b8c0d167a029401d817d11e61c144bb8023082101de2ab8231105e01dc481413981e226c40a180f1027230341248c48827303c409c8461105d04e60a18c69012604e203bc07703ea2f9a09cc14301e208c4026815705c2303459e8c4908b633144bb899f18fa04e40218307045a140412b81590e8105f618381ad03e5055e0a1848b01e2055c1358905175a20c20abc14305fe122c0788231009a055c10184a1173202042f981150a26155c0f6817d038208ba0a1c0251152050c078802507de22320a1c025115200940c58c0d057a122401280f1094217f42a3888d028621c20c5c18b004a22a20c5c0f1004a062c13588a68317122416584a10be6155c0ce87fb18de226a0c1c3a904e501de55184d509e20b5c0c180770b4106260468013046a0c520bec2b3104105b6009831503d21d8a0acc51d15e904e625884b3045d04d664782570b35039e21380e68263118422e876081cb247c2f940ab826a04e204ec2770f8d0096012848507e608c4026825b01ca30341d4808d01ce079c06080ab0139047e0e387e881cf039c3f4410985561f42078c23104360132012c231009a086c01240d382162ea41438766804b08c4026809b04c2004c0698179004a042420f80f102162ea43b34109893a08c4026801301a605e408f80610052098454484470be60ea45518445077611dc084833d0c3e29f427b8159031a14a2012c231009a026c00980d302f20984012841f085a03c44248ba912250096118804d0026034c08f81790052098409883bb08ee042419e861f14fa13dc012848902b2117c25085f31546135466e850f101505661c48155866e139a012c9e702aa0094318415589aa143c4194131893a2a2418b8012823f1f0400940f1876a082a069c30b01e22a4401880a502d9034621087ca809b034402682a306022e32030c45f08c21da2026c02f00c201343b887b9023e1fa2050c4850946117c3f3404d80c2034401a802f084e0b641f982e705f6046c026844906b2144c0508301045a0a8c0be839f0a2a006c12e8189039e1342050c2e7009a117c0468c650142279a068c0d1031600d2068c061006a00bc13c820d05de03440268beb08be2a742d4827b181205640698c0d043e09fa069c21f048d034613c820d05de109c24280d1181a0b540aa85fd0a8e3024098835d043e2192068c279041a0bbc213808d090a063c0aa85f30bfa155c2e98547181204c454b80d106ba2272068c2df18de1ff43f680d301a21fc2098c27902620836446804d0526083213cc08d05c631f42828279152e030c066804c84f302341718c7d0a0a09e417782f7009a2fac22d8a9d0b5209ec48942f7811a0b8c63e850504f204c42d885e70626226a13cc88d009a092622d89a0848f0bec5f58a9d0be216a4026831308be331413d8914846b1ed408f87d4833b21ac44384c50fe505f607982fb090a0fcc026811b08922e4c1ac828b0a2609e45858af480c308d41108035005e08d40be803318ca0c5404680610a5e1e420bec2f7046a00d4123801318ca098424587750ae62a742ab85f1033a117c0be822b09d626fc12481070b35091e01a801318ca091c64d8c4903a50c6e2438bac80c301843b74315811a1f32004c2d709162f145cc84a10b9e002217bc02f006a0b9e27588a884ff1e5409e8810848f117c22d84eb13b508d611a8247006a064c2758aad153a16a413f4235846a00d2123c035005e091c45042d588be11843fe4247848e223413088730b62179c00888a68597118422d87f6848f1ecc4468247057b116c44d42479946098409885b10bce2fb4454418f88be116c44e4157920a1f144d18247106104c61778c8310e10176165845f08422c62003c2f10596122c22f813117362e645c485f3031e0174551800709f2143a004c05d0012055a0b1c46108b6205a01ac929005e00d40b187a1057a088419042bd90ee0af411088ea857b31944a6845f09160af4496822d05460b542f88629072e3374583894085ab0c04141894e857b117c08c82f6830f117c22d8942806b058c017803504c20ea412d4035806a061c173831b181a111c2f985fd0aae151c16a8cb7057a0c5218dc03505ce1274544831787521112173c3a904c50b56472893918162052153c45f14a9061e3e08035806a) (ReplayFast.packedGroup 6 0x64c63280fd803220cc18d890681e3006405f8485094217cc2ab801903f903860c98019017e050a06ac04d0fb902e600c883b0126122425085fd0a8e02e41798c848173008c00c821b030102960468019032605b2049c019011a00d203cc019104e01344c34059891214e201cc18503e100c600380d4803302dc00c402b8b3631b464740198032001c011821905d5006600387ad0fd2008c01580190062117c10a8489094601642fe81a90f110066018845f00321fa424484a3007200cc3e1810b00f100e62f8863500561fa45b487b880571fa401d802b0062117c02c8792805700c4168845f00761fa42448023094617cc551852900721f0c0e4802b00f3024c3b840398f2613943e8403180321f9a015c2db007100663f48489004602e4070821500f203ac2d485b1153a18d42f38b830a26047c0bd801915ae0ea46858447083e09cc10484170062029401540798046085405c87e900f203ae1798c830f2501e6070807901721fa424485a90b622a7431a85e71706111c289841f07521094685828504e501e6011821501721fa400cc00700321e1c3d4845b00b100663f480b900f20062070c7e90172008c3e8845d00b2068205cc7c3016f086c011403b842a008a017c213004702dc01d802303260c82011c023005e00ec0708121016f03840468023005e08c407580b905b62c0423f8ad3016e042c01d820f175e03140bd8427014e2e82075c0eb01c2023401d8023005e07440f885b10bce0ea4131844681d700ec4a740e18f4200ee275803a8007052c25e8003047e01344c240b58ed22f443ed403b804600bc3f480f10a4e01b416880b501fa064c019803b01c2036c2ab80118be60042070c45f0a4e023413385f30bee032c551855500e614a40978838807700ec42640b5804603c422f87e9011a02d40758ad502f6029c21380e081fb160c42c40f18fd20234011802f016a03c4632885b0b06064c06840f1811a03ac0bd842715aa029c08840d19752249205cc30508fe0b6c56a86190bd60b0a05ac7e9011a008c01783a919aa111c2fb85fd0aaa151c08281e100e6265a026c17d17a100d601a80130ed61f540ac804c806b118422e88448047008c01a887680871dcc440808d01b601b42c18557113e228c2f982290456224201ac4eb1152008e01a8043016a0bfc4a6845f004502d64a78043881e2a742f8803509d600444f34035808600d405a832f1036345449b40b5806a010c245832f0f6608dc5508d15058a207a01ac0b501720bfc01a817b00260ea41318ba2806b00d414c87a0806b00d43d084b7126d02e64a780b585f62b240538c408087010c05a80b9030e312205cc04309d602d605a803512a2251403687a2816b0bec2078a9d0be202d400889da816b116c011404381a202e40218c6509d6058c07e404398ca02d405f848b03a6326c2508035008624ea05ac0bf0326098465e8c9b016902fe230845b109902e60688c65172a13dc05c80f109d600d407e845b0f3a24cc05f88e681fb018401140f181a23194003806103a603c422d818281e31f744a289a501fa25a205cc0610326098405c80f304b2073465e8ba281a303c40c4818b064a034408b418b811a00d43cd808b0eb502d601a881b016a2502078c013011a05ec3d080d1811a03c419280d11935062604687d5064a1e8a0c1c255178902d621080b4817b17cc19c80bc809320bc2c1819300910606009809b090a0804417804d133905f62ab82b882df1e2c5d6875e82cb02fc3fd415b97522482098c1310119056624284890fc1055e0f2852481c303845cf8cfc828b2c6c0cc816482872e5c5e88916827b085c40240fd858a0a6c07e413996ce16a209ac2cd03220a741214131875210c44ca40af83ca02ba093c0f501f220aa090c583103501ee4178859053601ea057c2d3015d045e009831482170b6c140410993a6108a083c12118990186178806081e30a2408e40eb85b603aa072c035124d02f62ab82a5035d02d6167845b01f6122c07284a08127122c0ad407b891201ea040c1450d3d01ee17980bc80c30bfc17d893a804b009468e405d8fe62f44443404d80f6128a024cba91205010e16285f30bfa155c2a38d1b016900ee5d48916804b30f42d4401d803a1fd44364023819207ea004c8af17622012003c007046208540264007800e004c046800919be008c0cb87d08013001c009802519b200240468023049e12842f98557181a023408440238f660026003808d0fd2001c0468231009a00940098cb1022e03c43e1800905120bcc3b880230086009e0408bc5184e2e62011c01303121174040811f0fbd00260038013004a33640468131094217cc2ab8108800f001c0de8007083e002401180f1181a1f0c660826b0fce117c012877108ee0ed40138aa3035e14a43b384f7020e0faa013c48b0be6128a004c007004600940858009012603c40c04009824232c40128ca3083e08c402682e318ca31f464e81d305e20b1c0f68027069a0b945aa4007804608c400383bb04d600ec0788c0d00c21f0c3f3865d0ece0bc4004403b804600ea003c023004a0124003877101e21f0c3ec87df00ba1f9a08bc0930ee233643f482ff01022e645e283a103762ca2003c3f30046012401287710fd203c43e187d9000e1f9a049c45f08b61f6a03cc45b0fb101de17f8ba28093))) (q (q (ReplayFast.packedGroup 6 0xea0c9c0ad0152024a089c11306aa013c552418f882612b207bc0f701cd06360a18c3f026105060da828f0f4d04ee09d829f052e25d209dc8c5052a22fa09bc13b026e04cc0a08a4a826f27fc09b89f2830b0b240e1415b806a012c03640e581ea2b440c240b7810202dc0ad80850062039407a829d031728dc4fc88d115b904fe19489f3027e28d20c4c21b0045012e10d804b000e061e2758022830b089c07a8c4a8307034c008829b0065000e00188468303000c0d2411d800604720bec00304210196001806480af000c02b417b800631ca0b7c003185105b60018c3082cb000c6114163800630620b0c00311d1056e001879e82b3000c4e641558006272a0a5c0031255050e0018822827b000c4aa413180062602097c00312fd04ae001897a824f000c4c5412180061f5a08fc0030ff1045e00188948223000c441410b800621f2082c003111503f600189ac81e3000c4c940eb800623b2074c0030f55039e001896681c3000c4ad40db800625ba06bc00312e10356001876481a7000c3f140d1800623d2066c00310dd02fe001890e817b000c48040bb80061dfa05cc003117102de00188b0816b000c45640a580062322050c0031059027600188548137000c41a4093800620fa046c0031039022e00188028103000c40c407b800624d203cc003129501de001890880e70b4c1de406d8006214a02fc475180901760018901135a13944cd4059800624045fc895a80ab000c0fb404d80063222024c0031371010e1628080807f000c4c4403b8006237201cc003123900d600188a4806700bc018c003007d00be001896c8053156c0bb82b7183d009e23a849902be068c0b040238006252200cc0030f6d004e00189d48023000c4d540098006278a003c9e50007001c0048ba90076000c47740098006006440f40038012000c20f801308c2009c014802f032600cc0118477002100be230841f07e6109c65884250fce11dc05e80a0804f004c01381d28027006401780130ece10c41d4883680230ed40ad81af002100a6046808b0fa1009e66a80270126064c019822901a1002605b8008804700640694013811a004c3b140098032000c004803100720b14293802300ce0ab467d85ab0aae039c0c9809b014a034c1d4802902f2010c01a402987760e24014833d02aa29a201cc039000500c601880090912000c01c82f309fd010e68a8272807304c43e140318062064c04d8bb3006b0064407803502ca1d9a01ac01900921d7a018c003003200be2138766804f109c3f44009804e11840048d0301b50026004802708c21f1c0ec803b16721e5a004c0270fd2160c04d8bb3115234544d840038062002401784890006118425085f30aae036c02e848908c212842f9855701b617c431a8019006a08e462a816f013a064a01ac7c50f760a3462a4003805e000c0188009006a1224021845f094217cc2ab80a505a22a8c29484f70066323c2fa80050bee15540118039060600644128767009a20dc1488cc9022a31e4039403580620024017804308be122425085f10c6a006401a40438032215a01cc4890032091401c845f094217f42a3882f0032016467d403980321da401c8830805f00bc013403596d22092004c03500121184011802f091212842f9855701b6084c5d68792805f2eac3f44009806a008c10b804308be000c01a8027091212842f98aa300321d9c168802f101e023429484f70bea00142ab819b001202140c880e913ea03cc1f68094809b006403b87fa808700640188856806b010c244804d006a118424484a10be6155c06d87c2809b010c018801900aa0fbc42b40438062009c0268193006603f45d98d15008622aa02ecbad005e1e4a018c0b70062122400c803b00ba118425085f30bfa155c2a380db01d605ba02ec03100aa0bcc00c8767030a2ae201ac2f3046500c601a8030809b160c3f44031804e00c4230803b01fa076459c879700be23ea018c027006200d614c801918ca00d2018c461007603f4018809b176634540884031890a160c5d68796804f006442c40038032000c4258023004e122425085f30bfa155c2a3803101b618745e880b50472302c529878f042602ea018c0191092000c00c80270a7e215a013c003004e035424380be804f0064426885b00da1daa001c019006212240138003017e01341628059030a33ea02cc29b0255013605c801900ba02e401880270006122405f819300f2319400c880b059a01ea001c3f30032000a013c0310912006402680bf004e0c34179805901362ecc5d182ca817f064c23084a10be6155c06d8bd1175a1e3a013c0b90032009c02ecc650405009e0268031091212842fa8005004e01e400c88490032008c07c80e90279009e24484a10bea00142f985570032008c04d875f1766049c02e80e905fe009c0d58800809b00c402682c5017d016617982c500b102fe00c80cd16a501360188489017e160c02687bf175a00bc3c740bf8032025c1f98019093a10fc424807901f228f203cc0190ecd015600c882e8063006405f8105058a03c403c81d900aa03842ab85ab01ae00c43de4055803201544134079858a006405f848500f20bb40fc40f1820a0b141868019017e03c40c9809b1766042c07085570be6128424581118ee621d414d8b3882172c643ff40d58b060352082c0b901e2) (ReplayFast.packedGroup 6 0x1942858445150900d61d48008803b000c0798101003a088c0198231000600240cb83390776088416d847f028a012c0c4821b19c6067c01a805305f6031c02b807d062201bc0a38a29144628ac08d803d016e16dc57b80aa80af014402b401d8446007404a80030096062410d8035018e015e06c89ec80ab025400e89f88007088c01d8003006606441108038800700cc11880090442088c1d48095003a27d40cd8199000627c200ec08900ee02ea004c05500ae024c00e82210012139401c40098126002202bc0930312088402d82dd08f2047429684f700ae13ac04e405581260154110801d00b6057406080730a4e00c4009811d0006025c5d98109087e2832039c0930442007402d80c10062057403281a680ab0154045807300aa088400e805b02ba030410d822301b201ec04c89e880e7088400e805b02ba030403989eb00aa022e11183ad0129015602a8221003a016c0ae80c10436088c0c4808b0062283c0d98b47142207144f5408b811602bc05a4099875a01dc08e405580aa024e110801d00b605740608223023a0eb405c4073810a047202ac221044600c402a805b0312031c00e815d0182086c609405b80e600c40c482db00960074110821b04462bfc065805b01b20bec2498a2305fa2d6405681cb016901ce039811d0442086c0258b610a46088c065809901230eb403b4073823a088c1108b610436012c291801d00e6219c5c584e510f101ce05380b301920334459401d8436007402580d90122032c08e8221044601cc04280990126045a04cc0bd16c1024e08e822301220074039808501962ab42bb855501be029c5b08154803b088c00e88d280e713ac46a401d8442024408e8073012600742498098812701cc10d80d904420304366809080e70884048811d00e6088c10d8c0104ea0214060831913d501ce05f80fd01260b4c01980f50322055c03940cd810a02f659289ec8173025403b89ea816f0d6c19a40ab86b60d2a012c367004902a61b280248113022401240a586c60092050c3610049026e1af8024811b0da40124087853e0a6c14a88b4810306d40a0877a80f70324065885c80f3125c0c74077810e009202dc15102b501661588123055d015e02b8033059e03d40a880fd02a615ac2ca81350071015e111803a80a3021401d4049866200960128837137a01644ca82f30092242c54980a908da119c4dd89b50f661f240c28960809326f410a8056804b26f40248025111e016c4d984eb127a06fc02889bb09ca242a02dc3ab009100964de8059132a13ac012893d042a242a02cc9bd0436015e275893c809b04dc08e4043865202ac09f403f852e254a01bc037053e0a740704037814a0a6c05c40038006035407480fb0241000e00180f7011900be1a18ced0681004e00980d2805b032401a401981820062015ca1314da00dc534401981fa284a009c00901ae01e402b802f0902004c56184f700ee00c40164013802200cc14d8031009a0ab401f801300b6289a009c22702de2ae42d785550b56164c2d4859705360ba463e84f7008603cc07c8437014e037c04381330bd20064009802b009100be00480d700620204017805900f6050c06880a902de061203dc06d00b20a6c0f7803880b300c409580bd0142038411382cd015203d40728059043201ec17a80da810300c4040812b0142038414880f5043e0aa40d080a4810300c4017821502c62ae42d585570b2614ac6868c5309ee11e40c68003021d00b62408ac317222b240be80cf042a313c61d83df005901de082811102ca2e4401880f30216043c55d8ab880af002406b807900ae01dc04080ed0062042a040c077172a031411884f71722033c07981050086044203bc031055a087c10a80cb016d015e00480d700f20334018816d055a015c06e8097146e000c073405782da00c41568057010e27e404a821903ae297403b80bd01d603440b08163009a0c3c102813880ef00c403b812b0142038403d82f5044e0b4c07a80da80ef05b4018802f02c601dc0a180a9030901de0b981ef0101015e04d80f100ae04bc0f7807681bb04644fc80dd14260ea40604119806201f408c818b01e60de41be825f02f904661ad81b903ae081c52e40e781c20234073816f09c103365ca84f7019a03b60628031019f05f45dd849b01da033c0ba40cd819a04140888165058e2e4401880f303d6042a07ec15d032602fa06bc0d70011036e05481e50add035e018822100f2036c07e80d70222012c0a140fd819a012c40740d780f2036c06b810b0096023206bc0db00f2035c07e81e5031103f602582cd0522089c6708b8709ee11e400182410b22168417c809c81b7319406d8131027a034411e856d0aaa09bc0c440db98ca036c07580bf047a15ac2ca823b09ee338206dc02f05a631940a8819301820b74113829101ea054c2b58595048213dc2968479029d035e5c5811e80f3036c0048079043600c424a8c6501ae1e0c2b9855702aa00bc11e851f00d9035e275814a80f3086c03c8119007d01e6111803102f6049c03c80d7030205a4113829104e1036e01f80db0232059c018818302e20ab4593802f01fa2e2c03640fd82a203d40d84079818e01e206dc0fd0062036c162849304c9028e05183d0834302140c541238612303c0bb812303b5067652481331475065e01780d3053a)) (q (ReplayFast.packedGroup 5 0x440268253003604b413e802f00b9017e10c805280b7014c00882190129014e061800900c2007c08e801100ee2302022c0a5033900ee022808e806300c401d8031012a281201dc07701121e02019c013006e0d0419f800d096a12cc0778b62805f05fc01d8033005e00340058ae70e4e12c419f83d300b500ce02981b6804b00cc012808d14ed010602080a3025100e6092800d156100a601c808d014a29fa001c0290005017603c8002805f00bc001405b8226000a013c027000501661e1800280af0a84001405599de000a028cb0f0005012e5b280028093156c001404182be000a01fcb11000500ee24b8002806f12a400140318876000a016c46f0005008624c8002803f0eac001401d895a000a009c4ab0005001e23a8003800600740188183000e0ac40088054800f004c003821901b1004e00f801301a5007e003802d13d9007600e803103be0ac200ec18314e5006604183fe800f002400381870432034c0c18005003a00c415880510315004e0088076800b0014018804b000a060c009400587560014018800500be040c07f806305c22d7c24c804b00ae089402c8499000a0b845af805f01fe012c081806300ae089400f8c5b03fe2dfc0208c0d0032047458f8ccf075a13dc5818077009227ec46388d911ae0e3465f4019800a0474025815500c604ec1578041012227e2002c11d003200dc04880410932012c053803b06122c3c0bb83c3018a045420f80df0aa60014010814c80770aa44fc8087007d00de0258019023a00dc02d82a9007602144fc8311155601ac0ba849b02f9016e08e804b006e006402d805d00a227e202ec311175e2aaa02dc04b0561006600c815f15c600a424c84751676031408a80f3023a02441e1841f029215942aa80e28043012c010402988ea1264014404180b601ac0208aab02bd016e24c855b02ee01a415b8c56803b00740364053843a0f542588053002a2b9a029c4b306760e1a01cc9ff014227f2019c05313fd008e535809b14d1007607a803280330ebc008c009075a0ea40088031023a00dc009c2b114e500461d683a90372087c0048011018203f401185270026060c134811d0032077c0ea89eb142201fc00e8b2c8047002410f83ad0752060c10c802300b90046004821f075a0ea40c1801117160864011c039004609b42d7855500b613940aa405b84de056202bc21502d605e41f34049809227ea01fc081007e22f414888b6807f0a3c01f4053815227ea01ac09f006900f601e89fb013627f201ec0a5004a29d201ac395070d007655486051821002600483ab00070024001847f0c32034c019800918ca007401a8231020e) (q (ReplayFast.packedGroup 4 0x410c8026800300340058009000a000410c8c8a8003003400580090042007c00080030016087c0024001800e01c40008041162500360058009000a001c010801f00ae012459d8051004e0c24023800d001e087c1f3400f800e02c400c400d80b2002a004c0110012281404a8afd03ba0864160800d002202540dc801f04a2002c010801d02ea014401f802d09920aec18486ef04ba019c015400d80160084008803b02ea014401f8b5d09920aec184825d00ce008a005c009004a0054005800f00b60044018400b8026002c014800f00b6007c0088015007a1c9c0068cda802b006c029401380a6006c00580110882004c007805b0079004e0098037003e0044573805509761c9c01a8038801700a402980170016006c0ca810d002a004c00f82e1042a3082014c05b00a6007c08e8011004a00bc021803300522b842028075008900ce012803700660044009805b003e047401784570086014c577802915c21014022c2bf192d00be0128011005d00ce0298455004a004402d800f003600c6220805500790096007805b00220092017cb5d0053003c02d80110079006e10c8030801f004400f805b00be003c1a08031009605fc014400f80b6017c008801f023a002c027800f00620cfc2588ae700660114502400f809e002c007801f023a) (ReplayFast.packedGroup 0 0x1f0022047403b800b001201640058009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18433 : (runProg 6 (evenMask 217) (s18433,get4 s18433 0) p18433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h64 h72 h76 h80 h88 h103 h104 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u120 (R u104 (R u88 Z2876 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2882 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2885 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2886 88) 104) 120)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u61 := (R (R (R (R Z6347 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have u52 := (R (R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116) u128 128)
  have u54 := (R (R (R (R (R Z7482 u16 16) u64 64) u80 80) u118 118) u128 128)
  have u55 := (R (R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119) u128 128)
  have u50 := (R u54 (R u52 (R u49 Z2523 49) 52) 54)
  have u51 := (R u55 (R u52 (R u49 Z2576 49) 52) 55)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have good : Claims4 f s18433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5077,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1146 u118 118),(R (R Z6790 u16 16) u80 80),(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z2220,Z3767⟩,⟨⟨(R u8 Z147 8),(R Z5246 u127 127),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1408,(R (R Z7459 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2365 109),Z4170⟩,⟨⟨Z492,Z5459,Z492,Z492⟩,(R u93 Z1580 93),Z2979,(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5675,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 (R u39 Z1873 39) 45),Z3491,(R (R (R Z4949 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5127,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z7053 u16 16) u80 80),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,Z2243,Z3857⟩,⟨⟨(R u65 Z232 65),(R (R Z5300 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1437 u60 60),(R (R Z2458 u16 16) u64 64),Z4247⟩,⟨⟨Z536,(R (R Z5506 u60 60) u124 124),Z536,Z536⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3047 u124 124) u127 127),Z4562⟩,⟨⟨Z934,(R (R Z5735 u60 60) u124 124),Z934,Z934⟩,(R u55 (R u39 Z1993 39) 55),Z3589,(R (R (R Z4976 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5162 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1330,(R (R Z7200 u16 16) u80 80),Z1330,Z1330⟩,(R (R Z2292 u76 76) u124 124),(R Z4051 u76 76)⟩,⟨⟨(R Z297 u72 72),Z5358,(R Z297 u72 72),(R Z297 u72 72)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2514 113),Z4314⟩,⟨⟨Z580,(R (R Z5569 u60 60) u124 124),Z580,Z580⟩,Z1760,Z3333,(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z997,(R (R Z5799 u60 60) u124 124),Z997,Z997⟩,Z2152,Z3644,(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5203,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1356,(R (R Z7414 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2333 45),(R (R (R Z4111 u60 60) u76 76) u124 124)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z5415 u60 60) u124 124),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,(R u93 Z1532 93),(R (R (R u52 (R Z2654 u50 50) 52) u56 56) u60 60),Z4378⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5614 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u52 Z1826 52),Z3430,(R Z4912 u76 76)⟩,⟨⟨(R Z1039 u116 116),(R (R (R Z5861 u60 60) u124 124) u127 127),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2179,Z3724,(R (R Z5046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5088,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1175 88),(R (R Z6902 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2225,Z3799⟩,⟨⟨(R u8 Z160 8),Z5262,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1412,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z1412,Z1412⟩,(R u45 Z2385 45),Z4190⟩,⟨⟨Z505,Z5468,Z505,Z505⟩,(R u93 Z1591 93),(R Z2994 u124 124),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5699 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1924,Z3500,(R Z4954 u76 76)⟩⟩,⟨⟨⟨Z35,Z5139,Z35,Z35⟩,⟨(R u29 Z1261 29),(R (R Z7072 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2251,Z3873⟩,⟨⟨(R u8 Z261 8),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,(R Z1460 u76 76),(R u104 Z2466 104),Z4258⟩,⟨⟨Z556,(R (R Z5518 u60 60) u124 124),Z556,Z556⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z3181 u61 61) u64 64),Z4582⟩,⟨⟨(R Z960 u51 51),(R Z5742 u127 127),(R Z960 u51 51),(R Z960 u51 51)⟩,(R u120 (R u104 Z2068 104) 120),Z3614,(R Z4984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5175 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,(R (R Z7298 u16 16) u80 80),Z1341,Z1341⟩,(R u45 Z2298 45),(R Z4071 u76 76)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z5368,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,(R u29 Z1503 29),(R u113 Z2518 113),Z4331⟩,⟨⟨(R Z587 u16 16),(R (R Z5578 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u39 Z1770 39),Z3351,(R Z4706 u127 127)⟩,⟨⟨(R u52 Z1004 52),(R Z5806 u127 127),(R u52 Z1004 52),(R u52 Z1004 52)⟩,Z2159,Z3672,(R (R (R Z5018 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5209,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R (R Z7434 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2337 45),Z4126⟩,⟨⟨(R u65 Z434 65),Z5426,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1536 93),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56),(R Z4418 u127 127)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5637 u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u52 Z1838 52),Z3452,(R Z4919 u76 76)⟩,⟨⟨(R u93 Z1076 93),Z6713,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2184,Z3737,(R (R (R (R Z5055 u60 60) u76 76) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5100,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1200 u119 119),(R (R Z6933 u16 16) u80 80),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2235,Z3816⟩,⟨⟨(R Z190 u72 72),(R Z5276 u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1416,(R u45 Z2395 45),Z4206⟩,⟨⟨(R Z509 u76 76),(R (R Z5478 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z1628 u24 24) u64 64),(R Z2998 u124 124),Z4518⟩,⟨⟨Z894,(R Z5707 u127 127),Z894,Z894⟩,(R Z1946 u40 40),Z3563,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,(R (R Z7080 u16 16) u80 80),Z1307,Z1307⟩,Z2260,Z3878⟩,⟨⟨Z281,Z5335,Z281,Z281⟩,(R (R Z1465 u76 76) u124 124),(R u113 Z2506 113),Z4274⟩,⟨⟨(R Z562 u76 76),Z5533,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1723,(R (R Z3209 u118 118) u125 125),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨Z983,(R (R (R Z5751 u60 60) u124 124) u127 127),Z983,Z983⟩,(R u45 Z2084 45),Z3618,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5182 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1346,(R (R Z7400 u16 16) u80 80),Z1346,Z1346⟩,(R u109 Z2314 109),(R Z4082 u76 76)⟩,⟨⟨Z343,Z5385,Z343,Z343⟩,(R u29 Z1507 29),(R u113 Z2557 113),Z4344⟩,⟨⟨Z671,(R Z5586 u127 127),Z671,Z671⟩,(R Z1812 u103 103),Z3393,(R (R (R Z4726 u60 60) u124 124) u127 127)⟩,⟨⟨Z1017,(R (R (R Z5815 u60 60) u124 124) u127 127),Z1017,Z1017⟩,Z2166,Z3707,(R (R (R Z5026 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5219 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1381,(R (R Z7442 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2357 109),Z4138⟩,⟨⟨(R Z455 u77 77),(R Z5442 u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1556 29),(R u49 Z2895 49),Z4430⟩,⟨⟨Z768,(R Z5646 u127 127),Z768,Z768⟩,Z1848,Z3460,(R (R (R Z4934 u60 60) u76 76) u124 124)⟩,⟨⟨Z1095,(R (R Z6763 u64 64) u128 128),Z1095,Z1095⟩,Z2188,Z3758,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5110,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z6939 u16 16) u80 80),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,Z2239,Z3841⟩,⟨⟨(R u1 Z195 1),Z5293,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1424,(R u109 Z2412 109),Z4231⟩,⟨⟨Z518,(R (R Z5496 u60 60) u124 124),Z518,Z518⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z3018,(R (R Z4543 u60 60) u124 124)⟩,⟨⟨Z930,Z5719,Z930,Z930⟩,(R u104 Z1961 104),Z3574,(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5156 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1323,(R (R Z7192 u16 16) u80 80),Z1323,Z1323⟩,Z2273,Z3882⟩,⟨⟨Z293,Z5347,Z293,Z293⟩,(R u93 Z1485 93),(R u113 Z2510 113),Z4294⟩,⟨⟨Z573,Z5540,Z573,Z573⟩,Z1749,Z3320,Z4666⟩,⟨⟨Z989,(R (R Z5780 u60 60) u124 124),Z989,Z989⟩,Z2133,Z3633,(R (R (R Z4999 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1350,(R (R Z7409 u16 16) u80 80),Z1350,Z1350⟩,Z2329,(R Z4095 u76 76)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5402 u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u93 Z1527 93),(R (R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56) u60 60),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5597 u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R Z1817 u103 103),Z3399,(R Z4906 u76 76)⟩,⟨⟨Z1023,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1023,Z1023⟩,Z2175,Z3713,(R (R (R Z5039 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5233,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1391,(R (R Z7450 u16 16) u80 80),Z1391,Z1391⟩,(R u109 Z2361 109),Z4156⟩,⟨⟨Z475,Z5452,Z475,Z475⟩,(R u29 Z1566 29),Z2952,Z4436⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5657,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u104 Z1857 104),Z3465,(R Z4940 u76 76)⟩,⟨⟨(R Z1116 u24 24),(R (R Z6782 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2211,Z3762,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5083,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1148,(R (R Z6791 u16 16) u80 80),Z1148,Z1148⟩,Z2222,Z3771⟩,⟨⟨(R u8 Z148 8),Z5253,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1409,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z1409,Z1409⟩,Z2382,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z502,(R (R Z5461 u60 60) u124 124),Z502,Z502⟩,(R u93 Z1581 93),Z2990,(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5677 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z1905 109),Z3495,(R (R Z4951 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5133,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z7068 u16 16) u80 80),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,Z2246,Z3861⟩,⟨⟨(R u65 Z233 65),(R Z5302 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1440,(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4250 u127 127)⟩,⟨⟨Z550,(R (R (R Z5507 u60 60) u124 124) u127 127),Z550,Z550⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z3048 u124 124) u127 127),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z936,Z5736,Z936,Z936⟩,(R u55 (R u39 Z1996 39) 55),Z3591,(R (R Z4978 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5163,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1333,(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),Z1333,Z1333⟩,(R (R Z2293 u76 76) u124 124),(R Z4062 u76 76)⟩,⟨⟨(R Z299 u72 72),(R (R Z5360 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,Z1500,(R u113 Z2515 113),Z4318⟩,⟨⟨Z581,Z5570,Z581,Z581⟩,Z1761,Z3335,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R u52 Z998 52),Z5800,(R u52 Z998 52),(R u52 Z998 52)⟩,Z2156,Z3649,(R (R (R Z5009 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5205 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1357,(R (R Z7416 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2334 45),(R (R (R Z4112 u60 60) u76 76) u124 124)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R Z5416 u60 60) u124 124) u127 127),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,(R u93 Z1533 93),(R (R (R Z2731 u118 118) u119 119) u125 125),Z4402⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5622 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u52 Z1828 52),Z3434,(R Z4915 u76 76)⟩,⟨⟨Z1042,(R (R Z5866 u60 60) u124 124),Z1042,Z1042⟩,Z2180,Z3725,(R (R (R Z5048 u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5091,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1177 88),Z6907,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2230,Z3800⟩,⟨⟨Z165,Z5263,Z165,Z165⟩,⟨Z1413,(R (R Z7486 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2386 45),Z4194⟩,⟨⟨(R Z506 u76 76),(R (R Z5470 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u93 Z1593 93),(R Z2995 u124 124),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5701 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1931,Z3528,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5141,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1278,(R (R Z7073 u16 16) u80 80),Z1278,Z1278⟩,Z2253,Z3874⟩,⟨⟨(R u8 Z262 8),(R Z5312 u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,(R Z1461 u124 124),(R u104 Z2472 104),Z4262⟩,⟨⟨Z557,Z5527,Z557,Z557⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z3206 u118 118) u125 125) u128 128),Z4583⟩,⟨⟨Z967,(R (R Z5744 u60 60) u124 124),Z967,Z967⟩,(R u120 (R u104 Z2070 104) 120),Z3615,(R Z4986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5176,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,(R (R Z7300 u16 16) u80 80),Z1343,Z1343⟩,(R u45 Z2302 45),(R Z4074 u76 76)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5370 u60 60) u124 124),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,(R u29 Z1504 29),(R u113 Z2519 113),Z4334⟩,⟨⟨(R Z588 u16 16),(R Z5580 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1789 u51 51),Z3352,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u52 Z1005 52),(R (R Z5808 u60 60) u124 124),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2160,Z3675,(R Z5022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1362,(R (R Z7435 u16 16) u80 80),Z1362,Z1362⟩,(R u45 Z2338 45),Z4130⟩,⟨⟨(R u65 Z441 65),(R (R Z5428 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1553,(R u55 (R u39 Z2807 39) 55),Z4422⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5642 u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z1840 u40 40),Z3454,(R (R Z4920 u76 76) u127 127)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2185,Z3738,(R (R Z5056 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5101 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1229 88),(R (R Z6935 u16 16) u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2236,Z3818⟩,⟨⟨(R Z191 u76 76),Z5278,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1418,(R u45 (R u39 Z2397 39) 45),Z4210⟩,⟨⟨(R Z511 u76 76),(R (R Z5491 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,(R (R Z1629 u16 16) u64 64),Z2999,Z4534⟩,⟨⟨(R Z906 u50 50),Z5712,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u104 Z1951 104),Z3564,(R (R (R Z4963 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5147 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1316,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z1316,Z1316⟩,(R Z2266 u60 60),Z3879⟩,⟨⟨Z282,(R Z5339 u127 127),Z282,Z282⟩,(R u29 Z1468 29),(R u113 Z2507 113),Z4275⟩,⟨⟨Z567,Z5535,Z567,Z567⟩,(R Z1735 u50 50),(R (R Z3234 u61 61) u64 64),(R (R Z4662 u60 60) u124 124)⟩,⟨⟨Z985,(R (R Z5758 u60 60) u124 124),Z985,Z985⟩,(R u45 Z2089 45),Z3619,(R Z4992 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5184 u60 60) u124 124),Z88,Z88⟩,⟨Z1347,(R (R Z7402 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2318 109),(R Z4086 u76 76)⟩,⟨⟨(R Z347 u72 72),(R (R Z5387 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u29 Z1508 29),(R u113 Z2558 113),Z4350⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5587,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R Z1813 u103 103),Z3394,(R (R (R Z4727 u60 60) u124 124) u127 127)⟩,⟨⟨Z1018,(R (R Z5840 u60 60) u124 124),Z1018,Z1018⟩,Z2170,Z3708,(R Z5027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1383,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z1383,Z1383⟩,(R u109 Z2358 109),Z4140⟩,⟨⟨Z459,Z5443,Z459,Z459⟩,(R u29 Z1557 29),(R Z2916 u61 61),Z4431⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R Z5651 u60 60) u124 124) u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u104 Z1849 104),Z3462,(R (R Z4936 u76 76) u127 127)⟩,⟨⟨Z1101,(R (R Z6764 u16 16) u80 80),Z1101,Z1101⟩,Z2189,Z3759,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5112 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z6943 u16 16) u80 80),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,Z2240,Z3847⟩,⟨⟨(R u65 Z221 65),(R (R Z5295 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1425,(R u109 Z2421 109),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z519,(R Z5498 u127 127),Z519,Z519⟩,(R u88 Z1637 88),(R (R Z3023 u51 51) u60 60),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z931,Z5720,Z931,Z931⟩,(R u104 Z1963 104),Z3575,(R Z4970 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5158,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1325,(R (R Z7193 u16 16) u80 80),Z1325,Z1325⟩,Z2279,Z3885⟩,⟨⟨(R Z294 u72 72),(R (R Z5349 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u93 Z1489 93),(R u113 Z2511 113),Z4296⟩,⟨⟨Z574,(R Z5541 u127 127),Z574,Z574⟩,Z1755,Z3323,Z4667⟩,⟨⟨Z991,(R (R Z5786 u60 60) u124 124),Z991,Z991⟩,Z2136,Z3639,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5192 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1352,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z1352,Z1352⟩,(R u45 Z2330 45),(R Z4104 u76 76)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5405 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u93 Z1529 93),(R (R (R u52 (R (R Z2650 u50 50) u51 51) 52) u56 56) u60 60),(R Z4366 u127 127)⟩,⟨⟨Z714,Z5603,Z714,Z714⟩,Z1818,Z3417,(R Z4907 u76 76)⟩,⟨⟨(R u88 Z1026 88),(R Z5852 u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2176,Z3718,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5234 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R (R Z7451 u16 16) u80 80),Z1394,Z1394⟩,(R u109 Z2362 109),Z4162⟩,⟨⟨Z478,(R Z5453 u127 127),Z478,Z478⟩,(R u29 Z1567 29),Z2956,Z4442⟩,⟨⟨(R Z776 u77 77),Z5658,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1859,Z3467,(R Z4941 u76 76)⟩,⟨⟨(R u88 Z1122 88),(R (R Z6783 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2212,Z3763,(R (R Z5070 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5085 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1160,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z1160,Z1160⟩,Z2223,Z3793⟩,⟨⟨(R u8 Z158 8),(R (R Z5255 u60 60) u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1410,(R (R Z7471 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2383 45),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z503,Z5462,Z503,Z503⟩,(R u93 Z1582 93),Z2991,Z4469⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5690 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z1906 109),Z3496,(R Z4952 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5135 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z7069 u16 16) u80 80),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,Z2247,Z3866⟩,⟨⟨(R Z244 u77 77),(R (R Z5304 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1441,(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z4251 u127 127)⟩,⟨⟨Z551,(R Z5508 u127 127),Z551,Z551⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z3050 u124 124) u127 127),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z941,(R Z5737 u127 127),Z941,Z941⟩,(R (R u39 Z1999 39) u40 40),Z3595,(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5164 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1335,(R (R Z7294 u16 16) u80 80),Z1335,Z1335⟩,(R (R Z2294 u76 76) u124 124),(R Z4064 u76 76)⟩,⟨⟨Z300,Z5364,Z300,Z300⟩,(R u29 Z1501 29),(R u113 Z2516 113),Z4320⟩,⟨⟨Z585,(R Z5571 u127 127),Z585,Z585⟩,Z1762,Z3337,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R u52 Z999 52),(R Z5801 u127 127),(R u52 Z999 52),(R u52 Z999 52)⟩,Z2157,Z3653,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5206,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,(R (R Z7421 u16 16) u80 80),Z1358,Z1358⟩,(R u45 Z2335 45),(R Z4115 u76 76)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z5420,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,(R u93 Z1534 93),(R u54 Z2754 54),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R Z722 u77 77),(R Z5624 u127 127),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u52 Z1832 52),Z3436,(R Z4916 u76 76)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2182,Z3733,(R (R Z5050 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5096,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1179 88),Z6910,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2231,Z3811⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5265 u60 60) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1414,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z1414,Z1414⟩,(R u45 (R u39 Z2393 39) 45),Z4198⟩,⟨⟨(R Z507 u76 76),Z5475,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1606,(R Z2996 u124 124),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5705 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u54 Z1941 54),Z3531,(R Z4957 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5143,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2255,Z3875⟩,⟨⟨(R u8 Z263 8),Z5322,(R u8 Z263 8),(R u8 Z263 8)⟩,(R (R Z1462 u76 76) u124 124),(R (R Z2484 u80 80) u128 128),Z4266⟩,⟨⟨(R Z559 u76 76),(R (R Z5529 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z3207 u125 125) u128 128),Z4595⟩,⟨⟨Z979,Z5745,Z979,Z979⟩,(R u120 (R u104 Z2073 104) 120),Z3616,(R (R (R Z4988 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5177 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1344,(R (R Z7305 u16 16) u80 80),Z1344,Z1344⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z4078 u76 76)⟩,⟨⟨(R u39 Z320 39),(R Z5372 u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u29 Z1505 29),(R u113 Z2521 113),Z4336⟩,⟨⟨(R Z590 u16 16),(R (R Z5584 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1799,Z3357,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R u52 Z1009 52),Z5809,(R u52 Z1009 52),(R u52 Z1009 52)⟩,Z2162,Z3680,(R Z5023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5213,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1368,(R (R Z7437 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2339 45),Z4132⟩,⟨⟨(R u65 Z446 65),Z5438,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1554 29),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u56 56),Z4426⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5644 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u104 Z1845 104),Z3455,(R Z4923 u76 76)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2186,Z3741,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5104,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z6936 u16 16) u80 80),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2237,Z3823⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z5280,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1419,(R u45 Z2398 45),Z4215⟩,⟨⟨Z512,Z5492,Z512,Z512⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z3011,Z4536⟩,⟨⟨(R Z907 u50 50),(R (R Z5714 u60 60) u124 124),(R Z907 u50 50),(R Z907 u50 50)⟩,(R u104 Z1954 104),Z3566,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5152,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1321,(R (R Z7173 u16 16) u80 80),Z1321,Z1321⟩,Z2269,Z3880⟩,⟨⟨Z290,Z5340,Z290,Z290⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2508 113),Z4278⟩,⟨⟨Z568,Z5537,Z568,Z568⟩,(R Z1736 u50 50),Z3318,(R (R Z4663 u60 60) u124 124)⟩,⟨⟨Z986,(R (R Z5771 u60 60) u124 124),Z986,Z986⟩,(R u109 Z2110 109),Z3620,(R Z4993 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5186 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1348,(R (R Z7404 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2322 109),(R Z4087 u76 76)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5389 u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u29 Z1509 29),(R u113 Z2615 113),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5593,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R Z1814 u103 103),Z3395,(R (R (R Z4728 u60 60) u124 124) u127 127)⟩,⟨⟨(R u88 Z1020 88),(R (R Z5844 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z2171,Z3710,(R (R Z5028 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5221 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,(R (R Z7444 u16 16) u80 80),Z1388,Z1388⟩,(R u109 Z2359 109),Z4142⟩,⟨⟨Z471,Z5449,Z471,Z471⟩,(R u29 Z1564 29),(R u113 Z2921 113),Z4434⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5654,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u104 Z1851 104),Z3463,(R Z4938 u76 76)⟩,⟨⟨(R u54 Z1105 54),(R (R Z6779 u16 16) u80 80),(R u54 Z1105 54),(R u54 Z1105 54)⟩,Z2198,Z3760,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1238 88),(R (R Z6944 u16 16) u80 80),(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2241,Z3852⟩,⟨⟨(R u65 Z226 65),Z5296,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1427,Z2435,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z522,(R (R Z5500 u60 60) u124 124),Z522,Z522⟩,(R u88 Z1643 88),Z3045,Z4548⟩,⟨⟨Z932,(R (R Z5722 u60 60) u124 124),Z932,Z932⟩,Z1968,Z3581,(R Z4972 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5159,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,(R (R Z7195 u16 16) u80 80),Z1327,Z1327⟩,(R Z2290 u76 76),(R (R Z3963 u60 60) u124 124)⟩,⟨⟨(R Z295 u72 72),Z5352,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u93 Z1490 93),(R u113 Z2512 113),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z575,(R (R Z5548 u60 60) u124 124),Z575,Z575⟩,Z1756,Z3328,(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z992,(R (R (R Z5787 u60 60) u124 124) u127 127),Z992,Z992⟩,Z2150,Z3641,(R (R Z5001 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5194,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1354,(R (R Z7412 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2331 45),(R (R (R Z4109 u60 60) u76 76) u124 124)⟩,⟨⟨(R u8 Z354 8),(R (R Z5409 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u93 Z1530 93),(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),Z4370⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5605 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1820,Z3422,(R Z4909 u76 76)⟩,⟨⟨(R u88 Z1027 88),(R (R Z5854 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z2177,Z3719,(R (R Z5041 u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,Z5242,Z141,Z141⟩,⟨Z1396,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z1396,Z1396⟩,(R u109 Z2363 109),Z4163⟩,⟨⟨Z483,Z5455,Z483,Z483⟩,(R u29 Z1568 29),Z2965,Z4450⟩,⟨⟨Z830,(R (R Z5660 u60 60) u124 124),Z830,Z830⟩,(R u104 Z1862 104),Z3488,(R Z4942 u76 76)⟩,⟨⟨(R u88 Z1132 88),(R (R Z6784 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2217,Z3764,Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5087 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u55 Z1167 55),(R (R Z6886 u16 16) u80 80),(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2224,Z3794⟩,⟨⟨(R u8 Z159 8),Z5261,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1411,(R (R Z7472 u16 16) u80 80),Z1411,Z1411⟩,(R u45 (R u39 Z2384 39) 45),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z504,(R Z5463 u127 127),Z504,Z504⟩,(R u93 Z1590 93),(R Z2993 u124 124),Z4470⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5692 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1920 u103 103),Z3498,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5137 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2249,Z3868⟩,⟨⟨Z247,(R (R Z5310 u60 60) u124 124),Z247,Z247⟩,Z1444,(R (R (R Z2461 u16 16) u40 40) u64 64),Z4254⟩,⟨⟨Z555,Z5516,Z555,Z555⟩,(R u49 (R u1 Z1679 1) 49),Z3158,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R Z959 u51 51),(R (R Z5740 u60 60) u124 124),(R Z959 u51 51),(R Z959 u51 51)⟩,(R u104 Z2067 104),Z3613,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5173,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1336,(R (R Z7296 u16 16) u80 80),Z1336,Z1336⟩,(R u45 Z2297 45),(R Z4070 u76 76)⟩,⟨⟨(R u8 Z308 8),Z5366,(R u8 Z308 8),(R u8 Z308 8)⟩,(R u29 Z1502 29),(R u113 Z2517 113),Z4322⟩,⟨⟨(R Z586 u16 16),(R (R Z5574 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1763,Z3339,(R (R Z4700 u60 60) u124 124)⟩,⟨⟨Z1003,(R (R Z5804 u60 60) u124 124),Z1003,Z1003⟩,Z2158,Z3656,(R (R Z5011 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5208,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z1359,Z1359⟩,(R u45 Z2336 45),Z4122⟩,⟨⟨(R u1 Z408 1),Z5424,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1535 93),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u56 56),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨Z724,Z5633,Z724,Z724⟩,(R u52 Z1834 52),Z3451,(R (R (R Z4918 u60 60) u76 76) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2183,Z3735,(R (R (R Z5054 u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5099 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1180 88),(R (R Z6932 u16 16) u80 80),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2234,Z3813⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5274 u60 60) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1415,(R u45 Z2394 45),Z4202⟩,⟨⟨(R Z508 u76 76),Z5476,(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R Z1627 u16 16) u24 24),Z2997,(R Z4510 u127 127)⟩,⟨⟨Z883,(R (R (R Z5706 u60 60) u124 124) u127 127),Z883,Z883⟩,(R u54 Z1943 54),Z3559,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5145 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2257,Z3876⟩,⟨⟨Z267,(R (R Z5324 u60 60) u124 124),Z267,Z267⟩,(R (R Z1464 u76 76) u124 124),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53),Z4270⟩,⟨⟨(R Z560 u76 76),(R Z5531 u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u113 (R u65 Z1705 65) 113),(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z980,(R (R Z5750 u60 60) u124 124),Z980,Z980⟩,(R u104 (R (R Z2078 u72 72) u103 103) 104),Z3617,(R (R Z4990 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5180 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1345,(R (R Z7398 u16 16) u80 80),Z1345,Z1345⟩,(R u109 Z2313 109),(R Z4080 u76 76)⟩,⟨⟨Z340,(R (R Z5379 u60 60) u124 124),Z340,Z340⟩,(R u29 Z1506 29),(R u113 Z2556 113),Z4342⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5585 u60 60) u124 124) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1800,Z3359,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u88 Z1016 88),(R (R Z5814 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2164,Z3684,(R Z5024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5217,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R (R Z7441 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2356 109),Z4134⟩,⟨⟨(R u65 Z447 65),(R (R Z5440 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1555 29),Z2893,Z4428⟩,⟨⟨Z767,Z5645,Z767,Z767⟩,Z1846,Z3456,(R Z4931 u76 76)⟩,⟨⟨Z1091,(R (R Z6749 u16 16) u80 80),Z1091,Z1091⟩,Z2187,Z3756,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5108,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1232 88),(R (R Z6937 u16 16) u80 80),(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2238,Z3830⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5282 u60 60) u124 124),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1421,(R u109 Z2409 109),Z4218⟩,⟨⟨Z513,(R Z5493 u127 127),Z513,Z513⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z3012,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z920,(R Z5716 u127 127),Z920,Z920⟩,Z1957,Z3572,(R (R Z4965 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5154 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,(R (R Z7191 u16 16) u80 80),Z1322,Z1322⟩,Z2270,Z3881⟩,⟨⟨Z291,Z5341,Z291,Z291⟩,(R u93 Z1484 93),(R u113 Z2509 113),Z4290⟩,⟨⟨Z569,(R (R Z5539 u60 60) u124 124),Z569,Z569⟩,(R Z1737 u50 50),Z3319,(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z988,(R (R Z5776 u60 60) u124 124),Z988,Z988⟩,(R u109 Z2122 109),Z3632,(R Z4997 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5190 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1349,(R (R Z7408 u16 16) u80 80),Z1349,Z1349⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z4094 u76 76)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5401,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u29 Z1510 29),(R u113 Z2617 113),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5595 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1815,Z3397,(R Z4730 u127 127)⟩,⟨⟨(R u88 Z1021 88),(R (R Z5850 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z2173,Z3712,(R Z5037 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5232 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,(R (R Z7446 u16 16) u80 80),Z1389,Z1389⟩,(R u109 Z2360 109),Z4154⟩,⟨⟨Z472,(R (R Z5451 u60 60) u124 124),Z472,Z472⟩,(R u29 Z1565 29),Z2946,Z4435⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5656,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u104 Z1855 104),Z3464,(R Z4939 u76 76)⟩,⟨⟨(R u54 Z1114 54),(R (R Z6780 u16 16) u80 80),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2205,Z3761,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5124 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,Z2242,Z3854⟩,⟨⟨(R u65 Z227 65),(R Z5297 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1430,(R (R Z2457 u16 16) u40 40),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z531,(R Z5502 u127 127),Z531,Z531⟩,(R (R Z1655 u80 80) u128 128),(R (R Z3046 u124 124) u127 127),(R Z4550 u127 127)⟩,⟨⟨Z933,Z5732,Z933,Z933⟩,(R Z1975 u118 118),Z3582,(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5160,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1328,(R (R Z7199 u16 16) u80 80),Z1328,Z1328⟩,(R (R Z2291 u76 76) u124 124),(R Z4050 u76 76)⟩,⟨⟨(R Z296 u72 72),Z5354,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1493 93),(R u113 Z2513 113),(R Z4310 u127 127)⟩,⟨⟨Z579,(R (R Z5556 u60 60) u124 124),Z579,Z579⟩,Z1759,Z3331,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u52 Z993 52),(R Z5788 u127 127),(R u52 Z993 52),(R u52 Z993 52)⟩,Z2151,Z3642,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5197,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1355,(R (R Z7413 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2332 45),(R (R (R Z4110 u60 60) u76 76) u124 124)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z5411 u127 127),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,(R u93 Z1531 93),(R (R u52 (R (R Z2652 u50 50) u51 51) 52) u60 60),Z4374⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5612,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u52 Z1821 52),Z3424,(R Z4910 u76 76)⟩,⟨⟨(R u88 Z1032 88),(R (R Z5860 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z2178,Z3722,(R (R (R Z5044 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5244 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1407,(R (R Z7454 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2364 109),Z4167⟩,⟨⟨Z491,Z5458,Z491,Z491⟩,(R u29 Z1569 29),(R (R Z2970 u50 50) u60 60),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5667,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1868 u116 116),Z3489,(R Z4947 u76 76)⟩,⟨⟨(R u88 Z1133 88),(R (R Z6786 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2219,Z3765,(R Z5072 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18433 ok18433)
