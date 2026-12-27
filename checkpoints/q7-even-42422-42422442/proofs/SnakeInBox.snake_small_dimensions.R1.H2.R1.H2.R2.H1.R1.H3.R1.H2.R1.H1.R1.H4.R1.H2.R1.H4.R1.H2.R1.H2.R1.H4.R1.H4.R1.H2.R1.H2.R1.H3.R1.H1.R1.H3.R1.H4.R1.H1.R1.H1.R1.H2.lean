import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s25031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 1130511268005314572) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 7674512145478718750734) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639725)) (node (node (lf 5167489029) (lf 9372080983420424912926) (lf 5167489029) (lf 5167489029)) (node (lf 101716973740181) (lf 1130531059885998102) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 7305739405685070168100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13798732086116386258998)) (node (node (lf 117110136283283) (lf 7527136367765052981292) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 936856485035114564) (lf 1564827) (lf 1564827)) (lf 1728667) (lf 1843393)) (node (node (lf 10551960982613777399822) (lf 116561923440716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 5460875831733246869512) (lf 46734412128261) (lf 46734412128261)) (lf 7315726437) (lf 3391821))) (node (node (node (lf 2483200005) (lf 95667980976156) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510375) (lf 747682759824424974) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 8781388847497343172622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438291503)) (node (node (lf 7527046286980775231620) (lf 105565196386356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 1130500274633703462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 9076861023945032040484) (lf 135804250415303) (lf 135804250415303)) (lf 16577896681)) (node (node (lf 5838921751) (lf 7084369475098456277038) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 1062958374113345606) (lf 8389107757) (lf 8389107757)) (lf 15101304989) (lf 3391755)) (node (node (lf 1351717) (lf 138004547862555) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 7674584199774221926408) (lf 6912925767) (lf 6912925767)) (lf 16443547813) (lf 3539291))) (node (node (node (lf 2617319431) (lf 139648446742556) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1062934733740933134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794705) (lf 6789077440436839301140) (lf 794705) (lf 794705)) (lf 16577880243)) (node (node (lf 95668115988614) (lf 139650862661696) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015642742935) (lf 1130504673351368752) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 9076689898154307928120) (lf 5973401685) (lf 5973401685)) (lf 1908921)) (node (node (lf 5972877333) (lf 9371900848231422787630) (lf 5972877333) (lf 5972877333)) (node (lf 4228309023) (lf 1130537660848177232) (lf 4228309023) (lf 4228309023)) (lf 778271) (lf 3326245)) (node (node (lf 100617059360903) (lf 1130500272620437512) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564335813) (lf 6493893502061884063756) (lf 14564335813) (lf 14564335813)) (lf 15638257831) (lf 3228009))) (node (node (node (lf 13355901063) (lf 7527082316872943042590) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 1130522263658627092) (lf 12282405043) (lf 12282405043)) (node (lf 51133264076821) (lf 7231862349700968775702) (lf 51133264076821) (lf 51133264076821)) (lf 16980549861)) (node (node (lf 1204243) (lf 2080894) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1107982275759226928) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 9076897076931306881104) (lf 761931) (lf 761931)) (lf 16980549869)) (node (node (lf 1302683) (lf 138550545711156) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 1099008061853302892) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15101272273) (lf 3350935)) (node (node (lf 1417261) (lf 1098963530357309448) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 6789194529629104635916) (lf 1663051) (lf 1663051)) (lf 1908965) (lf 3309943)))) (node (node (node (node (lf 1204357) (lf 95667980976156) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 1130517865075179532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 7305586271203111387150) (lf 130305886871693) (lf 130305886871693)) (lf 130307497500845)) (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 1130537656955863062) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 7969876235535350530084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880247)) (node (node (lf 117110136283269) (lf 112161729380396) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056371) (lf 1130531062973005892) (lf 2056371) (lf 2056371)) (lf 6510321749) (lf 3195139)) (node (node (lf 12819095695) (lf 123158993305676) (lf 12819095695) (lf 12819095695)) (node (lf 1459221260487139332) (lf 7674485120582419595272) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7852630117) (lf 3539279))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (node (lf 105015240155279) (lf 1130504671069667342) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436399631) (lf 7674638246268285353998) (lf 5436399631) (lf 5436399631)) (lf 140203773452463)) (node (node (lf 122891) (lf 138550545711156) (lf 122891) (lf 122891)) (node (lf 65424767508503) (lf 1130512369261789222) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 9076861025044543668262) (lf 118211661586583) (lf 118211661586583)) (lf 2023641)) (node (node (lf 118209782145171) (lf 9297978763947629002798) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 1130537660177088582) (lf 12953559197) (lf 12953559197)) (lf 16980353229) (lf 3522833)) (node (node (lf 99517413499013) (lf 698134917183275016) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 7674674271766769500168) (lf 127008023044231) (lf 127008023044231)) (lf 7986815079) (lf 3440993))) (node (node (node (lf 4764852231) (lf 98966650126366) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 1130537656418992142) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 7305649324896429572116) (lf 1728595) (lf 1728595)) (lf 68727329415253)) (node (node (lf 5435940877) (lf 1671244) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651925158) (lf 1130512369932877872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 9076770962947600744504) (lf 123709622509781) (lf 123709622509781)) (lf 2056315)) (node (node (lf 3825377289) (lf 138550143057966) (lf 3825377289) (lf 3825377289)) (node (lf 8523341855) (lf 1130533263338471512) (lf 8523341855) (lf 8523341855)) (lf 17114587351) (lf 3309863)) (node (node (lf 126456052433063) (lf 891797947497889800) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564237449) (lf 6051198665889813790732) (lf 14564237449) (lf 14564237449)) (lf 16577781959) (lf 3195245))) (node (node (node (lf 9195012228) (lf 9371765731446508404766) (lf 9195012228) (lf 9195012228)) (node (lf 16308953267) (lf 1130534358286712852) (lf 16308953267) (lf 16308953267)) (node (lf 51132995510293) (lf 7674638250666331865110) (lf 51132995510293) (lf 51132995510293)) (lf 16443547829)) (node (node (lf 14161191059) (lf 7084333445201925619756) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 1130512370469748792) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 9076897092324469669996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 69826975227999)) (node (node (lf 10478164998020038606860) (lf 9371864823832450269238) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187618913452080) (lf 1108015258960576620) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 843877) (lf 3506497)) (node (node (lf 59926672416781) (lf 698136016963354636) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 7305739392490930634764) (lf 15772246155) (lf 15772246155)) (lf 15906726091) (lf 3219847)))) (node (node (node (node (lf 80273610948740) (lf 116558702215196) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488437388) (lf 1062934733606715404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 6125057700878335901710) (lf 121510062301325) (lf 121510062301325)) (lf 1067481769849749676)) (node (node (lf 95118293049477) (lf 1409068) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 891802896575283236) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 9076689887159191650340) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 954862087049461892) (lf 9371900847131911159852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 1130534361507938372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6241820749) (lf 3318163)) (node (node (lf 12953313437) (lf 138552693194836) (lf 12953313437) (lf 12953313437)) (node (lf 13758931077) (lf 6493920521460625080328) (lf 13758931077) (lf 13758931077)) (lf 6778560549) (lf 3424599))) (node (node (node (lf 11074117765) (lf 9298023790048298139676) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 1130512367651176462) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449665551) (lf 7674674275065304383502) (lf 7449665551) (lf 7449665551)) (lf 139654017663150)) (node (node (lf 385039) (lf 123157516910646) (lf 385039) (lf 385039)) (node (lf 105015777091751) (lf 1130522264866586662) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 7969930285327948841008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577667257)) (node (node (lf 118209782145159) (lf 9298023799943902789678) (lf 118209782145159) (lf 118209782145159)) (node (lf 12684992669) (lf 1130522267685158992) (lf 12684992669) (lf 12684992669)) (lf 6510338135) (lf 3490077)) (node (node (lf 98967590576260) (lf 698139315229851656) (lf 98967590576260) (lf 98967590576260)) (node (lf 15637995717) (lf 7674728314962298044424) (lf 15637995717) (lf 15637995717)) (lf 7449927751) (lf 3539297))) (node (node (node (lf 9597689991) (lf 1294366) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 792718756500865044) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 7674674278363839266836) (lf 14295916691) (lf 14295916691)) (lf 13724936101522781798484)) (node (node (lf 3288440841) (lf 1736788) (lf 3288440841) (lf 3288440841)) (node (lf 9076653868811560468630) (lf 1130522265537675312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 9076861041537218084932) (lf 15101272279) (lf 15101272279)) (lf 2089211)) (node (node (lf 1261056277933637652) (lf 7822239241346715402292) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819292335) (lf 1062977065811017832) (lf 12819292335) (lf 12819292335)) (lf 12986944728738600517712) (lf 3359023)) (node (node (lf 3154485291) (lf 972862740790706184) (lf 3154485291) (lf 3154485291)) (node (lf 15638077577) (lf 6125057699778824273932) (lf 15638077577) (lf 15638077577)) (lf 1908841) (lf 3285391))) (node (node (node (lf 11476770955) (lf 112160789856286) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 792718756635082774) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 8781478923887937257494) (lf 117112149942421) (lf 117112149942421)) (lf 9298262528114529304756)) (node (node (lf 1220629) (lf 9371729710346070769708) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 1130531062167699512) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2056413) (lf 17114783983)) (node (node (lf 12684861581) (lf 7822338327135587500096) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 1130538762775740532) (lf 12953559225) (lf 12953559225)) (lf 1892581) (lf 3195205)) (node (node (lf 97318390292621) (lf 698140415009931276) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 7674728317161321299980) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610) (lf 3441021)))) (node (node (node (node (lf 2483101701) (lf 7084324429206577840156) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 1130538755796418572) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 7305649321597894688782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999)) (node (node (lf 774704907278172292) (lf 1425454) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 1130517866685792292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 8781587017975575740452) (lf 65426780905495) (lf 65426780905495)) (lf 140204310323415)) (node (node (lf 5838659603) (lf 7527082325669036064814) (lf 5838659603) (lf 5838659603)) (node (lf 8389140541) (lf 1130517868967493702) (lf 8389140541) (lf 8389140541)) (lf 6241755165) (lf 3449251)) (node (node (lf 12886196380) (lf 85221681618958) (lf 12886196380) (lf 12886196380)) (node (lf 125908377247941) (lf 8781316786604770230280) (lf 125908377247941) (lf 125908377247941)) (lf 16443613413) (lf 3391835))) (node (node (node (lf 13221798021) (lf 9371864809538799108124) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 972862741193359374) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054862) (lf 7969930266636251168782) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7986913395)) (node (node (lf 783713206178758790) (lf 112163071557696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 1071947981182058534) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 9076734929752535203888) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443580633)) (node (node (lf 963870385950048390) (lf 9298077843139431333934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 1062963871671484496) (lf 4362592311) (lf 4362592311)) (lf 778327) (lf 3490079)) (node (node (lf 1368103) (lf 738675560167014408) (lf 1368103) (lf 1368103)) (node (lf 14027382921) (lf 8781623031379431981064) (lf 14027382921) (lf 14027382921)) (lf 6912794663) (lf 3309923))) (node (node (node (lf 10134610055) (lf 7527055295275178770462) (lf 10134610055) (lf 10134610055)) (node (lf 12886352046) (lf 1130511268542185492) (lf 12886352046) (lf 12886352046)) (node (lf 1089988771796639890) (lf 7969930269934786052116) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16980549875)) (node (node (lf 1225023080049508360) (lf 139652339056726) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4362543159) (lf 1130533260654116912) (lf 4362543159) (lf 4362543159)) (node (lf 1777877) (lf 9002983999846767853648) (lf 1777877) (lf 1777877)) (lf 68727329366109)) (node (node (lf 253979) (lf 112162266251316) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 1108013062084804712) (lf 17114325167) (lf 17114325167)) (lf 1585320401457315920) (lf 3424565)) (node (node (lf 15772000427) (lf 1062934733338279944) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476048404616) (lf 7305649320498383061004) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 197919140266084) (lf 3309941))) (node (node (node (lf 7453250302387237781643) (lf 9298113863140357341214) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 1130511268676403222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 7305658340891777351716) (lf 119311307415701) (lf 119311307415701)) (lf 65428660084791)) (node (node (lf 5704687637) (lf 7527091331768779194412) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 1130537659237564472) (lf 1548443) (lf 1548443)) (lf 2056415) (lf 2089153)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 1581241) (lf 6493884492663606050824) (lf 1581241) (lf 1581241)) (lf 1990887) (lf 3211591)) (node (node (lf 97318390243469) (lf 792718755963994124) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 9076861010750892507148) (lf 59928551661581) (lf 59928551661581)) (lf 68726792233005) (lf 3359103))))) (node (node (node (node (node (lf 1161938600137375748) (lf 86871887822876) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304812884133) (lf 891797947766325260) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 7969660050658608447502) (lf 114912724082829) (lf 114912724082829)) (lf 130307900154029)) (node (node (lf 3020136461) (lf 95669054717996) (lf 3020136461) (lf 3020136461)) (node (lf 99517816152213) (lf 1062934734277804054) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 7674674287159932289060) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13798700558169410289718)) (node (node (lf 99516339626117) (lf 105564659515436) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 1130517868833275972) (lf 2056383) (lf 2056383)) (lf 2056395) (lf 139654889996480)) (node (node (lf 10671546511) (lf 9298113888429124780108) (lf 10671546511) (lf 10671546511)) (node (lf 1459221260487196741) (lf 5534662808028219293704) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 7852597349) (lf 3457357))) (node (node (node (lf 4630683653) (lf 9297942725255005323292) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155303) (lf 1130494775464869902) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 9002749776382260445198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735087)) (node (node (lf 918828892453707908) (lf 112162266251316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 1130504672680280102) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 7674638259462424887334) (lf 119311441649815) (lf 119311441649815)) (lf 16577896665)) (node (node (lf 47832447049751) (lf 7527091332868290822190) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 1130533262130511942) (lf 8389107741) (lf 8389107741)) (lf 14832804045) (lf 3375377)) (node (node (lf 1315106069726666756) (lf 138004682096667) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1468229559387742214) (lf 6789194527430081380360) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 15369543845) (lf 3318163))) (node (node (node (lf 4764803079) (lf 9372080982320913285148) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 1130533258372415502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 7674521155976508391444) (lf 6510223437) (lf 6510223437)) (lf 16309182643)) (node (node (lf 783713206178758790) (lf 116561923440716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 882802294390292528) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 7969930289725995352120) (lf 6510288983) (lf 6510288983)) (lf 1777849)) (node (node (lf 3825393673) (lf 117659421818926) (lf 3825393673) (lf 3825393673)) (node (lf 8523341879) (lf 1130538760359821392) (lf 8523341879) (lf 8523341879)) (lf 8523603999) (lf 3162407)) (node (node (lf 127005875364007) (lf 1130504670667014152) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077637) (lf 6789041407241773760524) (lf 15638077637) (lf 15638077637)) (lf 16577847527) (lf 3260777))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 1130531059751780372) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 7305649325995941199894) (lf 64327403610181) (lf 64327403610181)) (lf 16980549845)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1130538758212337712) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 9076861052532334362712) (lf 761883) (lf 761883)) (lf 16980484317)) (node (node (lf 1269907) (lf 139650057355316) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 1130537662727225452) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15101272273) (lf 3375425)) (node (node (lf 24741897609229) (lf 1130537656016338952) (lf 24741897609229) (lf 24741897609229)) (node (lf 630859) (lf 7674638245168773726220) (lf 630859) (lf 630859)) (lf 7449976939) (lf 3342711)))) (node (node (node (node (lf 1138823) (lf 98966515908636) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 972862741059141644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 7674521152677973508110) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965)) (node (node (lf 95118293049483) (lf 112161729380396) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447573) (lf 792723704772952100) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 7674737337554715590692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114783975)) (node (node (lf 810733704834072708) (lf 9298077842039919706156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1400987) (lf 1062957274601717828) (lf 1400987) (lf 1400987)) (lf 6510321741) (lf 3219847)) (node (node (lf 14966579343) (lf 138552156323916) (lf 14966579343) (lf 14966579343)) (node (lf 11953940565911115702276) (lf 7969633025762309292040) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7315693637) (lf 3391829))) (node (node (node (lf 11074084997) (lf 9297969746852769595420) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 882790748645785614) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747471) (lf 7969786151448175050766) (lf 7449747471) (lf 7449747471)) (lf 139654017663206)) (node (node (lf 122887) (lf 139650057355316) (lf 122887) (lf 122887)) (node (lf 65424633159703) (lf 936839987327189019) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 7674674293757002055728) (lf 135804653068487) (lf 135804653068487)) (lf 2023609)) (node (node (lf 100615985488007) (lf 9371765740242601426990) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 1107994370387132486) (lf 12685058221) (lf 12685058221)) (lf 14832738461) (lf 3424537)) (node (node (lf 125906229502117) (lf 1130480481410842632) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121478) (lf 7969822176946659196936) (lf 126458200121478) (lf 126458200121478)) (lf 7047274567) (lf 3473761))) (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (node (lf 4362477615) (lf 1130538755930636302) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 7674584206371291693076) (lf 5839167571) (lf 5839167571)) (lf 68727329415221)) (node (node (lf 3288457225) (lf 138552156323916) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651925142) (lf 936845489918836784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 9076861034940148318264) (lf 14564384981) (lf 14564384981)) (lf 1024123)) (node (node (lf 5972860937) (lf 139649654702126) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 1130534362850115672) (lf 12953575607) (lf 12953575607)) (lf 14967038111) (lf 3326247)) (node (node (lf 126455515504774) (lf 1130512367248523272) (lf 126455515504774) (lf 126455515504774)) (node (lf 15637979273) (lf 6789068428839538032652) (lf 15637979273) (lf 15637979273)) (lf 16577781927) (lf 3244397))) (node (node (node (lf 1006739467) (lf 7527136360068471586846) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 1130537656821645332) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 7305739397988488773654) (lf 64327135043605) (lf 64327135043605)) (lf 16443416757)) (node (node (lf 12013723795) (lf 7527055302971760164908) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 936849882931986459) (lf 499755) (lf 499755)) (lf 1827037) (lf 14093884496544902398014)) (node (node (lf 10537312397) (lf 138550679928886) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 1130538762238869612) (lf 12953575601) (lf 12953575601)) (lf 942181) (lf 3522881)) (node (node (lf 59926403915789) (lf 1130481581190922252) (lf 59926403915789) (lf 59926403915789)) (node (lf 128656552321162) (lf 7674674273965792755724) (lf 128656552321162) (lf 128656552321162)) (lf 15906726059) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1130533258238197772) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 6493992582353198022670) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930401964)) (node (node (lf 112710479093893) (lf 138550008840236) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915996881045) (lf 936838887815544859) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 7969930278730879074340) (lf 65426915254295) (lf 65426915254295)) (lf 16577781943)) (node (node (lf 954862087519248516) (lf 138550008840236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575925) (lf 1130537660042870852) (lf 4362575925) (lf 4362575925)) (lf 8389369941) (lf 3326211)) (node (node (lf 15100797085) (lf 139652204838996) (lf 15100797085) (lf 15100797085)) (node (lf 15369674949) (lf 6789068426640514777096) (lf 15369674949) (lf 15369674949)) (lf 15906709733) (lf 3490135))) (node (node (node (lf 13221601413) (lf 7822338307344378200092) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 936826793187565582) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449862159) (lf 7969822180245194080270) (lf 7449862159) (lf 7449862159)) (lf 139654017630382)) (node (node (lf 3154370575) (lf 1490998) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091735) (lf 1130531060959739942) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 8707800048277673082928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007273)) (node (node (lf 819742003734659206) (lf 9371810776238875213870) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091053) (lf 1044949469739221019) (lf 16980091053) (lf 16980091053)) (lf 794719) (lf 3359007)) (node (node (lf 125355869642884) (lf 1130484879457419272) (lf 125355869642884) (lf 125355869642884)) (node (lf 13356277897) (lf 7969930263337716285448) (lf 13356277897) (lf 13356277897)) (lf 7449927719) (lf 3162467))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (node (lf 105564995961004) (lf 1130500273425743892) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309215443) (lf 7969822183543728963604) (lf 16309215443) (lf 16309215443)) (lf 13724936101522781667380)) (node (node (lf 5435924489) (lf 138552693194836) (lf 5435924489) (lf 5435924489)) (node (lf 1515577) (lf 1044931880975925296) (lf 1515577) (lf 1515577)) (node (lf 1777879) (lf 7969930297422576746566) (lf 1777879) (lf 1777879)) (lf 2056435)) (node (node (lf 1261056277933621256) (lf 100067638165556) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819292319) (lf 1130533264412213352) (lf 12819292319) (lf 12819292319)) (lf 12986944728738600517712) (lf 3522863)) (node (node (lf 10994736874783114616842) (lf 1130522262853320712) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15638143113) (lf 6493992581253686394892) (lf 15638143113) (lf 15638143113)) (lf 197919140266084) (lf 3482023))) (node (node (node (lf 13624254603) (lf 9298077834343338311710) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 1130500273559961622) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 9076626829067826954262) (lf 134704470319253) (lf 134704470319253)) (lf 2023543)) (node (node (lf 5704425491) (lf 7527082324569524437036) (lf 5704425491) (lf 5704425491)) (node (lf 1564861) (lf 1062950677531951160) (lf 1564861) (lf 1564861)) (lf 1810587) (lf 9408965512754617893054)) (node (node (lf 14832345229) (lf 112163071557696) (lf 14832345229) (lf 14832345229)) (node (lf 12953559217) (lf 5239505895649074839560) (lf 12953559217) (lf 12953559217)) (lf 1925349) (lf 3293509)) (node (node (lf 130304007577771) (lf 738675560435449868) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 7969930265536739541004) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 3473789)))) (node (node (node (node (lf 4630585349) (lf 7527046286976412385308) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 698139315632504846) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 7674584203072756809742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523735147)) (node (node (lf 918820095354028164) (lf 138550143057966) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759956) (lf 1062939682415673380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 9002947946860493013028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204310192311)) (node (node (lf 2080563207) (lf 98967723868206) (lf 2080563207) (lf 2080563207)) (node (lf 4094074909) (lf 1130522267014070342) (lf 4094074909) (lf 4094074909)) (lf 8389369885) (lf 3514795)) (node (node (lf 15033680028) (lf 96767426125872) (lf 15033680028) (lf 15033680028)) (node (lf 117111747289221) (lf 6789077433839769534472) (lf 117111747289221) (lf 117111747289221)) (lf 15906676933) (lf 3440987))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1130522263255973902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 9002947934765865107470) (lf 1712209) (lf 1712209)) (lf 16577896691)) (node (node (lf 86871016292486) (lf 123158187999296) (lf 86871016292486) (lf 86871016292486)) (node (lf 100617327796375) (lf 1130534359494672422) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9076861030542101807152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443580601)) (node (node (lf 963870386419851398) (lf 9371864819434403758126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 1130533262801600592) (lf 4362592303) (lf 4362592303)) (lf 8523604055) (lf 3178789)) (node (node (lf 1324114368627269638) (lf 747682759421771784) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15638143175) (lf 9076861008551869251592) (lf 15638143175) (lf 15638143175)) (lf 16040927463) (lf 3342691))) (node (node (node (lf 11208351879) (lf 7895990176750040891422) (lf 11208351879) (lf 11208351879)) (node (lf 12886352044) (lf 1130512368053829652) (lf 12886352044) (lf 12886352044)) (node (lf 1744981) (lf 9002947938064399990804) (lf 1744981) (lf 1744981)) (lf 16443662549)) (node (node (lf 1225023082331226124) (lf 1835104) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362543157) (lf 1071953478740197424) (lf 4362543157) (lf 4362543157)) (node (lf 1843417) (lf 9076770976141740277840) (lf 1843417) (lf 1843417)) (lf 14020088513050675347548)) (node (node (lf 221203) (lf 9298077846437966217268) (lf 221203) (lf 221203)) (node (lf 17114325151) (lf 1130538761970434152) (lf 17114325151) (lf 17114325151)) (lf 1585320401323098192) (lf 3277113)) (node (node (lf 11745452171) (lf 1130533257969762312) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874094915720) (lf 7674584201973245181964) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 24160051302) (lf 3162487))) (node (node (node (lf 1155085) (lf 9371900839435329765406) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 1130512368188047382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 7674593222366639472676) (lf 134704738771093) (lf 134704738771093)) (lf 69826975162455)) (node (node (lf 46732801187861) (lf 100067101294636) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 1130538758749208632) (lf 2056381) (lf 2056381)) (lf 1826971) (lf 17114603713)) (node (node (lf 10551816850382935736334) (lf 138551351017536) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581233) (lf 6789032397843495747592) (lf 1581233) (lf 1581233)) (lf 1990891) (lf 3260743)) (node (node (lf 130304007577765) (lf 1130500272888872972) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 5534689832924518449166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429788191944845590572) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 7526983236581629083676) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1130512367516958732) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 6051207674188580175886) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590605)) (node (node (lf 5167620109) (lf 98967589650476) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573477) (lf 1130533258909286422) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 7305793448880598712356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13798732086115580952630)) (node (node (lf 117108525670533) (lf 9298023798844391161900) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466539) (lf 972885282054144068) (lf 1466539) (lf 1466539)) (lf 1663131) (lf 3162371)) (node (node (lf 12819095703) (lf 9371900864724097204300) (lf 12819095703) (lf 12819095703)) (node (lf 1459212463857246212) (lf 6493893499862860808200) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 7047258181) (lf 3359055))) (node (node (node (lf 4630814725) (lf 9371729701549977747484) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 792718756098211854) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436432455) (lf 9076536752677232869390) (lf 5436432455) (lf 5436432455)) (lf 13503584176538450182190)) (node (node (lf 1171471) (lf 116560312827956) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1130511269750145062) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 7674728331454972461094) (lf 135804250415255) (lf 135804250415255)) (lf 16577896633)) (node (node (lf 100615985488019) (lf 7896026214343152943150) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 1071965573368102982) (lf 12953559221) (lf 12953559221)) (lf 16980353237) (lf 3457297)) (node (node (lf 1315106070263537668) (lf 138005084799003) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 15503909063) (lf 7674638242969750470664) (lf 15503909063) (lf 15503909063)) (lf 1892455) (lf 3375457))) (node (node (node (lf 1543626759) (lf 94568603549726) (lf 1543626759) (lf 1543626759)) (node (lf 1450033) (lf 1071941932995690510) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 7969669061156398088212) (lf 15101206733) (lf 15101206733)) (lf 9224480056519836713138)) (node (node (lf 1006739465) (lf 117661435084876) (lf 1006739465) (lf 1006739465)) (node (lf 135801968320663) (lf 1130511270421233712) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 9076734934150581715000) (lf 6510288981) (lf 6510288981)) (lf 15638143161)) (node (node (lf 5972877321) (lf 9298122879135705120814) (lf 5972877321) (lf 5972877321)) (node (lf 4228243487) (lf 1130531064315183192) (lf 4228243487) (lf 4228243487)) (lf 15101321431) (lf 3211559)) (node (node (lf 127005338427527) (lf 882790748243132424) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027366537) (lf 7674485122781442850828) (lf 14027366537) (lf 14027366537)) (lf 16040911047) (lf 3309929))) (node (node (node (lf 1122313) (lf 9371756724247253647390) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 1062934734143586324) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 7674584207470803320854) (lf 48933972254741) (lf 48933972254741)) (lf 16980549813)) (node (node (lf 10134659219) (lf 6641611587432091074604) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 882806692436803640) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 9076861061328427384936) (lf 778323) (lf 778323)) (lf 9335178535360133824700)) (node (node (lf 1269899) (lf 112162400469046) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 1108015258624950299) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1843417) (lf 3408193)) (node (node (lf 26941055082509) (lf 1107970729612066824) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 7969786150348663422988) (lf 15772262603) (lf 15772262603)) (lf 7449960523) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 1130522263121756172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 7969669057857863204878) (lf 114912724033677) (lf 114912724033677)) (lf 1135037413930598604)) (node (node (lf 112710479093899) (lf 116559775957036) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 1130500274499485732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 7969885242734605287460) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 954848892909928580) (lf 9371864818334892130348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056363) (lf 1130533261996294212) (lf 2056363) (lf 2056363)) (lf 8389402717) (lf 3227907)) (node (node (lf 105014031999119) (lf 139651667968076) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295867589) (lf 9002650693891923230728) (lf 14295867589) (lf 14295867589)) (lf 7852564549) (lf 3424597))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 1130511268139532302) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449698375) (lf 7231952417295469838350) (lf 7449698375) (lf 7449698375)) (lf 1144045712696983726)) (node (node (lf 3154370575) (lf 105565330604086) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 936839992360697894) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 7674728336952530599984) (lf 122609976533143) (lf 122609976533143)) (lf 16577798361)) (node (node (lf 118208171532423) (lf 7527136368864564609070) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 972891874627551259) (lf 12685058205) (lf 12685058205)) (lf 16980353181) (lf 3375389)) (node (node (lf 125905692565637) (lf 698136016694919176) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382981) (lf 8781478916191355863048) (lf 14027382981) (lf 14027382981)) (lf 7047274535) (lf 3490145))) (node (node (node (lf 4764917767) (lf 105563719991326) (lf 4764917767) (lf 4764917767)) (node (lf 4362477613) (lf 1130485979774369812) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 8560027921910960783380) (lf 14430150867) (lf 14430150867)) (lf 68727329300565)) (node (node (lf 5435940873) (lf 139651667968076) (lf 5435940873) (lf 5435940873)) (node (lf 9076626847213796245654) (lf 1130517867491098672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 7969930296323065118788) (lf 14564384981) (lf 14564384981)) (lf 1040507)) (node (node (lf 5973155861) (lf 9372080992216517935150) (lf 5973155861) (lf 5973155861)) (node (lf 12953575599) (lf 1130537661385048152) (lf 12953575599) (lf 12953575599)) (lf 17114587295) (lf 3326251)) (node (node (lf 126456052375686) (lf 936833943771676680) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638143185) (lf 7674512144379207122956) (lf 15638143185) (lf 15638143185)) (lf 15503777959) (lf 3309933))) (node (node (node (lf 80396297311661228071944203) (lf 105563719991326) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1089971177462849682) (lf 1130538756333289492) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 102762974726248130400632852) (lf 7674674279463350894614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461525)) (node (node (lf 14161207443) (lf 95669054717996) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1130517868027969592) (lf 516147) (lf 516147)) (lf 1810643) (lf 14093884496544365527102)) (node (node (lf 12684861589) (lf 139650191573046) (lf 12684861589) (lf 12684861589)) (node (lf 1581247) (lf 1130537662861443182) (lf 1581247) (lf 1581247)) (lf 942183) (lf 3547567)) (node (node (lf 90673421238059478307651596) (lf 698139315498287116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 7969822179145682452492) (lf 1679437) (lf 1679437)) (lf 16040943819) (lf 3391869)))) (node (node (node (node (lf 872488965) (lf 1277980) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 1130534357749841932) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 6789140487533087719438) (lf 130306960629957) (lf 130306960629957)) (lf 9298226494919463764140)) (node (node (lf 112711552835717) (lf 105564793733166) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 936838892849070116) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 8560226089090658467876) (lf 65426781003847) (lf 65426781003847)) (lf 16577650871)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 1130538759554515012) (lf 4362575917) (lf 4362575917)) (lf 6241820701) (lf 3350935)) (node (node (lf 15101075615) (lf 9372081013107238862932) (lf 15101075615) (lf 15101075615)) (node (lf 14295801989) (lf 7674512142180183867400) (lf 14295801989) (lf 14295801989)) (lf 15638241477) (lf 3277145))) (node (node (node (lf 11074183301) (lf 112160655638556) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 936833944174329870) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054918) (lf 8560117990604973473806) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1144045712696983726)) (node (node (lf 96217938911371) (lf 138550679928886) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 1062940781927301158) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 8781587024572645507120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007257)) (node (node (lf 963857191810515078) (lf 7822338317239982850094) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091037) (lf 1044949473161969744) (lf 16980091037) (lf 16980091037)) (lf 8523620447) (lf 3408159)) (node (node (lf 125356406513796) (lf 698140414741495816) (lf 125356406513796) (lf 125356406513796)) (node (lf 14564335815) (lf 9002947931467330224136) (lf 14564335815) (lf 14564335815)) (lf 7986798663) (lf 3195235))) (node (node (node (lf 11208302727) (lf 94568603549726) (lf 11208302727) (lf 11208302727)) (node (lf 11879694508) (lf 1130504671472320532) (lf 11879694508) (lf 11879694508)) (node (lf 14430134419) (lf 8781478922788425629716) (lf 14430134419) (lf 14430134419)) (lf 13724904574675183108148)) (node (node (lf 5436219405) (lf 1753174) (lf 5436219405) (lf 5436219405)) (node (lf 35737953558581) (lf 1130531061630828592) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272277) (lf 9076861042636729712710) (lf 15101272277) (lf 15101272277)) (lf 2056427)) (node (node (lf 1269787) (lf 7527136372163099492404) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 1130534363923857512) (lf 17114325175) (lf 17114325175)) (lf 1585320401457348696) (lf 3244337)) (node (node (lf 11745468587) (lf 1044920334828765192) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766020804) (lf 6789140486433576091660) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 197919140266084) (lf 3178869))) (node (node (node (lf 11476787339) (lf 9371864810638310735902) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 1130504671606538262) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 7969930271034297679894) (lf 121510599237781) (lf 121510599237781)) (lf 69826975260759)) (node (node (lf 3557007381) (lf 98967589650476) (lf 3557007381) (lf 3557007381)) (node (lf 1548467) (lf 1130533261190987832) (lf 1548467) (lf 1548467)) (lf 1827027) (lf 2089213)) (node (node (lf 14832607389) (lf 9298077853035035983936) (lf 14832607389) (lf 14832607389)) (node (lf 12953526449) (lf 5460866824533992112136) (lf 12953526449) (lf 12953526449)) (lf 1990885) (lf 3342661)) (node (node (lf 130303739125925) (lf 1130493675819008012) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 9002947933666353479692) (lf 59928820162573) (lf 59928820162573)) (lf 68726792478797) (lf 3506557)))) (node (node (node (node (lf 1409392645) (lf 94568469331996) (lf 1409392645) (lf 1409392645)) (node (lf 91276186993368266130636814) (lf 698140415144149006) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 7969732108252646506510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826438324271)) (node (node (lf 918828891447050372) (lf 139649654702126) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 1130533259848810532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 9076734923155465437220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372058511608756486326)) (node (node (lf 3691241495) (lf 9297969756748374245422) (lf 3691241495) (lf 3691241495)) (node (lf 8389107765) (lf 1044943975603830854) (lf 8389107765) (lf 8389107765)) (lf 15101305045) (lf 3547567)) (node (node (lf 15033958558) (lf 138002668584987) (lf 15033958558) (lf 15033958558)) (node (lf 1026937276964839556) (lf 7674521149379438624776) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906676901) (lf 3473755))) (node (node (node (lf 1006706695) (lf 9371900838335818137628) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 1044920335231418382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 9076734911060837531662) (lf 6510223437) (lf 6510223437)) (lf 16443662515)) (node (node (lf 95667109314694) (lf 1572928) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 1130537658029604902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 7674728341350577111096) (lf 1777753) (lf 1777753)) (lf 16443449529)) (node (node (lf 1543675913) (lf 116559910174766) (lf 1543675913) (lf 1543675913)) (node (lf 4362592287) (lf 1071971070926241872) (lf 4362592287) (lf 4362592287)) (lf 6376054815) (lf 3195173)) (node (node (lf 1324114369164140550) (lf 1130494775062216712) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14564253833) (lf 5534662810227242549260) (lf 14564253833) (lf 14564253833)) (lf 16577798375) (lf 3178857))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 936833944576983060) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158341) (lf 8781623037976501747732) (lf 64327135158341) (lf 64327135158341)) (lf 16443662517)) (node (node (lf 1225023082331226120) (lf 138553498501216) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1405158271937331252) (lf 1130534360165761072) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778333) (lf 9076843033735778336848) (lf 778333) (lf 778333)) (lf 14020088513050675216444)) (node (node (lf 221195) (lf 9371864822732938641460) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 1071986464089030764) (lf 1581121) (lf 1581121)) (lf 15101321425) (lf 3359035)) (node (node (lf 15772016811) (lf 1071941932593037320) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874766020744) (lf 7969732107153134878732) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 24160051300) (lf 3252619))) (node (node (node (lf 3020005387) (lf 138549069316126) (lf 3020005387) (lf 3020005387)) (node (lf 93091568025198314593337364) (lf 1130517865746268182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 7305703376888051138596) (lf 121510330671253) (lf 121510330671253)) (lf 69826975031351)) (node (node (lf 99516339626131) (lf 9297978762848117375020) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 891820488761327684) (lf 1564851) (lf 1564851)) (lf 1728715) (lf 2072801)) (node (node (lf 10551960965571011592206) (lf 139650862661696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 7674476113383164837896) (lf 1613893) (lf 1613893)) (lf 133056612319460) (lf 3293511)) (node (node (lf 103915728511117) (lf 828747552983023628) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 6051198666989325418510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13429720636300764741676) (lf 3473791))))) (node (node (node (node (node (lf 1138821) (lf 9297870667660967264284) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 936833944040112140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 6789077437138304417806) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590573)) (node (node (lf 5167751181) (lf 100067101294636) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573461) (lf 1130534358420930582) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 7674728330355460833316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880279)) (node (node (lf 117110136348821) (lf 9371810775139363586092) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466523) (lf 1130522266879852612) (lf 1466523) (lf 1466523)) (lf 9224371956932425629850) (lf 3187075)) (node (node (lf 14966579351) (lf 117661435084876) (lf 14966579351) (lf 14966579351)) (node (lf 1459221259950268420) (lf 6789041405042750504968) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 7047258149) (lf 3457359))) (node (node (node (lf 9463472261) (lf 7527082315773431414812) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 1130500273023090702) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747527) (lf 6789194530728616263694) (lf 7449747527) (lf 7449747527)) (lf 140203773485231)) (node (node (lf 3154239499) (lf 1474612) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508519) (lf 891803996086911014) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 7969930279830390702118) (lf 135804116164807) (lf 135804116164807)) (lf 2023657)) (node (node (lf 118208171532435) (lf 100067235512366) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 1130534361642156102) (lf 12953559213) (lf 12953559213)) (lf 14832803997) (lf 3490065)) (node (node (lf 10773348927599370608644) (lf 138005219033115) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14430036103) (lf 7969786148149640167432) (lf 14430036103) (lf 14430036103)) (lf 7449944167) (lf 3408225))) (node (node (node (lf 2617368583) (lf 95668115193886) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 1130534357884059662) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097868) (lf 7231862348601457147924) (lf 15034097868) (lf 15034097868)) (lf 2007157)) (node (node (lf 3288457229) (lf 123158993305676) (lf 3288457229) (lf 3288457229)) (node (lf 7010591510958326464662) (lf 891809493645049904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977364) (lf 8781623057767711047736) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1108019664322756792)) (node (node (lf 5973155863) (lf 9371909855430677545006) (lf 5973155863) (lf 5973155863)) (node (lf 8523341871) (lf 1062968269717995608) (lf 8523341871) (lf 8523341871)) (lf 15101321375) (lf 3260711)) (node (node (lf 100067236438150) (lf 1130511267736879112) (lf 100067236438150) (lf 100067236438150)) (node (lf 15638143173) (lf 7969633027961332547596) (lf 15638143173) (lf 15638143173)) (lf 16040911015) (lf 3342697))) (node (node (node (lf 73733) (lf 100066161770526) (lf 73733) (lf 73733)) (node (lf 12282388627) (lf 1130533258775068692) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 8560027923010472411158) (lf 64327403610133) (lf 64327403610133)) (lf 16443547861)) (node (node (lf 12013707411) (lf 6715398563727063498796) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 1130511270958104632) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 9076870070726705397868) (lf 778315) (lf 778315)) (lf 2089087)) (node (node (lf 10478164998020038606868) (lf 9298077847537477845046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047669808) (lf 1108015261108060268) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1843409) (lf 3473729)) (node (node (lf 59926672416805) (lf 1130538755527983112) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 7231952416195958210572) (lf 13758980235) (lf 13758980235)) (lf 16040960235) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 112160655638556) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1130531059214909452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 9076473702282449567758) (lf 130306960662733) (lf 130306960662733)) (lf 1135037413930598572)) (node (node (lf 112711552835723) (lf 123156845821996) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 882795697320525860) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 8560181053094384680996) (lf 65426915254343) (lf 65426915254343)) (lf 17114783927)) (node (node (lf 954862087519248530) (lf 116559775957036) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056347) (lf 1071964473856475204) (lf 2056347) (lf 2056347)) (lf 6510321693) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 9372081008709192351820) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369609413) (lf 5534689829625983565832) (lf 15369609413) (lf 15369609413)) (lf 7852564517) (lf 3359063))) (node (node (node (lf 10000375941) (lf 7527136358968959959068) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 891797947900542990) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449862215) (lf 7305739393590442262542) (lf 7449862215) (lf 7449862215)) (lf 131407344877742)) (node (node (lf 253967) (lf 116560447045686) (lf 253967) (lf 253967)) (node (lf 101717107957911) (lf 1130517866820010022) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 7674737344151785357360) (lf 135804116066455) (lf 135804116066455)) (lf 16577798329)) (node (node (lf 118209782210711) (lf 105564793733166) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 972891879123910736) (lf 16980091061) (lf 16980091061)) (lf 1826911) (lf 3391773)) (node (node (lf 125906229436549) (lf 1130481580922486792) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253893) (lf 9076626821371245559816) (lf 14564253893) (lf 14564253893)) (lf 7986864231) (lf 3514795))) (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (node (lf 1369129474381430828) (lf 1130494775867523092) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 7674638249566820237332) (lf 16309199059) (lf 16309199059)) (lf 68727329169461)) (node (node (lf 5436219407) (lf 117661971955796) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651826838) (lf 972874286937866288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 8560226106682844512324) (lf 15101272279) (lf 15101272279)) (lf 2072827)) (node (node (lf 5973155849) (lf 7527091336166825705524) (lf 5973155849) (lf 5973155849)) (node (lf 12953575583) (lf 1130538760896692312) (lf 12953575583) (lf 12953575583)) (lf 1843297) (lf 3457325)) (node (node (lf 1035927981531652230) (lf 1130517864806744072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564335753) (lf 6789077436038792790028) (lf 14564335753) (lf 14564335753)) (lf 9076870068535266164902) (lf 3244399))) (node (node (node (lf 9597722763) (lf 7822338308443889827870) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1130494776001740822) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 7969822184643240591382) (lf 119311307530389) (lf 119311307530389)) (lf 139104664330421)) (node (node (lf 7748434236364146507923) (lf 9297942734051098345516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 1130522266074546232) (lf 516139) (lf 516139)) (lf 1810635) (lf 115457101795695841518534718)) (node (node (lf 14832345237) (lf 9372080996614564446262) (lf 14832345237) (lf 14832345237)) (node (lf 106115557171377) (lf 1130538762373087342) (lf 106115557171377) (lf 106115557171377)) (lf 1594336947366314084) (lf 3178821)) (node (node (lf 97318390292645) (lf 1130484879725854732) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 8560117989505461846028) (lf 59928551710789) (lf 59928551710789)) (lf 16040943787) (lf 3416479)))) (node (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 1130537656284774412) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 7231862345302922264590) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413527748780)) (node (node (lf 112711552966797) (lf 112161863598126) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 936838890701586468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 8707800041680603316260) (lf 47834326425623) (lf 47834326425623)) (lf 140204310421719)) (node (node (lf 2080563219) (lf 9372080991117006307372) (lf 2080563219) (lf 2080563219)) (node (lf 4362575901) (lf 936857584546742342) (lf 4362575901) (lf 4362575901)) (lf 8389369933) (lf 3416479)) (node (node (lf 15101075613) (lf 139654889193596) (lf 15101075613) (lf 15101075613)) (node (lf 15369543813) (lf 7969660047360073564168) (lf 15369543813) (lf 15369543813)) (lf 15638241445) (lf 3359067))) (node (node (node (lf 13221666949) (lf 9298077833243826683932) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 1130517865209397262) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322848423588385046542) (lf 7674728318260832927758) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1990771)) (node (node (lf 96217938911367) (lf 139650191573046) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 1130533259983028262) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 9002947953457562779696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007225)) (node (node (lf 963870386419851410) (lf 112161863598126) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 1130531063778312272) (lf 1564735) (lf 1564735)) (lf 6510338079) (lf 3440927)) (node (node (lf 1026919682631049348) (lf 1130485978969063432) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15638077639) (lf 9076734907762302648328) (lf 15638077639) (lf 15638077639)) (lf 7986798631) (lf 3228003))) (node (node (node (lf 13355786375) (lf 6641611579735509680158) (lf 13355786375) (lf 13355786375)) (node (lf 105564995961004) (lf 882790749048438804) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309182611) (lf 7674728321559367811092) (lf 16309182611) (lf 16309182611)) (lf 13724936101521842143284)) (node (node (lf 5436219401) (lf 138552827412566) (lf 5436219401) (lf 5436219401)) (node (lf 3825655861) (lf 1062946279485440048) (lf 3825655861) (lf 3825655861)) (node (lf 15101272277) (lf 8781623070961850581072) (lf 15101272277) (lf 15101272277)) (lf 2072701)) (node (node (lf 237595) (lf 105565196386356) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 1130537662458789992) (lf 12819226783) (lf 12819226783)) (lf 1585320401457348688) (lf 3391797)) (node (node (lf 11611234443) (lf 1130531058946473992) (lf 11611234443) (lf 11611234443)) (node (lf 972891882010476680) (lf 7231862344203410636812) (lf 972891882010476680) (lf 972891882010476680)) (lf 197919140266084) (lf 3195253))) (node (node (node (lf 13624270987) (lf 116558836432926) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 882790749182656534) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 9076861016248450646038) (lf 134704738771141) (lf 134704738771141)) (lf 69826975260727)) (node (node (lf 5704491029) (lf 9371756731943835041836) (lf 5704491029) (lf 5704491029)) (node (lf 1548459) (lf 1130534360702631992) (lf 1548459) (lf 1548459)) (lf 1827019) (lf 2089185)) (node (node (lf 8117414155484147122316) (lf 9371864829330008408128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526449) (lf 5534653800828964536328) (lf 12953526449) (lf 12953526449)) (lf 1925351) (lf 3162439)) (node (node (lf 103915728511141) (lf 1130494775330652172) (lf 103915728511141) (lf 103915728511141)) (node (lf 59929625468997) (lf 9076734909961325903884) (lf 59929625468997) (lf 59929625468997)) (lf 68726792478765) (lf 3539325)))) (node (node (node (node (lf 4630618117) (lf 7527055294175667142684) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 738675560569667598) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 8560027918612425900046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735143)) (node (node (lf 918828892453707914) (lf 100067638165556) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 792724804284579878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 8560262117887677497380) (lf 122610110881991) (lf 122610110881991)) (lf 2023669)) (node (node (lf 5838725143) (lf 9371756733043346669614) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 1130531063107223622) (lf 4094009373) (lf 4094009373)) (lf 15101305037) (lf 3383707)) (node (node (lf 15033958556) (lf 138003205521435) (lf 15033958556) (lf 15033958556)) (node (lf 1630279) (lf 7969669054559328321544) (lf 1630279) (lf 1630279)) (lf 16443547845) (lf 3490139))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1130531059349127182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663629) (lf 9076861011850404134926) (lf 663629) (lf 663629)) (lf 16577880275)) (node (node (lf 95668115988618) (lf 138551351017536) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418967) (lf 828759098861748272) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 7969885253729721565240) (lf 53332287348821) (lf 53332287348821)) (lf 1908953)) (node (node (lf 3825393685) (lf 9298113871936450363438) (lf 3825393685) (lf 3825393685)) (node (lf 8523358271) (lf 1130534362313244752) (lf 8523358271) (lf 8523358271)) (lf 1040479) (lf 3309861)) (node (node (lf 10847144912193109417990) (lf 792718755695558664) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15637995657) (lf 6051171644292049518604) (lf 15637995657) (lf 15637995657)) (lf 15638257863) (lf 3211625))) (node (node (node (lf 11208417415) (lf 9297942726354516951070) (lf 11208417415) (lf 11208417415)) (node (lf 3691405331) (lf 1130517865612050452) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 9076861015148939018260) (lf 46734814781461) (lf 46734814781461)) (lf 139104664576213)) (node (node (lf 1225023082331209736) (lf 2064508) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 106115288719541) (lf 1130537658700693552) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 9076861048134287851600) (lf 761939) (lf 761939)) (lf 14020088513050138345532)) (node (node (lf 1286299) (lf 116560312827956) (lf 1286299) (lf 1286299)) (node (lf 11806208975238779568176) (lf 1130534364192292972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1843423) (lf 3391803)) (node (node (lf 1053937981860438154) (lf 1130534357481406472) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044953874766004360) (lf 8560027917512914272268) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1908967) (lf 3277175))) (node (node (node (lf 5167489035) (lf 139648580960286) (lf 5167489035) (lf 5167489035)) (node (lf 101716973740197) (lf 1130522263792844822) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 7674638258362913259556) (lf 134704470204565) (lf 134704470204565)) (lf 13798732086116386390102)) (node (node (lf 117108525670547) (lf 9371765739143089799212) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564843) (lf 1130512371275055172) (lf 1564843) (lf 1564843)) (lf 2056403) (lf 2072769)) (node (node (lf 10551960982613777399830) (lf 9372081002112122585152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042086981) (lf 7969624018563054534664) (lf 55531042086981) (lf 55531042086981)) (lf 1876069) (lf 3342663)) (node (node (lf 130304812916909) (lf 882790748511567884) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 6789068429939049660430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127639757) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p25031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60c2da8043074612346c74e6585560b3c3908e1d9c3a1df2731c5b50086032c0688c1b17b6398c3be87a30e921c840dd82a30556084c6b28c649cc70b3c6328e618306376a253c4a70a0d397e25281389cbb1d143f48771028605246328c4b01ca00bc0b58e3f0219396e10980bc9cb338846414e0d805e032c7068c1a9caf05ac017809a9cab163464d42c3880a141a15ec2bd05860c42342c6851929394e3b087e28f6b1fa43da856e9ca31e8c3f047118e221dca3edc7e70fb51a1635f8c93029e1a12727c06f017907c6017816b00e207c404c4e4d808237562db8dd49c970adc0e64e4980360e22723c5e70c5d39162468e43854604e2342c6c119051a060ee83108adb1a142b686809c83006c70b47218b7206f2036c72100d938fe22d84790712321a71ec01b1c770f1c6434e398306306a71bc215037538d60a28c649c67053c6414e3182d600bc6dd4e2f8b6a123c1d14e2d8c721a0a2eac5d50e9537ee01d805f00b231ec6fd8c1a9c57129471041fd83fa07c41884e298296312a713c1210745389605380029c4734f43bc4e218286319270fc291022138763d18748813b386c2ec8c970b0a080464384170139386e2c085d89c33085c0dd4e178b1a118c1c44e15830604da25cc14f192512de25b84f50971384e22684b49c2311941c44e0f805e38360b58de29c170aac15045d58ec21f1c2ea4e09875e17642c28c86859f16d424c83a2830f061c6f842cd859a0bf41674e07854e06f46e585da9c0b002400281329c07001409a42a18b5a012c0de429d85420bd414e4d3b80c634ea09dc02700d2002c04e41378276003409b4e01806206c230bc0e50215184e30b85730c251d3e222851f084507b63658517010e36dc2fc81ed0fe61f4c3a74dff8b5617626fec7431bf702c40dd4df983a2087a6fbc4710a0d37d603780989be70d441634df181ca04d26f7c287021537b607281109bd701bc05c4de980de02726f3c5cb039d36be1a68dae9bcb02f40eb806f041d378e037809a9bc305940af809a889f113c3224ddf8ef237763f487d69bb701bc05d4dd98502042a6ebc1d70021375615381bc9ba7013c1d14dd184c20c423e0c5c70af91d563e087dd0ea9373e2eb8dcd8376372e31887bc9b1b00346c647ed83aa08e23c6c7e50f1918fe2be86d30c7e141a38bc7ed0e2e1e9c2aa4dc98fce1dda6e3c4f30a0a106a6e2c585070d370e3178dc183aa0c426dfc2710b0e00840d24dbd8b0a17626ddc0e50219028e1ab80c0813f027c00380a29b6736cc2aa4db98a460e3420d4d7f82b20d0408e817e816705641a280b3030119b619d8d7e8cbf19b432f857c9b6f0c842fc86de9b6b155c6d9c3651b631eb43d787689b5f0754128823e8e331b3c29286630dc9044e24e87190e6d043e0878009022536b60158dab8b4236a614781b48e17000c38587089b4f17b41f54da180c236826d2c5570dda368e3fc87a48e571f943954da1895e17241d54d9f86b21bca6cec5a70bb5366e2c381a29b330ad40e64d978b82072a6cac075045a02e26c9c6830ad617626c8c1831b1f04d46c6c00f0175362e0ce85210331362613483109b0f148c20f4d858cd61b1a6c1c261059135ee0c18d7b0171360601b81109aff0c641b24d7d806e11fc0884d7b801e04d26bcc7e70f7935de07281389aeb0dec2b3819c8de71b44379475b8fa21d6a6b9c373062135c601c80109adf11342834d6d8b3610541ce47d99ad21762388c7110fb135ae5238a450a0d35a639e87be9acf1e8c3b94d658306358e099800f01711cf63f4873c9ac3060c05f4d5f81ce0c423fec035052a04423a0c1830ff91c5638a874080f3059403c4221844608841884d5d9a520e226adc7d10f291fae03b80ba8e671fac3994d5987560f6a6abc5c50b9a08ea6aacd271449351e6a387328e3f1c7c3994d538b3a184236dc6cb0db51ff605d800f02651e1e3fe87869aa3179c3154d4f8da2073c2e385cb0de535362e581cc9a9703ac0994d4981ca04ca6a3c7fb0f49351608280ff0021350e29184829a8317341d54d3f8b9a073a3c2c7fb0f091f2e3ee87ca9a7b1fa43b84d3b8b9a07323c7c7fb0f1d34e639387a68e3f1c7c3d285569a6f33ec3d347eb8ff61faa3c9c7af0f251c6638c87909a6b1dcc3d1873e9a670c9c68a4d31800234be2c28d2d870e34ae2ec8d298ee21fa43df4d2782c2059405d4d258bce183a3acc7590fca1fc2691c1d5047534862bc857b0c55347e2b885730c55347639887f49a3701ec2f98d149a3304241cd848a9a2f1fe43f54d1583aa0832689c7430fce1dba688c6cf0666182c3724d018d963402687cd0306c51cbe3b287278fde1cba38dc76901b61c6c39347578fde1d5a201c4030a0d3436225849c9a1703c432384849a130984683c1d506560c42682c1570a36059a681ccfb0ec9340628d86dc8c671cec318c7e70e85030631885770c6502fe05f800b01811dae40083610e3b1c743b547538e3a1d4a3d9c6cd0a7e1bb2383c7070f6615ba3fec7d30ff91d463fd875099ff03940084cfd889a121267dc7ef0fd933e63b18cf78ff61cca67ac7ff0e731ebc39c47f98ff61fe2679c32b041133c61b28cef8ff21fec3b147318e361cc21b4c5330aad0d9e1b482e906cd33b60ab850f062e059a2adc3e5083115662ad84dd0ab133ae16c833906cd) (q (ReplayFast.packedGroup 6 0x160c64b8c9b08fe0e746b682c285172e8424581c7051611bc64e85a908ee039423e80611d1e35dc63d82a3008206f43a587610f8e35f223ec48b013a3a6223bcba1013a38a4649446f8516071c0b88c7f17422a6454a82b906de312c0728d77026e002c0028059030a306c749816b1bb207f404c436f813a324c0a58ba085173194100c09d192605145d041c7813a38cc649416d8402096a079c47d1bed02760b88c7f1742122c54c8a95013a03cc246849f0942128c64e8c65007e050c64181c71b2631ec03185cd1a76072c15682b1044a04f4110818f18960dbc0b68198838f0a8c1558d3b18f503ce04e8ba108de3a44237809d1742122c1458c6500c211dc64e85a9038e312c00b8d9118361af464d85830bb21ef43f3874301e617342e28c7b1932086c0dd40f3838e312c0308d9918f6122c1d78e09190e1efc3de85850fd21f9c3b887090e860e240dd80f31c49071e030848b1aee0a8c15a8c7b038e06f2145c46f09160a2c63d85ad08ee327470581c78e961d843e381c70bb111de358846e85172e84237809d02e231fc54c8a9500c6173469d81cb075e04f415b82ad0442321c6258c9d003605b43b9828b021d11be6418e59013a01842378c9d174205241d78c4b190e37c400d81830ee611d460d446f82e231fc5d0846f008200fc01e8c7b18ca306c1128de688df02745d0848b0292050c6258c6500c203946f883af0272060c64382a3058a306c2c2801b18f63a4c2d68e5d0379061e2d68e72813b2e842458c8b0b56010c04e8187091a1f841d141c78b0611ba0c3cc8b013a2e84021848b030e327464a8c65038e31ec23b82a30e421af43a58c9b0ec21f1c7254477974204dc3f2877d0f461f1423b8e931c711f965d08043091616ac6c78c1b1d2611dc3de87e71bf911de2458e4b1bfe326c2c28c8708ee00cc3f241c79916027464a8c6502e231fc15a805f1ca2071a6c7c0591b1d32560c38c9d191602745d0804309160b3c3f0c77d0f461f14725846f8d7a326a0c3cc8b0d6202765d080430916320c0c38c7b192a319404e84a5091a32741538d92813b320c0c38c7b192a31945d08043091616ac0b88c7f0292312c237800b000a016460d8dfd1d2635e404e446f81ca122c72f8df10e96060c3b08c1b0f8e3a4c6ff8e551c610aa62e18e46830f320c5d08043091616ac0b88c7f030e12341d1877d0f461f143f0846f193a392c6ff8c9b0ad616141548683190e3194151847700be071c11281491836312c23ace311d2511be5d081871c56320a0c3cc83174205c463f8a99152a38f4632805f0292312c0728df1030e04e41a981830576306c749802f03fa05ac718809908ea11bc7454e93818a2f6a6f3c05f058a379a728c225044e306c2188c988fcb122c2d58dff1c3615fc7288c9682e32e8424581710fca123474d8c8b1d2a3a4471a8c7b028a319403084af193a052c6258d9305463a4c6a44d938b5a06f43a587610f8e1f8c6c94e359d1e38d274dc48b0b56010c1d1877d0f46053c0a2814b0f8a320c6328c4b01ca392c64d829101a22f6c0178e2182d6042a3f2c48b174205c474d8e951d2205146328e8f18f616b43f2874b0ec21f1c0a58c4b01ca35f66de85d9190e160c64d82911af91f9624585ad0fca38841d54e339c662e8274dc48b02e212f474cc5d107b93a5e24883a29d2b2e84719817199261b0c0b84e218b9a171463d8e19193105c60b88c931742320c7108c8302e22e840a1814918ca312c0308df11d27060c0658c1a8fcb122c031805d18f63a3460d479b89d21e463c887e50f353a46020803f18f63194747c2b51a753a362d68e369c43128c7104e8b80e6141a731c05d075538362c28dfb8b4e175a0b8cc931742122c64580431c1a1ac435e8c9d1936392c3de87e70eee0b3c6328dfb02e231ea706cba1190605246498ba11916320c0a18c651896383471880d117b5383624584791caa321c7068dfe9c97160c6ff4dfb891616ac3de87e70e8637ec7314d958b96392a1b8c5e70de218aa119c5e90a0d05c615a805f15322a5406580d118362f6c0c18d651a963654119831102e20dc40cc4e0d8036122c2c287bf0fd21dc41c383ed01a238345ed4e3f80c635023b9c48b0b5238fc3b987a30f8a3822255cd291bfd129e25584a69ca701042db8e529b4b14d46d247c98fd21f223eec58d08d619523e7c7dd0f9d3a260f4858b07f217f26b1c72103760a8c1098d629d0f060c09a4e5f809e397a742c0071cd11d763fd875d05e139666328e3d990632560a18ba08d5b0fb473644b98792321a245cc9509161b0464184b900a631941e98e848973320c5d086ad097138ee086838d01351ab6641803b1c7a396402f805918f6306c35686b9193a326c0628dd517b639742c68e3a9cff164c2f386109c7f395471f42a5854a1c82729cdd50c721a0c729874a8d0b1a54166448b8d0a2e8464a86c11cfe320a243c48709da122a737c04f1cdd3a160a38c929d071a5425b4e81828239ea73fc3d31cfb324c0a68e7b989639e601480689cbf1c846ea82a31cbe327273bc4fd09ee12c273ac02700d139ce15281bc9ca3105c1ce42a98ad615a424c82cf05521df472886829cab11e423d8e55190d39c61458281062139be7178e1d1ba917f62f185fc9cdb05ac04d4e6b82d60662734c1830175399e1128d969b1f) (ReplayFast.packedGroup 6 0xd541884bd1930e1c1423a8c6107aa10a45e84c8586f6096263cc54f0335319e1bd825a97a3323c63c8c850b5a011c5e8858519020dd40648bd918f6174c63187bd18ce18c4644c1bf04260962633c2ab0d623242630c3c908523232624c37704b12f462c285d90f7e1ef469e8bd10fde014c73a8d6c930f1c1423a84bd07aa00b46248c11183e306468480490e12301424883a30efe37243a587bd030e3054034800d087e174c4c38583071a05046118bfd05223602626cd210d39312638284bd07aa00b4034800b001a014c23a80c91a3205042148bd9189205ac71d4c478e4e33b25e8c0470c62061c68c470588ea015c3828c111cea03245e847058766015c23a870517bf307c60b85ad0b0a39d45df8d2b0fdd2f762e283aa97af012c0c34bc98f7e174a382c3b300ae0ef423a8e750e0a327c6448d6517b91c1602b8e75008e2f5c6238bc918ce2f7c035801f07e61c1473c8c4c8e0b038c23287050ede0e125e4c0570b5a36f422f87bf1a7a1fbc73c8bc8988f39e46238c6097af015c73a804717ae363c0648bde9b1f16b42c28dbd08be2a5c3df82a31a7a35dc6c74bd780ae39d45eb4d8f8fde2f22641cc83184135f60b5810e9af70dbc2ec4d798b0a37fa6b6c42917b135962d687e697af03245eb4c47988e05046444d5d8b0617623f7c01f0fdd1abe3578c25055638b26a6c58d071134fe69483829a5f06f470e83a29a3310a46314d118b0a11da684c5ad0b72323a680c1471919327613180ee9937388c1d14c99890613f420d45dd80aa1f422b4c5dd0ad2176a64bc1870e161d1264ac7bd0ba5324e2c18a96991715340c74c8787ce01e25e9c0cf01922f4a641cdcb1b7931fe6de858500463572610c0471d191fee2d681ba8fdf0fcc6e247e98b0617723f3c3f3003e34ba3efc2a30d391f4e214842718411f4611387bb8b8e072a3dcc5ad1c0d12b601787e888ef16b423b43218b5a12b2100c5ad040107b619081ec8f6f01646b247af80b235ea3a0c0590e811eb602880688f470a9c72947a1809e3992152c04f05491db60738dee82f71b2c6db41678a4634620abc15702cd05660ac817a830305640c0416982ae05a20bfc15902fd05f60ac817c8ddf1b3437746eb8d9a1baa36ec6cb0db91b7e36586de8ddb1b3437647298eda1ca23a6c7af0e991d863d787ac83a71d840e947138ec21c4a387c7a30e1d1df63d1877c8f071f4c3c147258fa61c92386c7ef0e190bc63f782f080db1fbc03647818fde1e023afc7fb0ebd1e7e3e887de8e0b1f9c382456f8f7615ba3cec7b90add1e663db856e89d31e8427447978f3a13a23afc79709d11d363cf84e88e1b1e6427442f18ebe0bc20e9c74d03a5000e38680028e0b1c14001470f8e1e000a389c713000531ee0298e748e43013c390444f8da6113a632c5410165312e02f8d9881df058c07746458da619120bbc15f02ed17c636a85f0831f05840c746e58d9e1b9260dc3231a01071e02f81c697b7016c7334ba180c634fa3f2c5291a210126024804f1821122e18282ff059111d62458c8b08ea02743f280530092306c7428068891702743f2805309163a3c64183bd1cf92a66137861689171f9463d809d0766321c1de8c9300a639ec24585850b5a34ac5494a978b5a17540de421180aa08940e5420b84160bdc1084a958d2a1b1a3f2c09d152a324c3f2809d152a324c632804d077a322a54ac09d152a01547408c64952b319463d8a9519260504625804b08ea0274014805700d12a5604e804b0fc92a4e011846e8fd305ac085800f01311f961de84748ee7179c3064475813a122c2e884750ee6319402987c780d200b41ea47c5830a04ca3cac0290e111dde2d587951af237fa3b9c48b191611d464985ab013a17442488141028e0e8c6258c830efa00a43d180690f8a0f5400685d30b06326c23f8e1e88eb1b0c23a47438b5637fc3de87e70e861ddc71381bc8e13014c03444b986a2342223ac48b08ea320c38484bd191616ac04e8a9715261dcc1008dff189604fc1b784b888eb31ec23a809d0f22312a3b8c05500d111d604e8c7b00aa122c3e384750ef21fa43b886c3192639d45ed801d08de321c3f0c02d00d111d604e87c3193a01542458c8b0b560e8c167848d18ca0ad423a47c7813a0154641813f18ca071c3e347d7830602e23e3cc9d19060534649848b1916027435a8c9b04ea392c31c87bf0fd21f5c3ee84b88f8701546ca474b8ec21d2a3cac7430eee06f472283a28f23015473c478b855a0c423b9c709013a122c2d585d90f7a1f9c3a1818718ca014c0728e5e8e1302742458585097112b66ce82171b99127e034847d800e02f223bc2171b9d11d604e8139001201a2234c5491b3d117e0118dbd1a5211ba161c0230e8a1d2c3f487610ee21dfc161436f80461efc3de87e90fce1dc43bb82c3870e0e241d1846908be14e41f1828b89d21e4424e42018baa37520e3c2c51a9905c63f7878a813b2e8423b8c7b0082122c23b8c7b0b5a11f40e3828b091a0274649817118fe2e841b78c4b0402319425484af095a018464e8d930546352423a8c8705861f0c3e8879506ea060c60d8e931c6205ac22d819f0a9e131a23ac48b0b0a006c6de87bf0fd21dc40c183891836116c23a447788fa071c04e8c931c6a2e82237c5851c210b0e01b848b15322a542ec8e1b0afe))) (q (ReplayFast.packedGroup 6 0x5ac7368df5081a07e466f80d719751ab6037801d17761ab46688d4119be10341e08e6d19c6052c62f4d41884e339a356cce7189233942d385851a5601bc3568c4919ca16141c383ed1cda317c6248ce50b0a00745dd804319ce169c5b28b69027a35ea356cc4919ca161467385a71a322a4c1c386ad18bd346669e87bf1b7934262c8838703460fb40f08de88f2f0e241c3851108960ffc3c187969a0316cc70c4ced82d637d264fc59719230a340da427384e6324264dc6b319d1325e2c883869923163c0d24c8f803a2eec70b814f19d21aec6654c8d8c6237240dd87c70426358463b4c8987ca17c2641c2610595320623284c68faf01643eb4c49803a2eec3608ccb0d7e312263ec18318ed0a4600e8291177531ee0a58ce298c7332c624c14f19c5309609e8c768523052c1484bdb803a2eec0a1813d19960a3462f41f783ee0a240d846c58b9a072a148c6c519c5011609e8c5e803b011400e83bd19a90076022801d0b560a4200ec045003a0a461e98ce4803b007465d8bdb052201540288ca9187e1754610429197b6309402283cf0792337c66885d705221ef46548631009e10a40dd8c3f0426393a612c045184a0f3c66f4c2597f2007406a8cba85231f9c1488bf897b701142c28bda984716840da4c1f80aa108a60ec26106a20b2a60cc4eb0969305e2b881b2982b0cac68a4271804a1644708827117bf1dd438a81a488df09c4665406b80561c22022cce3003a32ec0228013005a00ac014802719a2328462f8bf908ca079426340458e12011466a805708de2f7a022cc1519c631dc2488c3f008a007465d806b19ca16ac1d1877f0e96305c71b8ca8982f31dc2488c3f008a01ac67285ab07461de469e8055182e337c1e28cd1152639e462f4c17987e00740678cba80d701ac61f4c1588de2fe4602c0270f59131e2c881a31a6a0e22237c4c7187e014463b8ce3003a32ec06a8cdf07720f141e88e7919aa33446728c5f009a124400f85ab193611ba5fec5ad0bbb1f646cd44c7803a031c65d42118b82165c0e681cb036a12e40d940e38b4606d200ec01d1952084461f85dd19ce038c2188cd48523015473a41bf8b4606ca071c01d1952177467381bf18be0ecc1de83bf19a2338c67285a708bd00761088c3f003a3394035c3d1077e0a42010c1f9036500762d684c719c6084461f8047037e317c0108ca100562ff4665845f19a2168c0d981f917f201ac00e870918ee038c64b4bfd842230fc0df8c5f004232842d680471b5a33a42c185d90f7a18c40dd8213189100862d680470042161c5fe8dbf1b36332c0f085d70f7a18c40dd821304a70dd41294bfd8b5a1f621bbc3771995131e1088c3f077a0f3c148ccd50852337a0dfc29119aa06fc1de8ce2852306fc67183cf19be08442148c3e837f00a40df870918ed06fe0148771195206fc66a805707660efc1dc8bfd19c906fe0148771195216e460287c70efe1d2c3bd8d5b00d200341ba8491042230fc02281bf1912153c01482a305ce0a442638ce908b6118c0868cd102d60f1460a8bf8837f30141ba81bf033930560648cde980b051c66541bf822a00a43b88ca90b72084461f804516d62d9c73c800d0f8e1dfc3a5814719960dd412c819f04b6084c1ab81d5066205ac0df818f0486083c18882a30a9a3484146826c8fc30144211421184221f845edc3c919a11f8610887ad077a0f4c1e78cd519ca337c2d58c048423338c60a8c5f042233945ed8ca90796334401184650f5a001c0158ca10b2201441df838918263352108c21119c6305462f845f19a201443f04c1580a239e2108c5a50b5a08446544c13977e1dba608ccbb0456393a602c0270fce2fe25feccdf19a216142d685d90f7e34f43f78bdf9cea2fe25e9c5ad1905108e0158068883b1074277842297a318c45df8721001e390a5dfc5b9009e18c472d81ba8f7708d43dd47d386a60b2a0c3c7bf1a7a10fc6e24049809201540c387d31a8230623e9c1870092015423a8069004e2efc06a8c130fa21f4a3e3c04d1d2d1c363df8568830f012402a8475030e0efc73a80c91ad91c162aa870d0f4d061e5e88187077a012423a80551cea1c12357c269089d176e0ee857c830f012402a81870f8d0a9623f839c854315dc3064187809201546a0404988ea061c5e98c1118262f7c60c80490b7203545df8c7b180a0a9460e83d30792307c60b8dbd0f7a18c46e48e2705410a965e98187182611d406a8bbf18f630146088bdf183216e4024849107461dec3bf879f0e96176c60f82a50d5d176e5e98c1108ea061c5ef8c190b72012460980d5177e31ec6028491074637243de85da97bf0efc02b83b317bd2f4e5e88bd297b3153c0ce4bd388ea061c5e980cf18f92f4e02b8e7517a5261e2408110870b0fc46e2418788ea061c1e983bf0796261c6088c1d1832305c02485b9070a301424883a30ef61e7c0a386af982a1abc35d8c22870b16e40298c7b0e122efc004801300520fcc09c8bfd054611941c2876f0c6206fc10987d30b7618bc723825904aa17bc1b9820e930f11d4214898697a310a423a4987830e0efc1e9898718f6318c68086c11901261e0c383bf08ea1c160648bd8830f11d4382898717a2304460f8c1d183234241e48049182e161425587ef177e31ec2e98c050f7a18c46e48187059e30543588c2498c3) (q (ReplayFast.packedGroup 6 0x8ac62f825308dd063666a8119036e1ef40c6803f0316073c65485b9079a175c67241b799aa00fc0c581cf195237242dc801d1776010431881bb04261c841d18d61024231da0c6cce319aa06340f88ce5023200fc0c581cf195216e40db8c9483e300745dd8045194200641e18cd1036e1dbc64741b7807e062c0e78ca90b7200745dd8041191906366718cd519be046401f818b039e32a42dc801d1776011465080190082035c65d8c8d04561cec12a81e1034504660228ca10b0e33942c78c9a808b07c401f804519aa17141d584d30232317c0fe8ce9003a2eec01f818b039e32a40228cd5031a33942c185ad006a338c2ec87bf1a7a390466885a3036a0a346b2418d806a00745dd83bb193e318a08cc1f1008a335401f85c5075600745dd814b19c6128c612404583e200fc0c581cf19522dac5b3822719ca165c0db8c5f023208dc0228c7706e609fc147828919d20dac0d98dd706220634159813286d700745dd80170316001c01c836b19a10dce08c801d177606dc62f8017044e33942cb81f1007e062c0e78ca9036a001c01c8cd10d7633a41b5cc130585011600e8bbb036e011211bc119003a2eec0db8c5f044e33942cb803f0b76062c0f88b6b16ce00240da827f051e0a24612800f01da19142be85ef062208dc0c680c2823300745dd81b70232317a161c46b1a9906de1138ce5007e07c40c581cf195200d464f81b701ca16e400e8bbb0082062c0c18e871a9212341518d2e844f07c400e8bbb007e062c0e78ca90082089c66581b70292317c0fe81831a9233a41518c92844f00fc0c581cf195216e40f8801d177601041138bdb051a0a3c63b8c5f19d20dac0a5858306ee358c00e8bbb007e062c0e78ca90b7207c40208b6516d20b0c6688039036602fc6ed822b1829089e0c5801d1776089c63b837318be0dac0a58ce30d5a1af467446ad98ee00fc0c581cf195216e400e8bbb00822d945b4858306ee06d401c8e0519a20a8c16181bc86ef16e42d18cd106eb11ac63f437383e200745dd803f0316073c6548041006a03940da857f0eed089e00e8bbb007e062c0e78ca9008204f462f8035044d07c600e8bbb007e062c0e78ca90082001402e805919aa31dc0f88ce517b6089e0da857f0e8507c60c5805918ee00142cb8bdb0369073e02d87ba836f073c665418b987e00745dd80cd19be159c0c58ce3003a2eec61f80cb197603145fc822702d600745dd814f06ee067a0c5cc3f003a2eec0628bf9044e032c65d81f102d600bc0668cdf0316334400d8b6b16ce158c0cd819f069e0dcc18880e70eda04340858ce908b609bc141858d07122f7c650418b987e00745dd818b19ca0f0c6a0418b86ea2fe4113818b195200745dd8c3f036e032c0668cbb19be05ac206809f03c207e4650801917f906de1ba8bf9044e00dc2bf85870b063284674829508fe06dc1ce8097021d18f62d685d886eb30fc00e80c51775089e00e8bbb18be089c08c4291806206ca113cc5f003a2eec63d829119ca089c65d801d1776005c0c58ca9187e00f406280cd17f2337c1ba8563033e0f0466884470b0a0fb404b838704ae1dbc10986310ff5104625183aa844f00741138bba86df00d464f42ad8c7a09b20c5c01d1776062c65d8227819630fa0fec0350b420a540da41f78b4600e41ce41ef80e6369a0efc5ef03bd073e63b801d02862eea0c5cc3f007e089c2e3801d17762dac5b380c517f2033466f841118ee017c62581cf19960b0415d814903fa317c12b81f11ae504660a48cca807f00fc63b801d1776062c5fc80d3018a034466f8c3f1976060c6ba403f803a2eec0c58bf9189233945b58b67007e0464650813d02862f6c0a280d3018a034462f8ccb19c6337c61f8cbb006a158c1ba819d036a06c40fb82e7031215fc0f782a306222a5c1568ca8823331246728ce70b0e169c00e8bbb03162fe40698cdf06de33542ec807d807e00543df87bd0e7a37246cd83a3023201f4385436f803a1ab45dd418b831600745dd803b007e00f463b8e61187d062e1b78cd5003a2eec0c58cbb0196035c61f8cdf00de01747348c770d5b0ed40a28ce283173124672818b1942161c6b6836f19aa339c2d3801d17761ab466f80cd0bae30fc3df87bd00ba1cf43188d9b034a078413784ad18be04f40a4836b18ee332c6f58e8f1ab51ab66248ce5031632842c38d6d06de335400e8bbb082231dc1d68cd10c2e317c0a5814919c61b0c6654617805e05ac718861708b609bc5ef8388882300745dd813d028a050c62f8ce3199605ac2b1840386ea067a0c5c36f19aa00745dd818b18be100c61f814b19c603341da8cde8807062c62f836f19aa01746ed836b803a2eec09e8c7c83170dbc66a836b187e00c402e806f002203a45b58b670d5a337c6ed806f1cda062c208840286d7363c1b58cba9b1f00740658bba86d72dac5b381f902d607c4256829305062f6c1888c7706d606140cc4d7b84361fea6b6c36f19aa00745dd80130032006c00b8ca119a2317c1d686ad19bd35960a78cca8d5b00745dd80cd01ae30fc65d816b03f237d21b7c01d1776010c6738c4919ca169c5b28b690d5a00cc0178cd118be16142eb8c7f08ca04f41b74d5b84261fec65446ad99ce1ab42188c3e9a83033466f47978b0a1e5a356c06f003a2eec35680190036005c6508cd118be) (ReplayFast.packedGroup 6 0x33fe1158a1099d3053c5794ce7817235325aeca111a4e350256bc025156b325c3ba8715034508ae019840d1bc102e605c8a41045610a4590422b84560ecc05c8cfe93e3058c0b28063002118ce013809a845710ec2798505083202e452089f1142237840138ce88173339c54d89f1142210ec28284f302ca05846ca8ad71ab607846d3805d1b3202e45858419042608ac11280250b2237845ae8ab5004e16cc4ec80410c66068a6d3cd9515ae05846d3822b017d369e590842716b936664f88a110066058c0b2805d0021365667389f1142210ec18582f9048a08246adc50502be13cc0b2809f013200cc20c4ce793e2284421d850502c613cc0b2803119ce27c45088d5b148236540678ad69b2b00c40af81651b29356e4f88a110062057c0b28d5b15ae36560fc80989ab7014406b89d899ff2904674c0cd13b1339e6b884191bc127c64f880d313b127c606489f1148133960a28a8294e336a40da828d0909281e2a181809407017467249f180a2349a4f4cacb167a340455649a98a360c8c36f49259596109c563485b99f20d8a362c0630d891bee6ca84b48717171c723421994e208641c580c7019626a21c5c21914e209c41c589a913d2339c02c89f102be05840a28ce914150e2e10c8a7102be058406a80d10716273210cca7104e2014c02b80510df6216c67f82191406031c517485b90b627a406a8a3490b7031c0678a068df727c40638a1c843329c413880511ab6014c27d850100ae12cc0af816103360664180830b00aa08e418384911b320b1c37d80c10432216c08e89249b33057c0b08d989ab7282c0638a3894e309c418584fb060214040b089f91ab6289406280c9137e2b2c029805500ae33fc5388239158e2b3c2598491015e02c442d4d5b80a201644df8a711ab60514567427184e2057c0b0838a9b330de40cc4d938b4e1f9a138cd9904e2349c6c980cf13d1364e6c98d989b1f0c2c1808d8e9b33281c13880c71a4e28d26c9c0d504e1364637089e099ab349c6b549fd99aa27f26c7c23b19c927fe00a801b13fd35d60af8161033535ce11f81ca9adb0b8414d46338c6606ea4f9c019002a27ca582cb05076a2bf26b2cd27143d34262e18370953f010c1d1480f82c6057c01a810c8573179c3e04271901e0ae455f8d09101e0ae455f827119750e2e2b3819a84e300b4015802915862a2c1388a508573203c1c58ad302c605846b6813305460ad415c8a9f15c232ec6b18a971ac201043df89bf1a7a35926b6ccbb101e29c46b68029028229426b6ca71028a26fa6b2c02d00522b0c5498a50901f0e2c5698cbb1ac6004c56789f90a0a057c2798d65005a00ac0148cff15862a2c5288acb08361fbc1f987750e2a069407a880e9acb2b3c4fc8d5b137d358e2c28587158600e45454d618b5217626adc15f02c2034c6748aca8717058c0b2838b002134260a789be871727e41c589bf1a4e0314512438b9a120e2c35f8ace87172b0c0158a8b0b2200a452882f90616081c4fc815f09e6140425e846509060f445658dc707e60e2c04188329a131afc01689bf006e294440dc14b159d0e2e545815f1036004c0148a5101ea057c0d3873f1ace34241c54d4d99fe2ce26a0c0c5148134be0a58b469a1303dc40d4cff82be0584674c5630335339e06880d7140d2a9e1fc8386818728bc0618aa695cb05940b080c3846a030a3e6c7cd1ace0e1a53bca7715ca0ad47024c3f8a6e30fa55cc0411a0108666738219042a2ae2673c50509f613cc2808a21042e35aa672c16502c2030a671c33d06c5337e693823899ab053c5054cd18d661b92665c04f08ed32ee0b18165002132a608f817c811302240b44ca18b3616642404c9f8a961a5409784b499371b542f68506992b143c1bb4c93824e04b40084c8f889a132c2414c8d87be0f5c2df83aa990b143c2364c7d8a1e11b469c855498f711042998c778a1e11b4631cd390aad317e05784410302351c2ac47298e521ec2626c09302ed312627e84f7096930fe0c08c259a8e1552236c31f010605a2120c44b098211b211ec1ef0a0d07b612082ff047907460e8824903d91fc622a80ee8f1b1e343f84c138692150c37642538b3a06ca10fc21f04a610e23c1c0f10f053046320804497fb1d4410f417b8a2e05ea3c6c78d08d92fe60e08df297b70cfc3754bbb863a193c36e4237846e12725b5c39f09612da6130829a96cf13dc20f436186c22d9668186de86e70c741b986dc8393171c0e447f38ff21bb23ddc2070f2716740da4787889a12ca3c1c64705351db61f184388eb3016c00847538fea1d842a8474d80c235223a2c5c318991d0e67a81808d5b17cc106446f8c461bb21bbc0f502ad0dce3ac827c86d71bb43c3843885131d343ff42558cfa1baa129c7530f1108de3c987fe844f0fac28341f18fe61e0c1ff41b7840e0764306418d822a19cc165418b80b233fa08cc5b903750116073826c807f0164743401d807e062c08c801d177601146508019039e32a4020818d19be0edc1d683b519ca3344671814b18be06dc109822b0ff632ec3a280d11a7a1cf45fc802f1a1106de0c5811900ba00745dd80bd00de2fe40688c85197506360c5805d007e00745dd80d301ae30445fc4119803a2eec0228ca1003200fc0c58119036e1cec0d181a503c209bc0c68cdf01a6035c5fc8cbb095a)))) (q (q (ReplayFast.packedGroup 6 0x6c49280a1151d249603e83710f2f057c0b280c2813b0dc403e821904a6027410c83cd0f2e206c0b087dd80b6376a3cbc30b0602058411d80bf1035027610c83cd00fa00f42c985e70f2e18343078413040a027403e84130b76179c31782130fba08d440dc0d710351f7603e841307da010c06b8aad14ca04646898c96813b019406b809c8f2f01f410c837102be059404d860b013110b603e815f02ca026c04c83ed03c20814545859115690f3601e86bf085a0f3403283d7043201f41b880a08eeb094c10c442d80fa10b42098218885b0dc421643cd879a0174512837100fa03144fc80cd04a62b2a1e6ccbb06e30014138802f06e2294401e81490fb90dc6002803d06160c041e685c106e235cc0028715885e09c21b8c03d079a1704002827100fa164c2f383710f810f361e6800504e201f401e8593124a00146c780cb14410f36002803d00fa06e41e687151b1e0014138802f01961dd40a58a388e2b0014138859312490f3638a800504e201f401e8593079a1e5c492c5e70b7615f41b8c5dd06e227623cbc1b9000a363c0658a2f146a109c5224715800a09c401e83b7077600bc38a80d714b91c560a580d7165d177630680950c1d08ae0188010807b00f410c8ad302c208ac00280cb1bb628f2115c07d01ae094c59a41558066028620b8de0807b0864032807d02be059401e822b0bba004c00d801914ca055405083ad040a02722eec22b007a086438a87970bba28441cf89f1006600bc5808a5702962c122eec219007a1c5449289f1006600bc01885dc924b086401e822b0e2a1e5c0b18165124a35c41d68475167a2b2c5568587133124966938ac3019628aa3cbc07d14ca00146f04715845600f410c807d0e2a001402e825312491c563cb803d0e2a284603e880f86160c0466f880e8e2b1e5c2c2822b007a086438a8acb133600bc528814b076a2b3a4cdc25300f91c5669380cb14421c544ccc04108ed1e5e115803d04321e5c031830b0602349c11f86c48f2f27c4018802f00c62b943ba8797124b2b2c40dc0cb14691e5e03e815f08260ed404f81e10f2e032c40d4797943e320451c477594a2032c50d47158a0a13ec279850119a917760b08a8f14ae161c58785a70bae1efc39e8dbf027a29da217c1611bb508ae115800501ae03346aa422b84560864216807d02be059406b80990bba34d438a442d9bc20862115c21900fa035c21741558c2e2a3a01ec2190456055401e80130036035c541807c807b019403e815f02ca00f406b809b04a602643cb81e1040a1dd4216809c8f2f0fb46e28a648187081404c403d80fa001401780c30f2e0fb401e8d3d1b8a035c53240c3806200bc00281e1007a1cf46cd80cb1ac900f601e816302c21de406580c30b560e8c2468d27026a286c09e8a1c8187349c517403d82ca05840218041007a030a3cbc15f013d05560aa8ac68e2b0fb420b8dc51585177603e81e1040a366c545442f82be05945204155808601f40af8165148201f40af816502aa026c04c83ed082e07841028ac31b8a2a2c3ba842d8e2a366a0aac5ab133601ec0aa815f006600c46b18ac3151610b404f81e11b361cec39f8dc91ace0e8c1c383e30a7210fc3cb442d80662b0c2d5807d08262b2c0c38dbc8457086403e822b158e2b6c021842f002610b2217cadb04a62492216c5ab133601ec03e815502be00cc0188ac31516109c5658413013e07846cd873b0e7e37246b383a3085e10b43cb422b80fa141427d84f30a02032c06b822b0bba35ac59e8a1104a517762d5807d02be26645328de1013e004c019803103c22a3c2c385dc933316ac021807b02aa058400d8e0d0b0a1efc3de8d3d1b920e1c1d183ed085e10b46f08797000a376c4cc422b80fa057c5928b170826094c115809f002600c457e81e1152238346b48d9a95073784532c413082e2c02520c013003600645618a8b082e08140504a11800a349a4ecc3070a021b84322462d8426179c378862c901f179c2e2862e8c2f00c430b47dd8d822afa3b7c03901711c4638887dc8c2f167410281b284a7104c6f0410b8b8618ba05cc1fb04a501f605c8b390c2e27641dc8b2107a22d4403e8b0b02162a6c2c884ab01722ce430b89d9079e2d1c03e8b0b02162a6c2c8802502c6057c1c48e1108b62994014810c8c2f057c0b08617168e066c05c85631671185e6728617148201646934617818a284403e8b0b02162a6c2c880250c2e2a62085c10b00562764002803116b9042e05c8b3902162d441e883cd13b22d1c3b7836f19d11dbe0858b5101722ce41e68b4707a22a644ec410b80fa02e459c84f30a022d844ec83cf0216120440780b916722d844ec83cf168e01f458583b9164216ac2c2816302ca29940118e110ede37243e38a8300a60042085c0b916722d844ec83cf168e36b4579810b029a2992085c16302be0a540854b6181722ce40b1816516c22c841da8011168e01846724b6180ca174403e839f19ce0f6a03ec0b9167233fc05c8b39078a27641e08b4700fa2a660a58a6480fb01f454d803901722ce41e289d907822d1c0b1815f029e042c1468af280fb34bc532803701722ce41e289d9002a34bc53283c316a2161c1d68b210b56057c6a08b611c961efc03e873d15062a640d24d419a5e29940b1815f08fe0432697c0b916720f144ec83c11a5d) (q (ReplayFast.packedGroup 6 0x22c256bc3190db92b4e34d86f2959f14fc3754acb84c212e41a886d50f2d1e0e1958783052d2b1e3148627140528e651c8084958718143724abf86b218a411d85cb139128ae370820e83930d6c2a681c914562722237c53f08dd2ad619e89cc900326c44004aad99ea05fa0c6c4c1031a05fa54dc4ed09fa1082541c727049a2a0a54cc6df1a3a09c2548c4eb16cd2a3e36a81d906212a2e19581ab0cd20a624f4c54313d127fe04b89fe95071d941b24a7782c6098c6834a578a360c8c52b815694cb178433486c6944302dc5104a5d8206313252bcd1d1835294631c8710847b05cc04b823c948b017c0e54a4181fa040c0084a3d89d605da51cc72f06c928d667c8180945f0cac1828283040d28ae6f38d4f00b608aa512c30505ee0a62510c0b50021287e1ee840b07b5287613286448e231c441614a1b85320a6c01a81b2942310841e0841e88d31a342344a0b84c60042501cd0704ca15f2407c523071a203c24049ff8a5605da4fec617053d223e126888e93f308ec4f8823e93e7176c18849f180b607324f6c265062127a6056818090b7216c6bf49e19bca278402e83dc93cb1c24115435f99f20d7a4f0c0511bc92776019839c93b3104c22349d587be0f5402b83aa93a3025c0cf49cd815e15040c047fb8a461fea4e4c54d06b61bca4e2c10702ed26fe314857c84ff09fc10749bb849619b24dcc1d919111f4e26c87d2936b0ce468749b18e3a0d8a4d6c331012e08324cdc71d06c926661a98310804300c40104925824614f40bf480f89fa10623fdc19f0656041c04b81768fb3136408387d3871a121a3cbc57d0eb2070c1644783860a083a3bfc6490f691dd6105820f03aa09623acc6890d2615f239dc2610fa51c563668da48c7716b470d462d8a66317a263c66b098d0c0629883008c4b169c70d453b8b06358228cc53d19510dde18d83768a0b01046bd415d80463842036c15d00d9022618f80888983150c260425586860952138c32304e113ce2898bba8587008c16142cf8b2e06d2026c04d059d046614381188143167c05041bf807206fa044c519011113a60828176898f09840838d6c89830d2437544a38646146c3938cfb02ae1e0c60d442f8a2603dc191815684ab14ec12a442d862a09341af40858a32021220accb1028a31a2202c5350aa90f36298850f0aa90eee5068a0b0a0d044e089817e871714f408f817e86e3130c2ac436f8aaa368c3754301897e3432154c3e30a2213a2152c23b047e01bc3ac42718a3605a2129cc0f091e3032042c08502d108ae1ad8c8a8433101420a8506834716ac2c28dff00361efc3de8d3d1b920e242608a9e82ab178c312411981ce0ab2085c0410ff5030e2c28d2b1c81028601b82a480fb00942c88388807b014c6bb403b82c6059411540198b8a18aa00bc54f0e05005600a8019002e27344df803b019e26b200bc03b002e005400c89d1043201f4185815f0602104c01e8239014227244f883ad002600bc01889c5136226e404f846503c2131a050c0150032030c4ea807d043216ac12980330141030e03e803b06160c0401e823f0bce005400c82190826005c4e885930c2e0f0c73f860d137227140f08025098e118c6c8403d807a030c6cb80c3002a006401d89ad002e274410c89d5021627742d38431139227c41d6802f138a117c4d8410b81860e2c03e40c3807a005400c803b135a005c4e889bf00fa26ec10a80470186272408c87490efa10c471789dd05522792061c9bb137e0eb440789c513ba34441db89d4807b086403e800504a500ee10c807d0e2a0014129801500321c5402e89c9002e274402c89b500b626ec2dc803b00fa27342138e970f4227743bf89e50e96170c31681188033042c13881611bb6042c13880c300fa1e5c6f0841706de05940af809903c20fb4129803d013a0062085c0c3002e01f427d850100ae014402984b304321dd46f08797082e01240b2815f013207846f083ed079a02762c88ad6802f005c1de809c802f027400a807d02be08641dd83af13aa27142c2810b13e2004c0178031136226e40d189e10b32005c3df8e0d0bae27742d485e70f8218ec4f240179a7a1cf46e2801707da078404f410b875e27141dd89d5137e26ec2d68bd31b7a26b43de805d0c62042c2e28a030756084c25181bb009626d2085c05d1b1d027635f815507920f3c061809d15a62c7459a810b1a4e033c51e410b80a210a451e40c3800a009c138409d813a01f40af81650186086204ec21900fa0c2c0af84fb060214040b28099013607841f6860306de0dc401d805500a2014c04e8239021612ec024858715ae0f3657e8b01085228aa1b8c15f02ca026c1f6809903c20dc42c28ad71a4e00621b8cd2700790dbe5458ac3004a10b20aac6bf002a01f410c89c913aa0dbc0aa83d886df16ac00a82190782028605089c483470b0c13b8bde8143161403e841302be094c04f803103c226e43ec8016813b028403e815f02ca0264102809c8143141427d84f30a022cf459284291ad5027600c803d002e1cec3188d0113d2033c510403d9602033c515401988ea033c50f4017804a16440d1401586e200544cd8218802b00541e6801701ae2c5a00bc219002e10bc40d83cc802f0f3402e881a802b00f404e8015002e00644ff89f313da0f1c1b789fc803301f41b8809d0032) (ReplayFast.packedGroup 6 0x3a2274ec4bf079938ae29a8e2b17b513f627e84ef090135ae2918480868300346b5411d823a0d0471d4e9b8a4205da67ec51d099233f213fc32b060a09fa119cca10c1a1b541194e7b8cca39ea64ac5df07a932262ff8c888f1b13cc327878c964b0b8459247d98cd61f62237c34708dd131e19684c686170c6c64a42f9861600542f982f904191dde027877697a301645e8492186862482135c16304d53a6634a84b08fe714d43f985549d2f2304456812310993a5619f833b067224aa749c31f02d13a46393842e987f167c1ce40ad815a30fa746c05f0b9d3a2e19e838a9d0f017c6f84e858e4e09c403d832b041a0c142514b7d84be032c06380cf16f92dce06b80d516e539fe0058005013139f62e6857c971739fc6584b0b961639f45c580d1178d38f620b8e3c9d03071c2584e299c5239fc06b8b8a9cff38a461c4e7d818e032c5bf4e7b865e1b92715ce2b0ffd1fce3f987a49ce709244834e6d8a6a2f6a5d2c24b049a23c23d1ccab174a328c65c87a3196d39a629a833f1b69399e6d883669ccb14b43724e61867e1c5272fc50d0a16232a72ec30504c227e2131c00904c6040468949c5865a27124ccc1611331396e35a829a99770c6465d4e598b3a1852077c32d1482282c0774e5581aa2dfa729c4c5107920ce287850b0a1220ca728cb7b174603545d44bc186562f021b7c53506dd392e1968a0b14820a6a722c5370e3e05f2612c537184a05f214ac1bf09060a542404e438e4e05a271ec59b13b938ee29b8c2502fd28d619e8a3498c31b441308c609c73153c0cf4b5180b2016c5a84e378a1a142c4394e279ae6389a71ac50d0a1625d2719c32d02be38b650583109c571d842ab4e298196033c5d94e27912a2226124888899170c646458ad68303155c6a38180987f0d1461f49838a1a142c284898281df05dc00884ed01dd35ce126824b1105196e32d8d729c3f05840c78311057e387a712cb7d17e6052c5e64d97800e365a711c007000a02ea70fc0eb0c8319041364e1d8b3219c23b5c76b04a927fe19889fe89d3149c198809109d1352e02f8d4a93d30d1c4f44e198a96384a708ce7900520034088427d862609f2704c35d0339381e01a82069bfb37d43384df786321b7a6fac68708a612c231fc5c90c7d37ce04881769bdf0ccc1884deb87ca379e291838d084137862ce860c9bb3003c00680bc9bab1a346d14dcd8d1e1bca6e5c64308aa09b26e3c33f0e5d2b961a48ae490030cfc4004dbf8d521ad4322426b8da609ac1884db78c9e144c07c837294730c5c51c40fb81f63474279472f85b61cbc1bb4da98c961ed26d3c3e3087e10e26d2c2670595368e2668e129b3733dc3fc8a07182602946cd471b8e360d9a216ccf70859086610c84808a3302bc28c4d9b8c32090a569c35515a536662df857c9b2f001405e4c8186a63202216c763085936563238ca880eb08c403a4d91838208e2333c1d51a2a082401882ce82af199c32d89be81f70c6c28a80fb02ad363e19c83629a370c8c28d872719f6346a492c3411249346e1388d1b0dbd35ee30c89f881c700e40714d77801200340344d738cce15f26b8c20d0412195e0188c228ca700c401782968ad7195c2b586529adf2fac5d480c5186126fe31389be9adb171c31541a58b0e06926b5c005021935961978cd50dc9358e61c8bf3018a2eca6b0cdbb1a25356e14d803505310a460b582908a87150c1a4817e9aab0cbc33785250dc9281e1a48a069a9f0e6c0848d429a9b148c21084fd09113506689802b052d2b961b18cf915c922c645888ba9a6b076c0468c869a5f132c2268d27871a350a5fcc12b17f1183e2cc860e835f040c0d7829c90032004376474398260d242a187428fbb08fc3ee823a9a270a5c67281b2960b2c145724d0f8b3a183a32ec2610cd219743cb46818daa1a02686c44d0996148c1c684809a0b04ac09280109a071d7402f8238968f0d044e649ed8da627b259ec02f00620a723aec23f0472171c0e641df8a4635ba03ac07503bd097e59e8b47018a03345f1415b82b6097c3ae4a5d8a560cb452e4cff9cf239d40bb4ce9862a0d9239bc7370e560542673c6f903392bce1a98af299bf19ac2938cde852333941488296831b150c1a48cf70ff20632672c2970b420a6a4ccc2611331337e0838ca899ab0a642ce8a1a99770cfc1b24ca9899a33f264bc68f0595322e68183649903152c097818e98bf13fc2788482989b034c5c34b398b762ce2397c72f06c5044e29e811298131454604436b8a7e0daa607c515062e302607b815697cb014402a823897830c141428208848303dc1204bbb873a07dc0198206963b0cac0d48b1c970b39e4014800d02190216191808496f30c8c6824b6788a61a1c32e8a1c96c31b0c25b4b5d8d562722556c3490a862ab46094b5184c20b1a398c07b0e612a66191851b1531094e1298c08968f2e145e080d318512cf65c28b7901922e9259cc5bd0de5048e29e834904aa048c5564b3585060c42398c73104e12cbe19581a902060a5a24fc051093d2c96130868f05912c860298138963b009c1034b17847e08e42e38b0f80aa0732585cbe5174e03146154b0599ea304a563c359158d2c06702870895fb0d5c6834af38d2a04bc16549c58a4e2712572c5431afd2b2e1308a8b09721b4c5654adb86720b641b148b185b2))) (q (q (ReplayFast.packedGroup 6 0x13fc278848111a10a2e05384bd1d9a0e7c27c84f109fe2c24145848116ae118c1ed806b09662a0424888ce85173b3405384bd073e1b4c36785a103fa317c338828f05160f6a288c28f18be19c2162cd2b05850a2e145806b15010a2e0a38af0814f029c3ad8511058a1a8c5838aef133e160c2d586c91aba1efc3de8d3d0c623724161828b14c2274c45787911561269630d877f8efe2342457c04f17ae2a5c6e98a7f0546123401e46a3879e144416285830eb6029c36486a9134e2c5457d89e71af21efc3de8d3d1b920a2a162c0a71d9a0b145a2453981ca00fa288c0a71d9a14445a28b570d462d6a288c5110b0a2a1a288c75b014e1b246ff87bf0f7a34f46e488af0d6a2be44d28b131dae0a2e2d5801b1c92050c54f8387089614e41f18511051516d628184f909e213fc75c85b4915f2d3c34f8b4c8eb71b0c05386ab169d1d1e3df86248b6b2d240108e0a85bb01ac1ed40a78b6a19cc76683030d9e1b441848a850ac21ad41e787030d8613641ae80a716aa2d5c4eb8af1184a2acc1648e4d054e1d1c45a88af0eb6193c16e40a7950a1b442b083cf0d6a16d436a8a6f014e35b458840a78daa1b446b68b6d13be006c0538ed51b8929be54286b51d56134c36186d10d9e158438183cf0b6a32445378d2d15ee268455d4d2d8da20302648caa513422b9a537c21306120c0c33982c9061a32444de8aa302860dec5378e15047132464d089c3021618c43de8d78950b16d4766839f0da22d145838b4b07b600ac5428dad169a18e468f85e5036a29841378710984b1b543688d6c950b161436a86d115de26846b68ab09343013c10049878d9e1b4447088df11b6235446885131d3a1fcc40a83490ebf064442846e9956619cc181830915e20b2415388b28db3276c75c89c08bcb00d464845b58db21ba45838585150a15c42da86d50a0613e427886cf09fe34b437486d9169218943de8b070b0a13e41cf867309fe12c421d85670bc91ba636c86cf0da2158435a87031d56261a2f2c5b50d921b3c36888e111be236c46a86e90a1a154424a86750f4a1c1c2f185e513421d7a4c3c6cf1bfe1ef46e4804d0862237c46d850d184a134c26c885111aa23440c88e9d10291b663398ecd150a15c45a286b50d862bc44c38035036606d476d86e90db2185c75c8a0f15aa0f3c06889d68db32d1435a8b570d861b3c2b0843b061a0bec5a98ed9041a05ac46f88db102a1b642a88e850f4d3b6636886cf1db12a165428ece9db31584769c37b0e052a1676685a10b3a15fc2da8ed316a62c345b185d30f7e1ef469e8dc9058601342188a67150a290c0728059007e108c2468a9f13b53b4e76984d30bc616842bf8ed30b6a19cc7668ed916ae18e43618af1130e00d476e87b50ef13b763398303061201342188a81147e01640728df1027228840e582c89db71b444704ed98bc616d436885d30f7a372438386391db219d44704ed9953e3b5e1e789e29dab0fb42234ed38b6a3b345a28b070b0a3b3c2ce85a116922d342f186390ba63b463da87be9d9f1b54369857c9a5b185c30683bb07da007c6964ecd8b2e1b543698d2895a3053c5684ecb828a29d2534cb6d03fa29a273eca6703fa2d8a705c3f9077534a62ef857c8833140c278841b0c2e10620d8c30d05f606c45dfc1b50b3a0832571c21711312b7e5398eca883f140c278876f1d12107a543cb070d6a3aaa539c5971b31128636986d10b921282529ce3114b5289e5788ae715f20dd452a498796ae2c245ad8a630e1718e413a441189e213fc0728411130d0e1600d838489571b543698e7c894b1b543678d0f0c1a08141f689ab003e3712070c4a501c10b163548b5a81c31b4c36885cb058a1a72053c583095501fe2d6804102162b1400d858514e62b7c2ec858500361efc69e8dc51c920b0c1f6845b14a600d4146811101c21c2c053807f144e383c4fd4a738b0a1b4c367828f0b4219c422d83891a5218f23beca270f7a37242d185ad008206f4151810b04261b54281830f09f213c43db8a731c1604845718a9f0c7e2b223a4cdc9148e28541e083ad00de2d2c5938bbf0f8e016454345b39566010456a8b551a021d243be85b307820eb45a28b1f0f8e2a0456a830d060608ec5aa8431147e01640688e4f141d3b2e56a83ad01ae2cda764c14f1689366636a86d31b313b1e1f68ec5806207e46f44ec38daa140c18784f909e22c5431f8afe8eef053c3bb80c500b228ea760c14f029229825e8c0590eed28a60a689b28bab053c55843a38baa39320ddc0410da21ef43188dc903760e8c109848d01822bdc2188bd114513afe2d68d5c9d7b050c5424eb98daa1b3c75c4ebb8daa1b4400c4eb983f6343a250c4a10d393ad636a86d11d693ade557804f16313ad62e286349b3b1b5436985a30af91fa636a86d30fd215f42d285c51b7a36745884eb396be383458647e98b3a168475885ad0fd22af2758ce1b1aba2d8a757c6b51635332e6108a311446332c5234c218c62308455d843115513ab65588ad1184228ea755c5850b062c4a754c44503ed08560278dce808f011c10a8dce9d4f0a0c022427584ea1c42752c28d1c01373e2d68dce958f1b445634ea3864e346a74ec0f716f234e474e4ea18036162c1c44657851e195a74fc32b1a0e2a3c3174e8983f206fa6e9c5b91ba51f361fc801f0f9a) (ReplayFast.packedGroup 6 0x7ec59482c314a507ee0fe8a5b15263aba05cc04d15fe007c2c080b9079e2c6c0fd8a9303fa296a0fdcaff16520b0c73c8a5a8173014402a8cca803f013405c8aff1646185c502801f054e2c7c1628b271c1a1efc69e81fa858b185c502801f054e2c7c2c28eb91592193c1f68dc51a7a1efc0638a31039e18f455442a79d722b2430b8a0507a203444e540b994e602e45a986171d72283c56a80d104030ee44eb40b98daa1b4400c80b91d722c345af85a70772276c00d83b5161a2d241008b6303fa117c53342019a32385a05cc0b9161a2c44562859d09562a9419080410772271a05cc0b91d66167425587e883f737141f6864e81731efc69e80b916be185c50a801f076a2d2c5498e1714d102e63df8d3d0b0a169c1da83b90172167432784a507da006c1c340b99692276c54980c31cf9029e36a86cf083222bc05381e11606013458c8a73166e161436a8503061e13e427880b9168207ec59f85e30b4e18943df87bd0f9217ec38386390c962d0c45381ab0c7d07ee05386d30daa013458c85c50afa06b40d58a73166e07ec57680b916822c0c2b487bf0f7a34f41618a5f040216b42d48aaf1686018c0e38a7d028639e44e7420196822c0c69e82c314be2cdc2c284f10d9e13fc10086a916621204231838311a622942fa8da884032bb459b8b41160616143678b430c720b1469d8aaf04020a9c3838d310bea22d2162c30306120b241658063082107ee0268b1914e62cdc05c8b41160616140fd8aaf1a76018c74782a3056e29f45a186390b520b1459f87d1039e2b3451b85d30f7a1f6c341849316620ef406589ce858b16a431c85850bc63b4431241fb809a2c6405c8b41014e2c0c20c81fb14e62cdc2c2863d0f7e34f43ad8a0903f22b340238e0f146d07ee5398b370b5a16141628a5e8173013458c8a73166e2c0c36a85030da60c3c27c84f10d9e16840fe84ab0c7e15f452f85a5017206c635e851081732d0c557858515da0e8c22f89cf077a2cc2053cb03009a2c645398b370b0a10640d88a0903f62cec3ad8d3d0f7e029c5a085a1095618ec55740a7960616141fc864706ea02e405343758d9e232a0fdc6d50d9e39620d8cb03006238040d9826f0b422d040d8828d14be1c4431c86ab168506c60268b1914e62cdc01881b30b422d0430b8b3b160616144ce84190d921b3c3688aed014e12f405c88e311960ef426d84d907de0fdc26989cf11ba234c46b8535028611743cd849a817302e43548b42817314ec31c85a90f7a02e444585f50e0d02e62fb8706814f2d0458184f10d9e13fc598848108c6230c44685f911a501ae36a86cf0b3a07ec30a404d80d610640538b03009a296405c8a010852383c51640b9814e013452c803500d62c0c20c81b1158a02e458683f5119106c603d8ecd014e013452c81fd006a01ac12281b1051a2c247558b09073e0f541ec86a9162a1e44648404d80d6029c58184190daa1b3c0268b0d0c2e167430a8a0103f6068e06a8ac4809b029c7668b090b0216ac03585d70f7a18c4078839f0da61b441ea83d9009a15c42d081a3162a0dd4552872109a61f7a1bac0f10f860384513813f14f1068e0538ecd161216042d5806b1606175c3de84190d9e1b442358375154a073c2148a2c809b3b34035839f07b200ac1ea80a7161216042d585d70f7a372420c82fb0d9e1b4418481b503462c540268a7906ea11ac55285c71896396a235cdc90c621c846e986790cfa1c1c47185f511990dd658184271621068e1cf806b1d9a1aa41ea40a78daa1b4c0d1837500d61064053846b166d029e1ba806b0832029c235c3f11191029e2d580a700d60e7c63f83d508d61ae21bac06b08321b543678375115f378459d46b98d6a2d021ddcb490c2e0eea1bac37500d610641cf83d50c9e1ae21bac06b08320dd432786b916a50dd62d587e7014e1ad42d5837505bb2d8c30b8a16814f029c0fe84ff09e20b7426c848085bb01ac1cf82dd0b1b3b341ec42dd85ba1634053413b83f204ea2c6c06b083207f45a0858d16621f1e23188d08b1b193c0fe80350b1a0f4c59b458d96762d042c685ab1d621efc69e875b141201a40058e568eb7007c553464f8daa1b3c6f042dd814e01ac20c86d50d9e0b741f8864f0b2e183435cc5970daa1b4c2be85bb0d47109c5af464f806a01ac1cf83d90c9e35dc086464f87e600d4034805102d610a44f544899cea284a16ec2dd00d6106426d8441118d0b76035839f0daa1b4c1ea81a38b2e34a2053c06b08320e7c52f82dd0346029c46186c314c20f5c2318dad14d5068e0358a5f09e213fc22d848918be1ae40d18a6285bb0fc41f9828b94ce185c4f741a38b56068c3f389ee8347161430b8a6707e234fc70d40a780d6106452f81a3014e298435a806b14be0bec184829b036a00ac01889b301a627ba0d1c2fb09e21b3c18484ff0b3a16846728a6714d612241f888c31196193c45140a780d60e7c25e80a70b2e0f52053c4bd073e1b543698c950af901ae053828b0b560b740fe806b034636f422f87bd1366372401585ab0eb501ae16e80a703fa2964035814114f101ae16e80a703fa2964035814b138d0b7614585ab014e3b341cf8eab0d4617643de8dc90f8e29e425e82dc8eb71f1c3848a4c8d470a2c05381a30b561a8c23189e300d636f454487bd1b921f1a351c0a7097a)) (q (ReplayFast.packedGroup 6 0x3674010804d15be0f742dd85bd00fe035c2138ac880ff13e427f84b1164e2dbc5a5806b891e2352026c019000210ec20f81f7003a00846ce85a30bbe019436a8503061e13e427883dd095618fc3748b5a80430064032843b0002367407185a30daa140c18784f909e217441ee84ab0c7e008420f81f7008300746c240218b8a0c3418186d10476238444c862301ae2b7200ec0010b4600e427884ff14e1006e2f284848033159422088da8003006421d800100ca0134539801b0b9a018c1d584d307bd006e00d804d14e6000400c801d004216040358ac5154a010404f847704263ad4588406b8032006c000804d14e6007401083851a7a1efc3f4402181ae2b5200ec01d009a29cc00080190876106406680d3147e3b14507401d8036000400c843b08321b543688581003a2a942d680410c76027c3de82130c6206f403583f5140200847628571145a141431a8b1080d70a8c0268a730002019400c843b08321b4446683df09422c5433e84d31189007600d807f0031006e00080190876106400d801d161a0fcc50980d715b23b140668a42803b006421d84190c9d006e026801908761064186830300362c340d8859d00d618642558ac50476030c552401b809a29cc00c843b0832006c3278b528037000400d8065009a29cc00c843b07be16146e28d3d0f7e00746fd81c6803b161400e863d156d00760268001095616845b1853b003a1ac40708ebd15e901360008065003210ec2c6400180320134000859714e6272c08580a7964e1f84053410b8daa1b4c2dd857c8003013400089cb0056042c5028069009a01440fc8a30821704ec08541f981920062085c04d15fe2c7c0158ac9183e2aa45e980b98f5a28c2053c42b1461000600c80a7021600044ed89c70c2e071c6c989aa8003015c00081b1038e02e4244413b803210ec20c813a817300040d883bd038e161400c87ef1a7a1efc02b85d30b5a02e455b41c780321b5436986170b3a15f42d285c50fce28520d8c6d50da62c34588859d034717142be4001803210ec20c8001161a185c03581a3140100062d380190b0a0ef42e987bf1a7a1fbc0d88a9300020b740fe828a8363140c27c84f109fe0eea000c5a7003216142e987bf1a7a1fbc02b843b0832385c00084890c2e167403584ab13f634444fb410b814e006421d84190daa0c34369830316a62c2430b859d00d6283c255857d15aa0fcc55985c516aa08ec061c217112d02e625585a11a7617341d58a9509f213fc74786fa814f006400f89c700ff0fc421d84191191007e02b8422803301340538019003e01fc1008b1e80ff29cc1e889ca803f0064026801f1d9a2c7a00fc01914e6029c00f81b10d862d5c58484f109fe02e45a2401f94e62bc41da8ec88033013403f801915fe3aec588401980fe029c00f804d09e213fc00c89cb079e2c6c2b487bf1a7a2a4c52d81fd165202e624087c680331b5436883b90032277a00fc07f014e007c03285d107b612f436786d10ac2134c26c89870e05007e03f80a7003e06c475d8b6d01862aec2d680b8818734ec15b8b6f0b5202e606183b51695027e0208dce803f029c1da807f014e007c2d685a90e1a34f404f8aef15622d3c0a181c714fd007e00f80b91a7a07e205cc6d50da2027c00c8b4a813f39040a7828c80ff029c05c8295013e01fc08589c115820ed4568410b814e02e403f809f052a169c00f810b0e8e34f40fd83b5003e1604026828d0bae1ef43188291162616842558ec31c9a2a92148c01b1b8a053c5a685a10b690a365738aef15f22a4c0fe8a5483f7029c00f85a70e8e178c0fd85810d9e237c32384ff09e212043bf41fb814e02e41da809e83f316045e4410b803e16045e489c7003e160427884ff1a7a37743ad89ab03f2008470085a1054e09bc4f184bd08c615ac24081fa80ff027c14a85a7003e160414687bf0f7a34f4318807f03620b1408589c713c61d6c16189ab052226ca085c1b11a7a007c2c0810b0a0a2a9455e875b058627dc527829183f23a92085c01f0c3234f41c181b10b020dd41c3829102150e1e5528a230eb6017472789f68707160418683030426090c0858aa50eb6006c4fb8ec71b890dd62c08abd06ea084c08541b18da61b3c2d081fd03610dd65898a490eb601747278a168523084c2d385e30d5634f42c082910c721ed2148cb1514961d6c02e8e4f143101fe4e082c500fe2a82146ce1b003d027e14a85a7003e16040268aff1592272c04f8d2b0eb628140fc86571c022ca414682c314b5027e00d85a70b020bec1848dbd0f7e34f43ad8dc5140a0fb40fc809f0522380214ac01f0b02013427884ff07722bfc56483cf163618943df8d3d1bba1d6c5498a0514b607e40fe8e01052a2ca413784630ad607ee1c185f9121d02e605380b90772029c05c85a7003e16040fd89c70bae1ef43188375154a0b1457383b5029e2c1a1bac21702150b1627c84ff0b9a34ec0318e8f056e0eac1da84b4854f0ed44e941fb83f638343df8d3d014e02e42d3801f09e213fc7508c7f136607f446883b5090107ee70687bf1a7a029c05c81fb076a274c5498463136607f44f141fb814e38343df8d3d003637141f68567088d02e600f86190b02013457f87cd140a38343df87bd1a7a02e44e58ea108b607ec22d865716520b0c52d828d1af907ee574814314f6) (ReplayFast.packedGroup 6 0x272215bc4c3056e3a2a16ec4c3023e38ea164cdb106c50b160588da6858734e418542b79a8e154a158c2db06c50a9e1b987f705da26c2151c67319050a5619a817685170c9414542918cca0a3e197829a851b09841aa8c968517098416f829a85130c6456d421584c20b7c1a582c6840334e42ac41fb868e1fca0fcc33f06dd071e3d381bb99f613ca0d8c355164904ee221855682170c6c6e3410184a234ca07ac545096103862a284b281870d343f640b98a92141a053c55d0a0d013e0278b78813f02bc503407f84c20b7c251406b9d221e9a027cd1d1351013632380f114ad011e03d8a9880870ac43c5403d8bce17ac11f40398ae215dc308402181f203d4408401f914a03dc405401d84a23a8a00dc58b0eb500662c38dfe800313fc27c80011b3a006400d801d1662007c576802108b607dc20f8acd1d9a2cdc01c85cd0b962c645a184b100d500e601c83b3029e273a01ccaaf16323adc73783211686170c59f4021803a006400f8aed00362cc40008d9d09f20c0c18484ff00422cdc53985bd0b8212c41648147029a29f40a78a5f007a273a010c01d0032007c576801b166200840fe814d14bd008600e8019000236742d28b411aba006400e80011b3a038c137801b16622d042c182fb003e0c2414d85d115da1efc3de8ddd1b92195431c8b430b92172c58c8aaf1d6e051c54b8dd314fa0a8c246803d07b9007e00d8019003a2cc400080e30b4613c427f828f0bca2d042428a5f08ce234200ec0390042007c00e81fd00363b045144021803e0004071801d051e07f452a802100730f1400040218296270a00fc01b0002038c00e828f15de07f41e28ec113a5007600081bf003600742d185e509e213fc2428ea903ee27fc206840b061a0bec201820c803b006c00083c50786007c00081bf003a07dc206830d05f6102c106824507da0f0c1e2801b03c2367401080390db101062e586c68073278c2c185a51aba1b1c3df85c30f9217f44ef4021800200740fb840d05f6102c1d683c301c60c2414d801b1b3a16940108039169a2c6c5068d5d0f7a37240a18a9f018a29fc2468539147500e60008d9d003600741e183ad03ee102c0a7802195de2ba457a80410d8d007600d80011b3a1694071826f08b60f141e183ad003a270c5788aef15f22ba42c1804300422bec2e58aa300723afa020c5a50b86172c57b8aa30c4a00e60dd8eca803b00041d683c3078a0bec07183090536040400d8d9d0072170c2e580411d12007402389e313a6272c4ef89bd0b06051c21889b717a226ba023c5cb029e050c5a68b1b1562283453f85830eed007600d801c808300046ce80390b96170c1e183c5008216cc4eb404180020f146ce80390b96170c1d680410ad21ef4318804715522c9c55c8ac8808f1ef43188001008e2b7455084310ef9011e0008d9d0b4a1ef40218631003630840238abb01a21d22023cd010ba901064e589c113be26f40278320807300041e180e30036361200fcaf1003b2d140a789d6803700041e0801d0032006c59b401d878e000200dc0190d6a2d042c186c300322bb40008d9d0b4a038c17d86cf0da20c24323829b075e11e458c85d90f7e006c59f85c70b862abc4d08b428037237c4d288e08033000400e83c90072000400d8d9d0b86172400c801f071a193a00fc6a31645006e00d8039003e17440008d8501c5006e01c801d0002168c27884ff1b5a006a01cc01d000236742d186d50da613e427f83b3079201043e085cb0962235402384270071011e5938b6f091e2d2a020c43b000207dc20f801d0766007c2e88d9d061a0c0c020823b0b9e19cc34886c90d9e1b4446888e111be226446a85130a7e188c1a3844b164e268c377842505110106000801d07920ecc00f8d9d01c613e436884ff0b8612c40208b1b15622d3c02788d50f72238433e8aef05c222ca020c4f90002168c00e83b3079213fc6ce85c30962007c2e888d10082011c0fe85e50d8d010627c8001003a0ecc1e484ff09620064181830908c2119c0208dad05921b3c36888d51166238446f82551a2e1b6a023ca5b00d629b2020cb2900d62dc2010c6391c5e377c32a401f803a006400083cb16a6185c3b78a0f01aa2b5200ec01900020074744876f13b6034c509401d803a006406b8ad90c2e034c4fd401d8032276c4e0861701aa26aa00cc0011b3a168c00c801d003e010401089ca808327041868303095617144de89df04762b8a010c001037e17cc18682fb003a08342d18d9d0032013400f89d70b02011c037839f004226f402082150b86084c4f387a10fae26da010c019003e00042d186d50da61f0401040479382275c36a86d3135e011c4de85cd0f8201fc4e5401f809a000400e8d9d003e027c2e387e1014e28c458f8ac91552160402340a7813e000400e87e11b3a170c2e3804d0b4a10a45118a4b147e013c2c085d70f7a18c46e483c91c5e3ab204fc09f0fc201fa04fc01f014d00e600083b3007210ac05c404d800200640268d9c80ff10a42138a46803b00640008d9d003a01361e58a730b7601064e58021884e277a00ec021000210ec20f81f71b3a038c01c830d0606010426a801d07ba0dec12c8d8508461dc42e180510485010636786d11da50086000843b083e07dc07185a30daa140c18784f909e218fc1d7804080330064032843b0002))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf2108c5250421116e2a584f08813002425542df86960b7a17bc51d05ed0ebe017845a851b0b841464073881201ca17dc2fb075d160630189b8847b057c11e457786a21e5a2b5c3510cb915a617e8e5c8ac30b84565453b866a1f94305809713fe07f43ba452f867a104227dc6ff033911ae28688de88731144241421f867613742708439043e1e24175899a85930b242aa445f8d9e37ba227c359062109f616a825d04f910b619c83f58a6636d21e1c7ab08510f061a882d086cb14341b243b58e4e1e9c250431b863226d436e41e583ca0bb46db43078a6e35fa17cc50d15ad0ae63fc85350dd90a960c48e70852f131423542958a1a322a141c4410781097e2968294849f0cfc0f2c1e509e508fe21689cc8423198c65441e986361cba0f2c7f70e3a0ac20d5c5491ba9059651a836681870d440ea823f02be0cc4188826704d2109c020c08b0122004201dc69b0a92113c4df8d9e8063097c5be8b73171203445e2401d888e0f0c210401584260d740f0801d05f207941a68a7703aa0c941838653054a07a414d82970d6600ec22f81650d3e005406186f90d3e18640af84fb060e14040b083250062010442988b711b2249439a84a302d31bfc47140c389f6140425885651ae9010634f84fb0a020584020884b0cfa213c35a84b0802b00545ac8ae1165616ac70d8755049d010630c8c130ffe1ce404f4031902e200c4068aad0246045425d8812803b07941a68a7703aa0c9468384b9008201ec14182b919e62f040d58031054a186456380c3012e023c3f28e2d0882084400e88410a6a05a200ec50f003a14d438a855705d20ed200ec50f08521e9c1fa801d12dd0fd63d287a719ee00745a3888084230d340ea8619144208e402f818f0a5e05a60b4850f0a1a20fa0b4c5570f4e1c9c0b48997003a21020b4c71505d20d0c0b4882c818707941a681d5057233cc0d5804114ee00c41528ac70c320a0c25c83f5018610f4438898d160a2592061c1d503ca12e4020834d1a0e0ae4679803117820a0c2a781e90422111c0458e4b17ca104c02f87410185104e2098b9d18da0524621441388262e540a18c50882704fc09e8ba887eb0d340c8821085730a0c2a78041069a079468381d5064a27b40f48a77040a0a742cc828505720a9404a8599069a1b8430685771cb90ae6102829d0b321b8453b85e70bba1834510809703350a1611f82b904710a0e38088da8423378c04d875c8083079425c81d5069a0a0c3ae828513e215dc60a8325040e167410880410aca06a453b8a2103d2066c4ff81770a5a1832142c34d064a075410382830352079425c875d182a08440208a7714420fd42f38412842306a42ce834d04220fd42f385bb1405037606e87290aad01060f2834d064a075410384b905061d7468382850a7601044f8453b83ca0d3419281d5040e341c1428c1507ea34243634283864a075410381a9069a07946838285182a16744f68a770506109c2f38a21140634242dd86c708270c940f48c1503aa081c2ce85650826183437181770335104e2b289ff03350a0e6d7805b07e907a60ea81e5064a0d340f48a2f05f20c420f4c1e5069a0754192816b082633cc141831102c207a222fc05d00c608e2209c413069a075401781e514ee0a9437c8d1e88270d340f285f3002a341c14381d5064a27b40178a77054a179c0b58a030f82170c2dd80c314421b1c2b2819a83cb0c9418486cf061a1b540008299052e07941d782070b3205ac22f8e3d0d6a1acc30684130a75117e1928309000219ac14c41e5864a0c24000829705321b5418686d3069a079422f823f047219a43e041e586120c9400082990daa1b3c30781e48abb288411f453b970a0f7a04dc00b000a026a0eec1dd191114e667c8c648a23027c6a384288a0b130c2aa44f98a6211aa278c455024e12d2255c00f001a392a252c6990d2e15f2250c4c3079902ce29b80b286cb0c645b2836481070c5c0418a831d25126e19f82b0884f075411c8d15084e081a244c3b10d8d121619f83130a361cba23cc73702fd080e3938cfb16f2342c36e41f583ea080c188418b80de00bc0c544778aee0b8413085790ae21e5a0d1c5e7034511ae284855488c300cc71e839d0b3e1b92039c5e900e60faa1f7c50d0a6a0fba22fc02f19d91176289878c88b7039471041e583ca2242225c6d50d9e164c30641eb85b22b920f2c00103ca2a344fd81eb15b110ae2e08b0e83d31c040cd41e78d8612d20f2c00103ca07a454e41e583ce079450941e983d227d2214c44106d10dce16d837285ef1134264848082cb0d440ea8261097229dc0b282f90ca600445a88d9080430c1417b8296803f008400f44278b3a0ae2212c0091c05107e2378cf518c9106619f8411849a33a2201c6b50fc90fe6130818c86eb0cfc29a850d06e90fde62387a685630c4c15843f186960fc216fc2df1b050fd61a682511a450fce29a813a87e30b7c641438b86920e2a18fc31f18110dae1a3862301620daa1f7c7170dbd0ebe18683ae87a3000410343cf822205da1e3c3430e2908260da8208878b0b4c64143c18a66154a1ddc33b06c90ed672187a6875f0004104408998c602221d1c31f03d205a21c3c001061a0bec1288208870b09440614383829231121bac3191b650dce7458cf919c50c862a78ce6861f153c70443038d52) (q (ReplayFast.packedGroup 6 0x17243c64791993616023c6c44d0cb61a0c1cc8d6a8dd704b40c18c930d4b375c643447b93fe025c0ce847b0cb2100a32fc54b0cbd100e3f2860b0a96100c34f865f88b612d46c08a9a8cb327fc0ce847b0e8e1f94305852b0662057c0978127030a04643bb8d81151e1dfc66884030cb219841ed8483874a15f223dc7e50d9e27fc295854b02be1134274847b0a0e0f9c1f28c931a8a197c1d4863480e7153c0ce86a500e501de1b5893680e701dc285850d00e614d42a7819d0906256c4ba844106260b6c19f83630ec61da43fc87610dd615643398789897a3862241c073089a153c0ce854b0662120a03bc54f033a01dc352c127025e057c03984e9025a375c0c283310306324c04580790a060c44156854b1c3e149c22685a5899a12c424083b105ce1b1a03bc54f033a152c03b818f066e01cc2268535099a12d433984cb8f1a1baa241c4cd0e3212d405ec6070c021a0a03bc54f033a01cc2a58789090601dc266863480ef149c226833102be017405e80770a0e00046f284cb0465120e293844d0a9602dc05a8d45099a169431a84b509061a941d983ad0882104a3c6c7ff0f171d8421447898a9e06740398527089a152c198815f0d9e141c03b83eb0c021c623adc5090a1626023aac091192507f62298dbf096901ce039801681cf0754198815f0c4a3454103817703ea13b407386950c81039e26984b480e714b4367854f033a152c198815f088e039c6408073024e04b40c28777000e02443bf825f006200d412c877503aa18043c4407381ce153c0ce854b0662063c17f835704b201cc00480910c4a097a039c1fd0b16181c300854f033a152c073818f05fa1a0c322857d06ae096417f852d0d9e0cc40af81b5040e01cc28384550eee0ea426984b683fb153c0ce854b01ce063c1ab825905fe0cc43708d7081cf153c22384610a5a1b3c0ce854b0662057c0c4818301ce060c198875b000e001404880bd04be07540fe8a2a81cf162c3008755000e0014048877f07d602f412f850703aa039c229845f044a011434286c30d820f7a3aac58b0c0e1804341852d0d9e152c0af8755018237643bb805d00b612ec25b84530d7e173c2be47558a9602d43aa8a208eb71d6c34f86b508b628823c4c3eb08be141c22980448eff02443bec02904bd1dde08880110116097a3b7c72f0b1511f623e81108eb70cc435a869f0dc212dc22d805d017a379404587fd04bd191622986448eab115411347538a1a142c4c743f59d2a260c3aa83190ea613144a083f513091d564b7894d08520b641258e668ea73a5418c8753125614cc16c82c88ea70c6412585331b650fd6125844307e916a6299843d0b511d261d384b28e8f0034002811081cf057c0ea862501ce117a063cbf31962031c61c43c183860f0239bc6b904711cd62628db28ca711443294733845634d4682473182860d9a397c6070c0215f230fc61f0c3617f2272c0851a72139237dc5f3153517f637d85fc89e7345c279470f8e1e1e72394c50d0aae34dc0bd472181661ccc279442181c6108238fc5370e3e02ca38bc5131bed1c463698d888e1b0d6436881d513fe025c198815f0e1a083c2ba89ed006a06d2386c15f0662025c4ff83111d4e083a37dc7cb0f311bbe12c820c84ff09fc74f46e983ae3412372ca5d065a09841708b6917f210245208a211a69175e12685d6827329dc25c813886d711041b546e385b2216a36dc50d013f155c3d28cf7013d1b6668d87a68d93098425142df8ce60fc474382de8d7303ac35c46bd867e0c54237824719e11ae602f81388d4710f43118e608ca703fc69345dd84a217721d5c5c90755129625286528d331a541f846978cd63432344c66b05150eae1d58da100ba08aa341c6910d0e15f233cc44d0a9a132c25a41e585b6079211fc2db067a08fa336c54b1926063a334c08d0126004232ec4fd08350e56293812d192635141ca42a78632143415382f88caf01cc2c546539926132c70c421f8496087a327c455024e03f464e42198d9e11343318719099a0862230c3350a5a118412f803701420e742cd858a851f0b84147464b87ca15f22d3c5450b4d0e561ca8c8e88bb09845794047871a1174323880f09fa17cc0238db88c77191c68646358a961e1a318c3251ba102c605880af10b918960b58e070221087e058833b088214cc10f8db508520bac5fe87a48bef236c23588950bee230230bca21031d18566aa866f13f9183e33187d2851f0984147436b8bee13841b544e58a2e0fca22ec52314ae306c07887f50e62326203ec4c509e611743fa84e50ec20a5a012c02500f917ee29a853710f517de1a38441085f188c38a4201885e131410045f58a160fca2eec3790029175e18a8e68891f124c2478c6a8bab00d416745d398d631cc2478c6e84ef09dc528459183ea06ca03ec07d0b222f7a2e8c3131cd116d634689c88b670b6445945398a7219b22a0c4411b690596057854102c916b628684288b5314343a984f28b4f113426484b48b4b149c6a28ca88b4734ec74045a18352282a139cd5d1ad209ca160c2c105760c420e5c01103b6375c60b81ca8b3f099c3f845978b4617922c6c68904d20b2a2c5c3351cc9161e004800502710ed61da830a8b070c5c6d9456b98a604f45d5417982f20c3a278c2e10ad507d600081f486e70c4c1b944ab82c2) (ReplayFast.packedGroup 6 0x1be422780b3127a260c2b984c50a2224ec4a685a9123d15d61db84b08ae7217c03e885687e700340298057096e06ee3418641151d02ce22780b30886262c43889810e422562059c983089e003c37c871f130602cc438825907e61e9c43181bb10f913be36286bf0b82291474144898d2a122c3428207026204a402044639bfa1b1a059c5fb0aae1e9467b80b310ed113e0c8800e881f229c03e88de86bf0cf4125835f0165100e262897880d701ac14b43eb821a104a148c66507d60a421fdc3d5005a0f721f5cd5b1b750f86098812903010efe2e485bd07b90eee22684b100c2384a17ec24b11310ab619f833910d10a1e67789ba850314cc1f1843d086d09fe12583ba809b34340268d2e84ef133431a4275899a1a443c6425990f6219403e888083fb19040ae41f788a60a920d3c40f0a0d003e0078e388347131443b418184b2023c008415d8da207542274103841a082c01a8dd6814715c42ba857304da370a00bc0591a91003e007854f002e06ac266868d0a921134258806102be1b44293850709d20cc437a83a5020603fc6a28dd700820f9c1f4865b04661204051848882070cc417e8176818b14dc0c04017801e1bd400b40a197ee2edc0628c3c802f153c0ce800f0d1a134c22d89c906b61524368833102be153c00b83fb025e0f8408180a113fe05dc22084ef0306100c0ae81f7072e0ec40d386c7034619c41568dc10af1068e5b381a30f05069e0af82e70b8a2d9c0d1827e82bb1a344e485c5095204bc22d835b0a921b440ae86c10d660efc300863704ea17c42fb80c517ea2fdc5f8870b1799057600981e107be00ac23a85a30eea179c723860d03aa15fc2ba8599062209b413781a70e7e1cf46b387bf04ee0e240fe8c5b02ba33620fec46303f909de652863d199d07f666d8ccd04ee3162050c00f0d1a27242a484d306b6153c00b81030b8a0f8409683fb08b61b44198815f03fa0a1c0508d8107621b1c1408e9e850f1a3422d89c906b61b4414385e1077e18042bd8b670c1a17543ba428787be00a46eb81111ce20c4414386c683fb153c00784d3002e0f841fd868d08b607841f686eb0722060c014803507be1b042208d6308ea027465e814f1761040e09783fb08b60cc40af84b11cee13b40bb81830806040c0fe43e1825e0fec346845b13920d6c2a486d10662057c223852b13fe1bac52e81fd095217143c885070c5e100438641fd9bea0f8413681fc802f1a3422d89c906b6152419883eb096a12dc11584530b8a0e9c0208177002e111c73c8601006e089c1fa460187be17841be81a3137e0764377401786620fac0bb84b508a612dc00b82a50cbd15e62bc857b0c5d17de5da8bb1176e1c2c5ca45f1975203145f54275980230ec6188275186d1656098812900211176136857903991086170845c87d713b460c42fd87f60672152c6090c0615f212cc6a5002107f6547837c830b1e4c210401793fe03f452e833102be01740fe8dd713d9003e0078185002e081633287e483fb29744ff80970662057c02e8dd70996083c30486030905061626983eb001e06140fe817302d6153c0ce864f0116024400882051306152c11382fd00ba12dc7418673054a096217ec331001e06140fe816b0a9e0674327808b012200442a5818f05fa0e9c2cb84b684b309642fb420596ce199473d86070c021cbc102868307522d8414e43f5873a07dc2ca859b13c10a6e35a86c305350a961fa82a48b2f1a7c355829a8b172a3c30644cb80022cd20fec00f030a153c0ce81fd0e050a9629a84ca83fb134c2968e7b0c02181c3418b670e5e097c08186650d9e193c2a5815f03fa31241d485bf1482375c36382a500f106162698184894f16cc1b343f5867e129a0c2c54f001e06741fd864f025a06140c183f4894f0d1c4904403825a324c6eb807887eb0fd438143fb81161d521fac52d1cf61804303868316ce1cbc33286cf02be097c0818a411bae01e47388e770b7e1b1a1f5ccdf001f153c0ce83eb001e025c4ff83f508061c0a1fac00f0a9e196438143eb8f2e003a1e7c4ed08aa0f3a1f0cd8100520f6a1bec5df0bc215f212cc54b0022089c1fa8c8100ba3a0a113c3570c2d02f622984b480fb03e403e400f801e005a051c597041d01ce0718c230901003e269854f033a01cc198852d02ee022c0488c930a960844007877703fa017405e80a3031d07f625b8df50d3e1a443b740bd81160244649852d0d9e152c0af83a900ba063c17e82ff017a1a7c32b84a6817b31240fe872f0b1617c4330857c80e701cc0b5854f033a152c198815f017a1d1c007877704b2001c01a835703aa089c1078e830e22181c3008482801f14b4367854b02be003c22a845b0a0e1a7c1f586010b1509662a7819d0a9601cc19880bd08f6063c17f82590c4902f670c80bd0e3101ce0b5854f033a152c0978127025a06140398777000e00d411381d506f9089e29686cf0662057c22f820f04da1804229822686fb153c0ce8127025a01cc3bb877f0306111c12c803080e7153c0ce8185025a049c097852d0d9e01cc2a5815f089a13a42838dd707c2117c156858b090217cc1be898d0886142c1fd878108fb1e9c214447b8e8e376423e40738a9e01cc23d870283e710040f980308f2f13340af854f033a152c295844d0f22025c27489ff01fe1bac31ace190c6a))) (q (ReplayFast.packedGroup 6 0x111c3db80c70a1625ca063c53301ba134c20a40bf8096006c05f80a50dea16d471a861908521e943c2827712e5012e04e8e270a9e027400d804b014a153c12b84470f6e31a4063850b00ef01dc4c640c78a6610a406e87b10e3a1cc2025c0bf091a1b9c34681c904ae111c6b98ca3197216dc3db8c690556012c2b687e30e9606f2013c027126102ce739893280f333ac47f402791d2009c496402b86d623a2013c5330e5100964bf8933120e07444bb401b9c722f64220854f00361c0c01280270182111c04e82570056389c6148cb5086232ba015c3a700d100962a7870309a6153c223809d04ae12342208031004a0de4230402587ae0f7c5d086c10d4e1acc71387a28037153c223809d04ae1b9c36886f50d1a0d6c0e4822b0b6a184c09681731cea027412b854f088e05cc220854b09a6123406380250962113400d8d730805006e5f18caf194609d465c8cb30b721de43bd8d3d0f3e006c33f8cad0c7202cc65b402589a6116c2a5857902c20ecc1d284a90c5e17b464d85ef00f205bc0ba8311192609b4015826f1c4e11d46278cad08ca00920b9c0310a960584269817303de141c22684a907ba0f5c2f089dc86f305ac1084027804e1df21b6c6ab16c1079e35581e684131524569869b04110d3e097869b0cf10086015802900422c72016c02d073904664ff809702310c3661580cd174d09de299876c84eb328c6e98cae84d712dc2588e05089a0f3a061c251070a07040614209846a0b320fbc1c1070902e636880b8810b237c40a8085119107ce0a18c74837730c465580cb175106de02980570f0d069e0d38984835b01040b581290b3d069e4ae807d131d05de5d98bf301a232c2093c6d3054a0bea059c02d187d027626980b30a9e066c007809d069a09442ee81d50df20c9c2a5812702ee060c0d380951442115422d826b193e1a444fc82a51a3e08220d3c25103aa0c9c08080e70c061a0c25b84b5074a07da0bbc09d024e02d405b800f04a20754059832702ee18cc211820682ef049c04e800f0a9e111c2208379030605dc707841282ef110412885dd03aa0c9c08082070f2600d420941278a960584007809d069a177437c83271b5e0e14640818f0b8e049c69083c70c55027604e80bf013a365c3d6809d001e1be406080b30dfe153c0bb858107d209dc22081f282ef02746cb8dd90166003c1a7816102ee153c223844106f2060c0d386a704ea0faa0d3c0b31b2e378c6ec800f064e153c1ee83df074e1b141fa8dd70d0a09d41c982070376132c209409d8166153c0cd800f064e02cc0bb86f9018206b42c083ed034e1bfc0f0854b069e0de40c7812d1cf239d438484231a5e00b4103820b0042182434181b708c60ee404e41b78d66177c1dd409d803e110423a809d18ad06b60d38177001e02cc2a7844703361bfc193854b069e0de40c7812d0e1239d4211802d036e082c2f0859907aa12bc36341a98ae621720d3c00f07c205dc059854f08160db40cd843b0df203042c086ff064e05842a5834f06f2063c093812d03020e4404a837d034e06a40d6830d037615d2186c3db074a12bc363865b03e72054468820111bd069e103820b061a07cc0d3437d88a612a41be83da87c3003c37c86ff01660f82150c5710541102e640819a87e714042f843e98306066a1f0c8151192238427288de878f09b434043bb8416081c15283050c890ea60b18d5e86db00c404a808f03360db433641b7836e082a13ac19b03063862059c00f0dfe02ca0ecc1d900220fa42f3413d98b22ecc09e8c7484b30e4c1ed40b3801e1be405985dd16ce0b940bb80c104b2064404b89ff14ba160405f80fd145e060454586830afa0ea4269837d1d1a12da12cc4410166337c4c1800f0bba1be40c8857b10ba17242d481150d3105de1bd800e8233081c2f280e7841a167410340b3801e0c9c059809713fe0dec07381d50202081c01a879281cf003c059837906f60db44ff8191064e02fc0738119099a13a407f83e103021a140318e8282331a5405f89ff09a6046401a8029006e122427786c507b5046608883e11b49039e059800f0df203042c08191017e0dec1b689ff012e057c19380e7099a13a407f827503020eec27b8de70c120fcc018840b1a1a0e9c35983da81cf103c46840b3801e02cc1a6825103aa113c0af86f9064e0de407384cd0a4e13a408c8711026209646d783850186347c36a87c08263070409886848233110408c861902ee14dc1e3834918261c543ff850d0a161ce46bf8966878f14dc22085f70f4a1d4c2ab417790fe38dc1e34119869a09440ea815f064e1f74103820d02ee0b3c0fa811918221b1a073c54f088e110400780e7069a09440ea8327084e3634312825917ca04c4209425983aa02ec6ed8007177e081a073c9830882003c37c80e70c32096429b85570f4a17de67b8d7f116509664c183c704b1039e1a6825103aa0c9c6d787dd0e82363407386251479109e0ea815f064e0d3438882511b5e0e1421381c102d6010473a8129082517c627f8dcb06210f1e1e388b2816702cc27484cd001e113c37c836d06f2110405f857b10ba16f42d486950b9204541658c49096e0c1413383a70bcf004402080788b9302bc72245bd8a1a142c49c45a98a6e155c3d28cf71afe1444495457b888215cc72f871e8ae70dac43f40b3801e) (q (ReplayFast.packedGroup 6 0x1c641048481194218442f480f30a9607ac09440df835e0552012c003013a079c12481a7004a260c06f415583ca36ca06fc08701be24344c2824d0a661cd206fc22d05b223e422085d6804b055400181e7034e0094043c33f067225a2012c00303ce069c0968cdf010e027412483630ed21d8401285ad131d00960f38003025a337c043809d04920d8c3b487610ece1c943b28cfb0eae1d8c3fc80250d9a39b4339817d0c8e0be44b3890b12b6097413e824d088210a413d855909c6052c17881e301bd079616482d90429069e04e81e7025a0094001800f0a9e02cc0d3819d190202d405b81e5046a0cfc4c64235846a26320f2cd450421069e0f2800303ce0274007812d016608244c181a7067e04c4116c3630f161da20f2c0250a9e11342668c9f033900ee29986f5016600ec116833d10e621bc0f28860845b260c124895905b608b201dc68d08d215242268527099a06ac0ab84b109020ec41c986c7055e00ea0f5c8b303d621c211ac5350412256416d875b045b0b240d7c4c5130104c616d88a2825304a443a89690a6e1b8a043c2db010d04a619f833d10e902ce34a835102be0cb417080b304c22d9c0e881310d0215f409484f119ca06bc008829903b605ca10ac24d11f1082618a831311e5079e0128003117105f62a5844d0a4e337c2d241558a9e00940ce413b849a2422096c0251c71046e1bb8954813f20bc4bb890112e214d418f408785b2253a012c0250006064404e890918f620d2012c0250df2000c4c64025800621c429a84410db61bfc4c5401b88da2422001c4430036003c00186f50df2153c2238025013e046c0528117010e09342d9871a8237009418a850b1902093421688b2813f11a430c86f5013e029429982ab0275045e2348235016e1a3437c854b06ae04bc10482d1033e079c36186c105ea09a413384ed137e288467f839707bd027e04e8c810a6604ec3d8871d013d009604e8903010e00944bd401b8886006c001850b022e046c15d8315049a10b44b6411b8a16320405282bb049a021c06d87250785045e00d850b0bae0274448409f91660a24489401b8882006c00181911179006e00d806d8a9e1bfc0cf4067825a08b410a401b8036153c38181910005006e00d8087004a20fc63b8535132d006e04e806700362064272890680cf0c5c04e891309ca2072001c321087a000c43f809d0a1614d42ab87b10e3a019c436841910a9019e04e850b0a6a155c3d38cfb0dfe0ab2001c44100ce003c04e850b0a6e000c2ab40678a1614dc04f40038426110c29b87ab0e4a1e9c3c087a50f0a33dc285891507c627340578da70502021c177817d01b216c41ff806d0236045c03381550f9e000a0e8c2e11839003e007827503a21bfc2de41d183a209d400782b70df224ea15bc1d104ea0d1c15b800e868f074404e827511d631ec40f42b78322144442c4275856e14340e8800f06d609d218fc2971a720c7a15bc1d1001e110415b86f913190ade1a3842e84eb1be437f898e83a3110413a81d1056e021c4a480258a16009215bc1d1013a23b20e8c275001e0adc37c831703a2265a18bc6f90577027448a42b7813a142c29a85570f4e33ec38f82ad056e074463b8191107d0ade48984e503222072156c87d02f62152155c7a50f0a05d2149c5c7148909de262899284eb1bfc007425793d215ca124c3150632242a08cc3310231091e6eb85e683e3142c35141ef865e18520dec59d0b2104ee285813a82eb10f413b41738526132a0b7c4bf09f104b61a58630818f0aec6a540c1867a0ab205fc09d11a90056128801481670d4423b408986ae157203cc53d056d01de28683190591012e18c8317106d003e220800e804f0e041bf870e801f003c5ec40258e5205ec2fc84e703e1006e71a897512fe20c448285350111003e012801b004e012c007893b127216f419f85350aae1ec438e82b1051224642108922801f14cc00780770aae143448586bd131d01de3d287b10ff21c74237802b1219012e01380250036012c49c85bd0a66155c3d8871d0512248c1a7893500fa108448c404b804e009400d800f0a6601dc2868319009501de299833b0a96242c18a8247005636d43b1868d0b6a13844c187850c3211342668b6b0869012e19d8db5048e2422013c0250036003c013804b0a1614cc09d87b10e3a01dc18c8729051223c4473833f1c560ac41b18353025e19cc1e288e480ef2534059833f0562108448e4027801e006c01280770a1614cc09d87a50f621e1438e802701661ca403c40b391de24a418a8ada80ef003c00d80250a1614cc03b813b06320c543d287b10f0a1c74013824b19d623f203cc28911cd01de19d850b0a6604ec6da87a50f62091c3c2871d004e0d8c16c88fa80eb0a244594025804a01dc03a850b001e009400d894b0bae23b203ac00f004a006c025c33b0a1614cc351813b0f621c74158802b11ee092c210807880570cec1238ce8804b012c71c401b8036003c0158024803714cc0158e350aae1e943c2801b12e6009e2a58ad319021864013402b9c72003c025854f0182111c49782570056222465a404b866a152c0b0809d00362b4c1a78c811b2e01d46f48c6108f6097a015c62312f9009e05282768037110404e804b017e006c059802b049224ba012c02506d6009a00dc04b0036029404e854f04ae) (ReplayFast.packedGroup 6 0xd543688e9e80971be400dc03f131a006c01f800311aa259401dc4c30a6a0d0c33e80c309be0dba00dc04b00361b3c03a852d066a021c03f811b007603ca08dc04b007e021c04289590936042e3b48761013f11041b84085807e25ca03fc03f12e601fc0d388710eb6009203fc03f10e20dcc4ac4075810e130c025801b0d9e00fc03a816106a60214197826113320b8401d807f013e20cc14882a303f1021601f80850a1e20d2042c0dd0f4e1ec4393871d0236126c4ac40758216021407880750a1e20140bc882e80eb01d401280dd07ee21aa085c10b0a1e20144178373104d042e03a802510d6042c430407f9aaa19bc2f5829903ea354a025c6ff003700fc0ba854f0e06006c0c881548037000c01f815511aa03743d287f904aa1e9c261801b1316259467d8973106a012c242812d05f2256448486470091006e001803f11aa03743d287f904aa259401f800311aa262c01f80dd0f4e1c9c41a801b06ee0c9c03f895882ab00fc0aa81758a1a262a0aac03f010e009443840c384aa0484061413981ba1e943fc846e825b0cfc29a8db3080a0fbc3d38727074504ae0b9812983b6004208dc11b105d03ae17086c880eb20e4012880480930cac0b0835305c209845b48d5b05322a3c54581730eb204a201fc003007e012446a86f511be142c06e87a719f605ec44840498a16000c02487690ec2037446a4049800600fc024812d02aa1bd42a6835b0662057c28588d50a62130c2aa87a50f4e1e1467d80eb03aa057403a812b0272091455f80a3014a35ec0ba413999d622d2095c33102be05740ea86f50a9a0d6c34785610e22099c4e48125137e039c122836705b622a203ac33102be142c03a8df70ac2099c2f981251a2a09141b382db114d0496048808b1a0a089a075c6f5024a252403a80eb12360b6c17e8366824b1bd419d82b113762584075824b094d03ae347828d03620a4c4e440dd8a621412051c35b0e6e08aa050c33b0561012601f850b0006110c024812511aa14c426185530f4e33ec37a890302f625ea024c03f0dea049445f8003007e055428580bf0986110c2988553024a153c3d287850f1e38e40b08447009203741ad86d10d9604ac30c80a314ee2b1c2bf83e31b4e10d4052822b02722c8402f86f10456045405f85310a9a1b44075849d0142112411e40eb8a6212540dc87050d862cb2051c6270c320cc40b0815d017e14c42a6835b0da2000c6d380a50456161c07580a304da1834321823d036a1dd2095c4c30a62142c4e4830319ae0eac5968cd307c610c43828c39035e060c63a40dd898614c40e4892f0a16110c2a987a50f0a0b1430c8b5d0606330c65382170436037461c81430f5e31d2024c50b017e130c22185310aa61e943c28e3906620d6c0b086d10d1e272430c82c5125e07540ae86290c4e1c44133857d0afe0f8c6d38435014a0e84115812b05820abc020804903721b2c45f404999b633145fb80a10d7e1ad40408423009233741398ce0837314c424a8705165a2bac55586bf13422cca0d7c115092e08ac0528280834f098408381ef138905f6078810501fe054408a822682ab04945ec412d9c72049637c803f807e238208bc03b11c5040e125894a81b3130c1644079865607541e884aa807709841a9816108be075c1958a8f007500fe01f850b0006045c22188d51c56175c33e80d90206221c001803f022e036408188d50a16110c2eb81f104c20cb40af850b1c5619cc03c82e1108a0d4c39d8d83024a04ac09688828207142c22188d51c5619f4459832d02be2354285844300f20984081852d05c2199473d8b2f10a20a641a981bc82072354285844300f2130c2fa87b10e3a05540af8e2b0ce60b842b088470e76049409580410206226a0aac5f50f621c743d2875106ba142c2218e2b0ce60cfc2a7827f04960bac1b382d3033a0984597832d06a61cec6c18125025606e46eb821d133202942818246825b1a04278829916d2356c0e5817281e719940798e7a82531ba439d4103880a1e9c67d81f90ce60cfc29a8cbb048a0cac18c82f90dbe0b2432385f305a62da4204820d02060bfc245805f1905045e01f85f50f621c7424d88a681e7266417085eb1aa6289201fc03f1179037e1d4811081b300fc71c40858cca0a3a01fc8e1010a1bfc01f40c38cfa08da01fc191007e000c46a850b0a6a130c2aa87a719f60094156403f8322000c46a850b0a6a130c2aa87a50ff2095407988b30bba142c00188d5004a0b8c43e84430a1614d400188d5098615543d587250f4e33ec01281d5069a0ca40af80030a9e218c18e86df0be604041c3807b02d6030c18880a504ce036401f806501bd03ce00188d50a16009442e85350006235426185550f4a33dc12b40858dfe110c04240df888e104a042c0870a1614d426185510f4e1c9c04240878006235201dc2e10cca2a2c6ad87591a0a320a012c34905b9003e1a282dc8007000c00781e7013a00942a486f508d21a341248619088200ec45982d90672363c3b487610ab20da425e84e11306021c2268b6a810f09241b187630ed21e143b0836909ba10d201dc00f004a153c223809d03ce04b4001803b022e3202012c09d03ce04b400181a7010e00940798129062a037c4c64129813a242206fc535013a1d6c06f40f3866a14b4367815f089a337c26686630422)))) (q (q (ReplayFast.packedGroup 6 0x19c0c686a90d4e35dc01e400984de003c1ab81610a9e00241bd819f065a044c52e801503aa081404b89ff13da05cc38180fd0eea15340438227054a1ae409c86290d162ce42e7401598ce0026137800f0a9e002436886f9033e044c00e80a30956005200eca5d065a1b441ab80b5016e29040e58a0b0b2e08c44e4401584de003c2a780090df2067c089822b0272028c46a8a5d0dea08ac08a86f913ca007436186b70d82005401ec1bf07b500561968015053d007608a832d1a26005607884c3117a11ac06e87a90e5616cc0a8400983e21234137800f0a9e002405a80b70306005419681910a562974520870301de282c73d89d9082e0a6c73a8c8c802b09bc007854f033e177437f81ea801307c4261848d04de003c1ab854f00120cb40c8852b14ba1c0c3328e7b040a181400a82d30d861b040d9801d00ca2c5c182829f01e2054c39587a902de234200ec357031a287a00ac665065a06cc09d8a2502b900260f884c304de003c2a7819f00121a9c3548325091a0d5c0c6803d170a2c5c1828596801309bc00781f10a9e130c0cf86ff05ca0c942ee848d06ae00540c7818d09d613dc0048a65003a00f45c28b17060a350200ec4f709d613d435985df143a286c2b485db1a4a1d7473f801d152100f61ed83dd081a2c2a004c6b5001239fc1a08a11053a00f468740098eba04a418281db0012335404c8a1082531d7409483051ab507c646a854f04de003c089819f0dfe02fc0f5c441102a234463d8201112504a6094875c83972974719418d9c7e06340f640a3860a098405141bd902a1c9c0de4015802a0c941ab81910b0e35841828736837b32142518892817311340b0852301720f940e5418d8472348468f85c50bb504e603081ea823711346a7411386ae193c52e8a211a6a19b2056c383173d003e05684c3037a012c01586ff0236003c286850902720d2c08986f90d1207d209cc00f0a1a1bfc37c896b0076265a08dc1bd0056012c05686f90dfe21f409c887e822703c41a28531091a003c08f84df08f2044c169867319063a1c6c140ad91aa046c0de804b00561bfc2a7819b0df2337c0fc80ad098a063208dc1bd009600ac37f86f90236153c0cd8cdf10fe068c31181fa8237046c66f81f083f3143428481f5883e26520f8c50d0a1e201a0f2c50d0a1226420f1c4c51321063620f899282371434284887881d7130c075404b8096246a075c1e30a31012e01581bd0dfe1be442e811b01d6130c02588d5098a1a5c49e40eb9292143429b855503ca1e9c3d282e5064a0d2c13080eb031a209208dc04b023607c426184c511aa337c49e41f18a1a047429b850d0aaa1e9467b894b06920dbc2a18673022a0fc4493411b8a6e1bfc172894d03e21e9414b811b127e337c4a241f199ee0c1c494834b07f10796286811d124d078e6a38282837b2f64015c1e3123600ac0f181e503221bfc19281f5013a02fc0f887a50f4e1fe4404889b01d606f20fac8210a1e10a43d38727190a23b20f8c8210942250a01fc03f12b107ae1d58bdd1391079e13889a900f61bea0f1c1e303cb1be401540a5814a19b2015c02b117904e6286813883c70dac47041cb87360e6425241bd929609544934117904631ec4774075848a1ab2024c5ad108500ae015807f00921bd403a891b06d6258a03ac52905c2098433282051ac90126024802b12c22524210833b0496235429884c3037a20fc26389910a1236cc18a891306d601d408b41bd8a1e160a08dc16f094224fc3ec882280570124015896112360dac37a89628057046c197835d02c201fc29482050dea389c0158927129633ac29a803b0ed223543b0854b052e086449e402b80561da43b081bd013f027c46a41bd8a5205842a58219037900ae675802b11f506f61b589930a1210a208dc07f12d625241258ceb0ed21d841b58997023612840b7883f0fb2264208dc8d50b6a186410f4049839606f448d82e100921534347811a837b0cec286824b13760a541b287630ed21fe43a8876101ba06f446a80bf084232042a588f512c6029409686191bf1012603f83ed0a1a108446a80dd09861e9c67d812505f2191c2c4804903c60cfc44e41e38a620c642868db3174a09341b787f30cf619d40ebc5e30bf9072e459828903931da43b085ac837b162429a86ed1cda0a5c310861d0c72195438387d481b30b6429883390632143406c41b98bb608ea0dac41d1b0e0e64325413580c204d2098c31905b604c20d8c1b1036a05340a78b98836b31740a48bb88363331c62a814b175906be1c683d6834f152c10c417b8faa19420bac30502bb09941424155867e1daa09dc6e119a904c628b8360825b0d546e6411b86aa360c64182930de503ce191820281870f7c2df83d6810f057c198815c80ff006c37a803f131600fc03f800311aa012c459850d01ba1ec438e828912e502162a786f9033d01fe00d86f50006012c00d807f0186021c46a84c30a620cb43688999098e00fc4c180850d1e06c403a89c9045e389c12480f31b6502160258084810f006c37a804b018601fc00d803f0006235404387a70f6233ec38e89730236262c092c50d1bed046e08d81310be60d9c122813b0a9a057c198815d1a2a099c092411b92b20ac4079c33b126d030e0258bd8810f05d406e407f809638e203ac68f139206c42e3826102c2) (q (ReplayFast.packedGroup 6 0x1f6015800900ef000c4b140678056002403b8960809700ac004829712bd00ae025807d0056000c00d8025013e022429a849b0ec61da43fc876117b619cc033808d0126152c1ca8da2812702d469a408d8a6a11042ab850d10f9022604f809d000600ac16d8067132e2454126810680cf027c025800300360cd4033830f0055012e01580890a6a126c3b48761052e012c2d689908097022429a802b09361da43b08297013e027404982db062620043b187f917b616bc3b387250eca1d5c0048003003600942a786d71c120d5c02588b304ba19dc220861b011a097c078827d04f2163c383817a813f0224015849b0ed21d8404f40898006238203ec179005722f401585350006006c044850d063a01f426188d50322028c0d1808588820212051c0890a1a1444015407d81120c7403e850d117a00ac29a8003003615543d38cfb0dba191c05188d5032202946868876814b0d2431640a3917a022401585350a1a15543d28cf707161d7a044c8bd0dfe237a025cc81016e04bc1a8852b0d2a028c3618c9f1d06116c229866904be360454d86050bfe120a015c0b900560c7403e850d0006006c02588d50212110429980858216155a025c50d00060644075887e8057029405c4025804a00ac0428089009603741da830b017e1c9c08b87a70b59037604280891041012e37f804a811300940c8804b804a00ac02580ef09361d94393830b01ba1d8c3fc80888097037404280250056000c0258933128e2094287830b03d214cc3938e950f4e04bc14b85550d2a1e244a040ef810a225206ec0fd01de000c00d80250a9e02fc46a8e2701ba02142208025005624f428485d1125d03be07e84c3010a0094015844101de156207ec003010a252a077c7b10e3a126c497408586d600940158003003603f403e831d010a03bc05f88d5018a013428686d70006006c024c04902171e9c67d863b0db9031600180c5107902160128191010904260018992814302fc05040fd814a0212077c003076a2102050cc7b122d02162a7819f010a000c00d80250a9e028446a80dd8e060cd403340a1804a00ac05c810b014102e6001897c810b00940158003132614244be8313010902960018168810b14cc19d824b0a81012e0258003076a2092012c003035200240128085017202fc47680dd009608fc05240b9817203764a480d98a1a144205cc04b06e6029637f892e810b0094001894a804b0dac0018963004a14344cb81130dfe25f2012c345004901de2a784fa80070024453808500ee0c842a680030626057c36880a500fe0b6c03e8109017201fc28686f901ba03643d387b1116633ec38e868f021e1b7436f83670c8e17cc71386af01de03f2084c093020f07241b340b991aa11340ef84cd07ce02e2052c07706421bd42a6800302be1b4403f82db020e0294489824d02160d9a083c6f503ca244c0f1824d1cce0a0a052c11511a901de05f8003014a1434298831300fe0b6c26180dd13fe025c03b87a70f6203c4176875719f61c7413c86df06ce06842f982450415029605280bf06421bd42a68003062601fc16d84c313fe11041b887a90f621cac38e817d04fe2522052c0bf014a041c46840a58dea237a001c15f0da20c842a681090006029408ac1df03560f9c1ca40a58dea1be405241098dea1be403f810904de25ec286831d0b5a1e9c67d86dd0dbe191c2f9838d0fa6045404b84ac81fb03f408a816b0fa5042637c88d50dea0422052c97900fa25ea049c24d121d023603d8093011a029406d40b982c2152436881df017213f46a180f10c8e0a9a08dc009105231ec47a41159bce136427e411386260b6c1af410f8a9a04b2086c515048103ce312810e80b710ec2ab87a70e4e33ec0f380f2801f016c007410992f225ec083c1c702dd021e0438ab481fb1a7c0ab89c881df0e644df40b3862602ca062cc7b122102ce16a81548147163416682cb039e070c17a81dd0afa1984561408988de2082043ccf90a5d009622080af0189003e69d81cd0b820f72005ce230485002603f800917b2022400580870012003c46a84c3023e02cc286802505ba037408e82e90f4a1e9c459878f19f6131c37c86dd1326191c05140b381661f640f240b3804a1be44cb40a386020b7c145400f80160224043826f001e1be466f80b303ca22cc08e851104ed02260048850810f1bfc2a78009033901b673b841a8073156c315400b98f2002603f826f001e002c2ee80090a9e1fea005c07f00121f642a7819f06f6153c0cf800905ca09bc00783250cd6098c005832506ae05841308bf905160a646ad812a80171104137800f06ae0c94172800904c6002c46a84c30df219ac2ac87a700720c1403680871442022468f8174810f19ac26c816680db0994182826306ae01b45108089047204a468f87c11cfe37aa036c39b02122cf46a6403985ca0c9401c81bc80170b94192866b06ae133408d8a210cda002c09440398dfe096c00486f51aaa09bc007806d138a041c04380391aa215a40f74087820e183a033c52502c2069a004c00900fd00f66ab8e62803b38a41868b8a802b0934448400984de003c2a78009007a00541bd801d033d00f637c828d033e060c52e8732802b00540c8801d8dca1994381401585c2108413081610ac20d5c0cf83250d0213c414582991ab636ec086800103a2) (ReplayFast.packedGroup 6 0x10ec00e800f09aa1474001806f048a01c4011838d012a0f5c06183df00ba049c008843908a2062c6b580ff191a1a846244023801e135421d801d0046000a00cc16b007d003e0078003848a10ec024801d01aa035c0018018801f004c01d809b087600740098245001e00ac0388097021a02fc04b809500de282c01c83d71c7a0bec2558198807301bc04a8a0b012e026401c8d5706ae376a01cc127095602ea007c43b003a003c009851f048a043403380c300e21bdc04b8199031200e46914067880e0e3c21d80d700ce2eac4e1801d001e01bc12280b7002203fc22b80ed08aa2e6c46a8493175e0efc051869c816f10ec00e80b70332025c03840bf816e0662001c4db0005026e00985650077274401d4067812a01c2009c0cf01aa091400980030056136c0338071004201a43d68053017e026c0668c0d029a05ac5fd40cd828e04fc0b58c02817f2f1c0a38bbc80cf004c00184db01aa035c21d8245003a008c00cc0d116fe051c5bb8183002d004e21d8245002612f400c801d0092008e70780ca8033033c06a8019017e1eb40148bcb02822f3c0c18b008033301473a8053021e03ea009c0cf01aa019c0098c33180a2fb2009c0d507a60f241de8023017e2f9c5f48bef0f5a01442118585002600a45ea8bcb00321efc69e873d071203e40d24023877a0f241e980cf180a39d46168c2f186a043c2d5858517fe008c0c385d880cf035c5d584db00cd032e3a0803e80cb0d5c681818e8063012400d82e6805f046404b80488057034c45682d711410076122802f0062043403881d5019200240cc816b01fa032c173802b027e0534032801d09a204da065c245006201c4017810d03aa03240cc816b01fa00240658065026e134466f8e2911a20534233802b015e1adc5c640cb821a01c41228031005e0754064819902d603f400481410aca0072064c24506ae03340c78547001101960648b9c805f091403281150056032c06b8a370062206c08b8e29029605146008c0b02d638c4017809b00c206ba08bc56500110456004824500ca00c406580d7029e05240a1801d1802302c26a8e3082272384459812310a102be05788508133076c0ea8098821b0bf445e4071802a22f2017c0e5005e0ebc00880711ce204343e2410f82d60d02086c2b31ce101fe2e9807f197e1264664407f892201fa025c04b07bd042e2228db882130ccc397877481df0f2c24340d981b203ba083c6fd0011034e16d82d9113d0236069808c8203133c1ee40bd8d0e02f207fc1630a3e141c2a38d8c81e3159c1ee407581ca04cc34a8df0807f01d4078402b805606ec01f8ba28193033c5c140498092032472840d181fe035c0688e2481ff04040a680fe82032e5406a8b7480eb036403a40ff9caa05da062cd6f018a31345e140fd97222e540678b8081f72ffc0a08c0681e301d4077c56b028205145c940d381a6053c0f940dd827a03740a0814b173903ae2e685c107b1037662c8c43028a2e5206cc13f028e050c5cb40d39766051c5ce40cd86ae1d0468140c981ae03445f540c5819a03245bd40bf819e03545e140b98e02002200fc01f18a102d645582db118102b6143846e814b1bdc004404b80d2015c1ea403b809600ea051c359137e06e2050c3e3087e0ff204fc03d0319009642888e111a2009446f409d9d9e27ca049c3311be5023e119820e811b31b45d4814519850226304838f0e9d021644c862311c101fe2478cc080fb07fc2c54079890a229a03bc44d08aa044203ac075015a053c0a68b8e80eb2e6c637814b188100e66a8803880d7047c090886680cf10fc0334003800622c2033c0031311016e4ea83a707a901362c987728097000c4474049974632ac0698be0807f0334613403b800622ea015c1bb019e035c5c3402589e61302004c8db00070024001401b83aa0cac03c85a1040d000e0248003004a013429a801b005600fc47a8c7d097a016a015c01b004a012c05f84c3011d0096024806712c1000e00d8003009a14d4024806b12bd006e024802b1051000e024807500ee143c0268535009200ac01280030a9e15543d381710036012c4b0807f017e00ec03e407f809200ac08d407d8fca0224323810d12a101de024802b00ce20aa026c07700930134024405b8a46143c1c6805b008d0136287830b0e4e11f2024c07f009214d4033807d009a0c7426188d5098a02342868084811b00ac41d404d805620fa024c06700fa00ac03f8049011a03ec26180bf11aa0134062408d8006130c050404980fe00ac0018e531086130c286831d0092235203ec07d0119023e01280bf04a20c9c36c83cc811b00ac40a40898d9e182c0cd816106a207541938101062202540478267144207dc008407d8a66143c161855480cf1bfc025ce3900570094001801b00ce024c025802b097a130c46a854b011900ae04e808900fa0cfc0158009088215643d8871d0822221204ec08900fa0cfc02580670056002405f803b12a613a40128003003627fc07f8a21012635140ea83570382110412185590c320ae43d2408d9a5e194c1ca8105044d012e0158009009601d6262895e809701f429a8089067e012c3d8871d08221e9c67d802b001223d41ae802b0012000c00d80250662075429d809711520dd403a81248113019c0c880090056255a033c0670056002403e80d910c5))) (q (q (ReplayFast.packedGroup 6 0xa6004802b066214842b3803f012627fc2a2815f07be0f7425784a90d8e22f461f82331ae209140b2401b8012000c2a28117003a001c0c9801b1c0a1d3403b8567005d006e0048117002e009400e8007009200ac2b3801a802f00240018545004a045c00e8007066207540c9815f0196005c05e804500520c44114803701d21134079403780121514290815f01c200f428340298012001c0c9801d022e009400180cb002e151408381d50a42057c27f85030daa000407084b50c7e00ec7118d8d011201cc0884023801202940c9887f0012008c0018107000e01240c989ff005621f443680090a42232445988a70a2e093c18d8d9510ed008e0048107032621f400480290092064c7358117003a001c1988567014a07540298207041e09142f9886d0182008a014c0090092064c73585670012000c2a28117003a001c19881d503260224029820f0c061a0c13583a5074e0a946a480bc800700240c980070092235405280030052048c4568373113d00a600188ab06e63a5a001c84b109a212400180b310a50096003804905cd007e2af8506803b045c004800700920cc40c9852102be007400f88d505ce35dc67f805100ae00ac03f81fd05ce235403f874500d631ac6388431180d007e0048007003a0cc42908545003e00a403b84b300ae33fa00fc0090a8a001c00e8107066207540c98e9b1cea015c0db80e107e60d6425b8673004a229a00ec00903262c0200dc0190189001e00486fd0012001c1988e9b01161484049801b035a16542688695074e12da00dc0090dee0cc400389ff1d3601ec0ea83510092064c46a801b003a199c1228037006602bc06d401d82da013411d401b8012012446a86f70a42001c04981d506a2064c00d80690f5a007412182450c32214408f801f155a1d8c05a8367118100de3918851003f33dc7458d9b1181006e004815f032607541988351000e27fc00d811700ba0eb400f8033887e232200fc0dd026a099c18889cf1662052c52f401b800e00242908093001e002426d804a800f00240af81d506a20cc438881930a42006c0828091006a00a401b820f1c3a001c36084db00230044004400b8b263662003c009006e00a40028351000e109403a84d10d8e159c00582a10b7e01b2005c1d5054a002a003c005000e0d440ea82cd0d0a1a4c0338117000a3564005c04d0015006e004801f1bda135c019815f03aa0d4419887110092064c01c82cf00c211c41d8801b1be2016412185bb00de39ac039406180121acc0af81d506a20cc4388804903260bdc6f88059048616ec037804d00e100e6004879509ae0cc40ea819302be0184363847f0071018600484d706a21c4415f80750d0215dc0308258803f0024019815f03aa0d4419887110092064c16682c70d521a4c3538309003e01bc73580090ace012c071847100e70024198852102be01e4107406f8012025c1528567036900ce004833102be01cc019801f09ae1b0401cc567009500ce004807300de0d44024833103aa064c290815f09fe0c24000803309ae1204735803900c900ce36a83091c221d1c6f6803305a215c435386b10d2a3562039c00900de012419881d50326038c039839d0b3601c2039c00908e2135c037815f0a4201cc03cc55f046501ce00481d50662038c024819300e339ac107406f82be07541a883310e22025c037820f054a1a4c039838d00e101ce00f8ded06120f02038c00903aa025c0388503021501c600484d70662025c107852100e21aec239804b001214840af8401014d01c600484d70ace1972037c009012e0cc4290815f000236ac0718185003e135c27e406783aa0a9405d85c3048501960ea87bb1a290176078800880b70024198852102be151403b8073011d014e07185d507bd01260cb8008807b01743f5403b80de02ec0c587488073083c2cc807c80671d64168403183260022017c4b10d4e0f72016c4db07ad008e4538131119100862a28d3b0b46038200fc1d506a212e406f401d86a207545f2401b8a8a134474c40138012004c37e88de80270024086816100061bdc03881930ac222f44708079102900462b383de8007000c007c5670011000e00482450dee000c6bb800f11aa2c8400880691cea001c26d8013093e388c1ab807103aa006c01e82e700560fec03f842b0e8a348a009c00f0006004473a8e79084601a46bb8b21002606646c5809300e1004e1228547031e0bcc17f8357040e389a008c00300aa015c0288d77001e2c8446a86f7048a136c038810d03da07543a280c9015e214408f8252801f091437b800300e2043400881d5001e15142678df50026014402981b700aa01940f684b71a3e170c3538d090332016c4d6802c802709140348e75084639e401083fb040e082c01586b30bbe03bc19882a50026007a008c1d51a760e9c1d28e750846081c10582f31aa2348a007c003048a0b9c038810d03aa2c74034870900ae0db2001c245003a008c267800300e204343a0800f0d56169a007c74105ce0cac1698545099e1aac25a84b70d8211541d383df001e001c71180330061003e0ea8011144201bc0cc80e7005e2eea001c01d0006003a011c0710046136c46a86f7048a04340ea811306ae027c36083dc8047007400184db001f1d04046400388760074007800300de008c01d8e57033a060c26c803e8047) (ReplayFast.packedGroup 5 0x24544898763002a32ea000c35d0332005c000885d014a21fc056810710f9000600b81e104260024000800b1166041c43e82890eca33ec3c087630f0a1fe438e83190d960ce408b8acf0f6614fc12a86730b5e19dc30d88d519be21dc289871715ae16240eb856f07c610fc00c8437073e000c25b84490e820aa40078a32803302a40e9815b015202ac01387130102028200bc0170ec633dc55a4017820e005c459828911bd005e08380a5001202c400b8103132e14e44a54017810a1d0a008c0b90332012445e400982be1584000400580120014023400d8ff20cfc29f861f0dd9002e052887e801313540044007832a0022002c4450011000e07a800880030024290815f032607541988049000600140058cff00023a6c4ff80930082001c1a887110386099c04e81170ace38fc2f083dc800f00240e682e7026e15c400c856301d613541ce400180121484198800b19fe000c024800705ce136c004833103aa057c02181c3032639ac767800102be07541a883310e22083c152844b0b360042003c009032600140058df10a420cc467f8003009207540af800d00560d4438881c3022e001c15e83a90082008c1128017041e159c0294017801214840af80170afa17a40ec810508b2007a00bc5930b321b1a003c30900023b3c16586a7000e0cc42cd8017041d003600484db0012064c002800b1be20cc446a800303aa057c71f807f0b96073415e8ae915de124453a400b8012002c3a380490006070401582e7038a015402f8063001a001446a83310326057c05284d7002e01fc011869d18221b4c110400b8012000c02a805f00920704173833103263a6c2b28016800b002400180490662064c29080051d36024c3b8800b0382017c17384d1002d002e004800b008206b422a81cd004217042b18100801734ec03181ac800b0024001800b000a018c02f874700ee1324070400b8012006c00181d50082008c11284d1001604440c086fd00b5002e004815f03260cc402480030036148467f80410046088c2a2801d09a207540828035041e0094110845f09fe1b4c01084b50962387415a800b0d8d009600481d5041e134400e830908ba09a4063804303863a0c08482a51c3a1b1c1db80330119008e19881d500ca0414079401d8b961a540e6401b8006003422a80e50036073434a80090a8a134425a401b801215142e585cd0975005e735803e800f38fc1ed4003822e0074012801b002e008c0018107000e01240ea802b005200243598cfd066214842b380d9007e024c4ff8e9b0a8a07542f085df1d9e0e7401684a9047a06c40f68243048a0cdc45e83670ec633dc0ac843302fd)) (q (ReplayFast.packedGroup 1 0x146c19f808311a203dc6078a57009e1cb432686490019000e05288e1119200040038031067e20540098a38800300440008851020e029455a808719ee) (ReplayFast.packedGroup 0 0x8003000e22f2001c0010062000c40a8107014a237c1f6800511c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25031 : (runProg 6 (evenMask 217) (s25031,get4 s25031 0) p25031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h36 h56 h64 h72 h76 h80 h84 h103 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u100 := (R (R (R (R (R Z5378 u20 20) u36 36) u56 56) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z5393 u20 20) u56 56) u84 84) u103 103) u120 120)
  have good : Claims4 f s25031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,Z6064,Z1137,Z1137⟩,⟨Z1953,Z7045,Z1953,Z1953⟩,Z2769⟩,⟨⟨(R u8 Z260 8),Z5312,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1336,Z6272,Z1336,Z1336⟩,⟨Z2183,Z7513,Z2183,Z2183⟩,(R Z3022 u60 60)⟩,⟨⟨Z495,Z5455,Z495,Z495⟩,⟨(R u93 Z1491 93),Z6538,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2324 109),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5798 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1730,Z6731,Z1730,Z1730⟩,(R u49 Z2523 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5111 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1175,Z6118,Z1175,Z1175⟩,⟨Z1975,Z7091,Z1975,Z1975⟩,Z2805⟩,⟨⟨Z298,(R (R Z5341 u20 20) u84 84),Z298,Z298⟩,⟨Z1359,Z6404,Z1359,Z1359⟩,⟨Z2223,Z7559,Z2223,Z2223⟩,(R u124 Z3080 124)⟩,⟨⟨(R u12 Z522 12),Z5521,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z6582,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2359 109),Z3363⟩,⟨⟨Z883,Z5934,Z883,Z883⟩,⟨(R u39 Z1782 39),Z6798,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2557 113),Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5189 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,Z6150,Z1199,Z1199⟩,⟨(R u39 (R u8 Z2039 8) 39),Z7177,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5372 u20 20) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1403,Z6452,Z1403,Z1403⟩,⟨(R u12 Z2246 12),Z7703,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u12 Z569 12),Z5571,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1565 29),Z6620,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3496⟩,⟨⟨Z979,Z5984,Z979,Z979⟩,⟨(R u100 Z1855 100),Z6889,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u113 Z2605 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5238,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z6208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2149,Z7310,Z2149,Z2149⟩,(R u124 Z2983 124)⟩,⟨⟨Z406,(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),Z406,Z406⟩,⟨(R u124 Z1443 124),Z6486,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),Z7815,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5648 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1628 u64 64),Z6678,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u128 Z2478 128),Z3613⟩,⟨⟨Z1095,Z6018,Z1095,Z1095⟩,⟨Z1871,Z6971,Z1871,Z1871⟩,(R u124 (R u100 Z2668 100) 124),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5074 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z6072,Z1143,Z1143⟩,⟨Z1960,Z7059,Z1960,Z1960⟩,Z2779⟩,⟨⟨Z267,(R (R Z5316 u20 20) u84 84),Z267,Z267⟩,⟨Z1344,Z6284,Z1344,Z1344⟩,⟨Z2187,Z7524,Z2187,Z2187⟩,(R u124 Z3029 124)⟩,⟨⟨Z505,(R (R Z5477 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1495 93),Z6548,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2330 45),Z3319⟩,⟨⟨(R u80 Z758 80),(R (R Z5807 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6740,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u49 Z2527 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5123 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z6128,Z1182,Z1182⟩,⟨(R u39 Z1984 39),Z7110,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2831⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R (R Z5350 u20 20) u84 84),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨Z1370,Z6416,Z1370,Z1370⟩,⟨Z2230,Z7625,Z2230,Z2230⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z554,Z5530,Z554,Z554⟩,⟨(R u93 Z1529 93),Z6592,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2363 109),Z3399⟩,⟨⟨Z926,Z5954,Z926,Z926⟩,⟨Z1811,Z6831,Z1811,Z1811⟩,(R u49 Z2577 49),Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5195 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1204 8),Z6160,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2083,Z7206,Z2083,Z2083⟩,Z2952⟩,⟨⟨(R u8 Z357 8),(R (R (R (R Z5386 u20 20) u56 56) u84 84) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1408,Z6460,Z1408,Z1408⟩,⟨Z2269,Z7716,Z2269,Z2269⟩,Z3105⟩,⟨⟨(R u12 Z579 12),(R (R Z5582 u56 56) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1569 29),Z6636,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u109 Z2420 109),Z3505⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5994,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u100 Z1859 100),Z6903,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u113 Z2615 113),Z3811⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5257,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),Z6220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2154,Z7335,Z2154,Z2154⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z441 65),Z5420,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z6500,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),Z7846,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3228⟩,⟨⟨(R Z695 u16 16),Z5679,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6683,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2490 49),Z3618⟩,⟨⟨Z1111,Z6030,Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z6983,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2713 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5081 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1147,Z6082,Z1147,Z1147⟩,⟨Z1965,Z7082,Z1965,Z1965⟩,(R Z2783 u120 120)⟩,⟨⟨Z290,(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),Z290,Z290⟩,⟨Z1349,Z6366,Z1349,Z1349⟩,⟨Z2198,Z7537,Z2198,Z2198⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z509 u76 76),Z5493,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1499 93),Z6556,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2334 45),Z3326⟩,⟨⟨(R u80 Z806 80),(R (R Z5848 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1751 100),Z6752,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u49 Z2532 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,Z6136,Z1190,Z1190⟩,⟨(R u39 Z1996 39),Z7120,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5358 u20 20) u84 84),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1391,Z6424,Z1391,Z1391⟩,⟨Z2236,Z7660,Z2236,Z2236⟩,(R u124 Z3088 124)⟩,⟨⟨Z558,Z5540,Z558,Z558⟩,⟨(R u93 Z1534 93),Z6604,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2383 45),Z3456⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5962,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u100 Z1847 100),Z6840,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u49 Z2587 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,Z6186,Z1229,Z1229⟩,⟨(R u109 Z2116 109),Z7240,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2967 u60 60)⟩,⟨⟨(R u8 Z365 8),(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1412,Z6468,Z1412,Z1412⟩,⟨(R u124 Z2274 124),Z7761,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5591,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1590 93),Z6654,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2456 u64 64),Z3536⟩,⟨⟨(R u29 Z1044 29),Z6002,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1863 100),Z6946,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2628,Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5281 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z6246,Z1321,Z1321⟩,⟨Z2171,Z7349,Z2171,Z2171⟩,Z2997⟩,⟨⟨Z459,Z5430,Z459,Z459⟩,⟨(R u29 Z1483 29),Z6512,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2316 109),(R u128 Z3242 128)⟩,⟨⟨(R u80 Z711 80),Z5718,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1644 80),Z6704,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2506 113),Z3633⟩,⟨⟨Z1124,Z6038,Z1124,Z1124⟩,⟨Z1936,Z6993,Z1936,Z1936⟩,Z2731,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5091,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,Z6096,Z1158,Z1158⟩,⟨Z1971,Z7086,Z1971,Z1971⟩,Z2787⟩,⟨⟨(R Z294 u72 72),(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,Z6372,Z1355,Z1355⟩,⟨Z2209,Z7542,Z2209,Z2209⟩,Z3042⟩,⟨⟨(R u12 Z516 12),Z5512,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1504 29),Z6572,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2338 45),Z3333⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5883,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1755,Z6760,Z1755,Z1755⟩,(R u113 Z2553 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5164,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z6142,Z1195,Z1195⟩,⟨(R u39 Z2001 39),Z7145,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z347 u72 72),(R (R Z5364 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1396,Z6434,Z1396,Z1396⟩,⟨Z2240,Z7665,Z2240,Z2240⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z562 u76 76),Z5557,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z6610,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3465⟩,⟨⟨Z936,Z5974,Z936,Z936⟩,⟨(R u100 Z1851 100),Z6865,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u49 Z2591 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5226,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6196,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z2133 u97 97),Z7265,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z2973 124)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5407 u20 20) u84 84),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1419 12),Z6476,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z7800,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3175⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5621 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z6666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2460 u16 16) u64 64),Z3566⟩,⟨⟨(R u93 Z1077 93),Z6010,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1867 100),Z6950,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60),Z3848⟩⟩,⟨⟨⟨Z244,Z5296,Z244,Z244⟩,⟨Z1328,Z6256,Z1328,Z1328⟩,⟨Z2177,Z7492,Z2177,Z2177⟩,Z3015⟩,⟨⟨(R u12 Z475 12),Z5445,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1487 93),Z6524,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2320 109),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z724,(R (R Z5734 u56 56) u120 120),Z724,Z724⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6719,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u113 Z2512 113),Z3644⟩,⟨⟨Z1133,Z6054,Z1133,Z1133⟩,⟨Z1943,Z7029,Z1943,Z1943⟩,Z2754,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5057 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1139,Z6066,Z1139,Z1139⟩,⟨Z1954,Z7046,Z1954,Z1954⟩,Z2770⟩,⟨⟨(R u8 Z261 8),(R (R Z5313 u20 20) u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1341,Z6274,Z1341,Z1341⟩,⟨Z2184,Z7514,Z2184,Z2184⟩,(R Z3023 u60 60)⟩,⟨⟨Z502,(R (R Z5460 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1492 93),Z6540,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2325 109),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u80 Z755 80),Z5800,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1733 u33 33) u36 36),Z6732,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,(R u49 Z2524 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5113,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1179,Z6120,Z1179,Z1179⟩,⟨Z1976,Z7092,Z1976,Z1976⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z299 u72 72),(R (R Z5343 u20 20) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,Z6408,Z1360,Z1360⟩,⟨Z2224,Z7570,Z2224,Z2224⟩,(R u124 Z3081 124)⟩,⟨⟨Z531,Z5523,Z531,Z531⟩,⟨(R u29 Z1510 29),Z6584,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2360 109),Z3392⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5938,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6818,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u113 Z2558 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5192,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z6152,Z1200,Z1200⟩,⟨(R u8 Z2045 8),Z7180,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z5383 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1404,Z6454,Z1404,Z1404⟩,⟨(R u12 Z2249 12),Z7705,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u12 Z573 12),(R (R Z5573 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1566 29),Z6624,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u45 Z2398 45),Z3498⟩,⟨⟨Z980,Z5988,Z980,Z980⟩,⟨(R u100 Z1856 100),Z6890,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u113 Z2612 113),Z3797⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5243 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z6212,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z7311,Z2150,Z2150⟩,(R u124 Z2984 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5417 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1446 124),Z6488,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2301 45),Z7825,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5649 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6680,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u80 Z2479 80),Z3614⟩,⟨⟨Z1101,Z6020,Z1101,Z1101⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6974,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2682 49),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5075 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,Z6074,Z1144,Z1144⟩,⟨Z1962,Z7060,Z1962,Z1962⟩,Z2780⟩,⟨⟨Z281,(R (R Z5318 u20 20) u84 84),Z281,Z281⟩,⟨Z1345,Z6354,Z1345,Z1345⟩,⟨Z2188,Z7531,Z2188,Z2188⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z506 u76 76),Z5479,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1496 93),Z6550,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2331 45),Z3320⟩,⟨⟨(R u80 Z759 80),(R (R Z5812 u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1737 u33 33),Z6741,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2528 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5125,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,Z6130,Z1184,Z1184⟩,⟨(R u39 Z1987 39),Z7111,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R (R Z5351 u20 20) u84 84),(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1380,Z6417,Z1380,Z1380⟩,⟨Z2232,Z7635,Z2232,Z2232⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z555,Z5531,Z555,Z555⟩,⟨(R u93 Z1531 93),Z6594,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2364 109),Z3434⟩,⟨⟨Z927,Z5956,Z927,Z927⟩,⟨(R (R Z1817 u97 97) u103 103),Z6832,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2578 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5196 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1209 8),Z6164,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 Z2084 45),Z7207,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2953⟩,⟨⟨(R u8 Z359 8),(R (R Z5388 u20 20) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1409,Z6462,Z1409,Z1409⟩,⟨(R u100 Z2270 100),Z7725,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z580 12),(R (R Z5583 u56 56) u120 120),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),Z6640,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 Z2421 109),Z3506⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5996,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u100 Z1860 100),Z6906,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u113 Z2616 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5259,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z6224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z7344,Z2156,Z2156⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z446 65),Z5422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z6501,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2313 109),(R Z3234 u64 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z5703 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1640 80),Z6684,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u49 Z2492 49),Z3619⟩,⟨⟨Z1114,Z6032,Z1114,Z1114⟩,⟨(R (R Z1920 u97 97) u103 103),Z6984,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2714 113),Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5082 u20 20) u84 84),Z35,Z35⟩,⟨Z1148,Z6084,Z1148,Z1148⟩,⟨Z1966,Z7083,Z1966,Z1966⟩,(R Z2784 u120 120)⟩,⟨⟨Z291,(R (R Z5325 u20 20) u84 84),Z291,Z291⟩,⟨Z1350,Z6369,Z1350,Z1350⟩,⟨Z2199,Z7539,Z2199,Z2199⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z511 u76 76),(R (R Z5504 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1501 29),Z6560,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2335 45),Z3327⟩,⟨⟨(R u80 Z807 80),(R (R Z5849 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u100 Z1752 100),Z6753,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u113 Z2549 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z6137,Z1191,Z1191⟩,⟨(R u39 Z1997 39),Z7121,(R u39 Z1997 39),(R u39 Z1997 39)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u39 Z320 39),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1392,Z6428,Z1392,Z1392⟩,⟨Z2237,Z7662,Z2237,Z2237⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z559 u76 76),Z5541,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1535 93),Z6605,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3460⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5964,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u100 Z1848 100),Z6856,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u49 Z2588 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5207 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6188,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),Z7241,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2969 u60 60)⟩,⟨⟨(R u8 Z366 8),(R (R Z5401 u20 20) u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1413,Z6470,Z1413,Z1413⟩,⟨(R u124 (R u100 Z2276 100) 124),Z7769,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5594 u56 56) u120 120),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1591 93),Z6656,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2457 u16 16),Z3543⟩,⟨⟨(R Z1065 u17 17),Z6004,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u100 Z1864 100),Z6947,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5283,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z6248,Z1322,Z1322⟩,⟨Z2172,Z7351,Z2172,Z2172⟩,Z2999⟩,⟨⟨(R u12 Z463 12),Z5434,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1484 93),Z6514,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2317 109),Z3263⟩,⟨⟨(R u80 Z712 80),(R (R Z5721 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1646 80),Z6713,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u113 Z2507 113),Z3639⟩,⟨⟨Z1125,Z6046,Z1125,Z1125⟩,⟨Z1937,Z7009,Z1937,Z1937⟩,Z2734,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5093,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z6102,Z1167,Z1167⟩,⟨Z1972,Z7087,Z1972,Z1972⟩,(R u39 Z2801 39)⟩,⟨⟨(R Z295 u72 72),(R (R Z5338 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,Z6382,Z1356,Z1356⟩,⟨Z2211,Z7543,Z2211,Z2211⟩,Z3044⟩,⟨⟨(R u12 Z517 12),(R (R Z5517 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1506 29),Z6576,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2339 45),Z3337⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5907,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1756,Z6768,Z1756,Z1756⟩,(R u113 Z2554 113),Z3737⟩⟩,⟨⟨⟨Z88,(R (R Z5174 u56 56) u120 120),Z88,Z88⟩,⟨Z1196,Z6144,Z1196,Z1196⟩,⟨Z2030,Z7149,Z2030,Z2030⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5368 u20 20) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1400,Z6436,Z1400,Z1400⟩,⟨Z2241,Z7680,Z2241,Z2241⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z563 u76 76),Z5558,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),Z6612,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 Z2394 45),Z3488⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5978,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u100 Z1852 100),Z6876,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u113 Z2602 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5229,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6200,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2136,Z7269,Z2136,Z2136⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u12 Z1425 12),Z6478,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z7801,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5623,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1595 93),Z6668,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2461 u16 16) u64 64),Z3585⟩,⟨⟨(R u93 Z1082 93),Z6012,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1868 100),Z6951,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z3850⟩⟩,⟨⟨⟨Z247,Z5297,Z247,Z247⟩,⟨Z1329,Z6260,Z1329,Z1329⟩,⟨Z2178,Z7493,Z2178,Z2178⟩,Z3016⟩,⟨⟨Z478,(R (R Z5450 u56 56) u120 120),Z478,Z478⟩,⟨(R u93 Z1488 93),Z6528,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2321 109),(R u128 Z3300 128)⟩,⟨⟨(R Z745 u16 16),(R (R Z5748 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6720,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u113 Z2515 113),Z3647⟩,⟨⟨Z1134,Z6056,Z1134,Z1134⟩,⟨Z1945,Z7037,Z1945,Z1945⟩,(R Z2756 u56 56),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5064,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z6068,Z1140,Z1140⟩,⟨Z1956,Z7054,Z1956,Z1956⟩,Z2777⟩,⟨⟨(R u8 Z262 8),(R (R Z5314 u20 20) u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1342,Z6276,Z1342,Z1342⟩,⟨Z2185,Z7522,Z2185,Z2185⟩,(R Z3024 u60 60)⟩,⟨⟨Z503,Z5462,Z503,Z503⟩,⟨(R u93 Z1493 93),Z6542,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2326 109),Z3317⟩,⟨⟨(R u80 Z756 80),Z5801,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1734 u33 33) u36 36),Z6736,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R u49 Z2525 49),Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,Z6122,Z1180,Z1180⟩,⟨(R u39 Z1978 39),Z7093,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R Z2809 u56 56)⟩,⟨⟨Z300,(R (R Z5345 u20 20) u84 84),Z300,Z300⟩,⟨Z1368,Z6412,Z1368,Z1368⟩,⟨Z2225,Z7589,Z2225,Z2225⟩,(R u124 Z3082 124)⟩,⟨⟨Z550,Z5526,Z550,Z550⟩,⟨(R u93 Z1527 93),Z6586,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2361 109),Z3395⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5942,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u100 Z1799 100),Z6821,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2575,Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5193 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1201,Z6154,Z1201,Z1201⟩,⟨(R u100 Z2067 100),Z7181,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2942⟩,⟨⟨(R u8 Z354 8),(R (R Z5384 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1406,Z6456,Z1406,Z1406⟩,⟨(R u12 Z2255 12),Z7710,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u12 Z574 12),Z5575,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1567 29),Z6632,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2409 109),Z3500⟩,⟨⟨Z981,Z5990,Z981,Z981⟩,⟨(R u100 Z1857 100),Z6893,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u113 Z2613 113),Z3799⟩⟩,⟨⟨⟨Z141,Z5246,Z141,Z141⟩,⟨(R u93 Z1287 93),Z6214,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z7312,Z2151,Z2151⟩,(R u124 Z2985 124)⟩,⟨⟨(R u65 Z434 65),Z5418,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1452 124),Z6494,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2302 45),Z7835,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3209⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5676 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6681,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u128 (R u80 Z2480 80) 128),Z3615⟩,⟨⟨Z1107,Z6022,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6975,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2693 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5076 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,Z6076,Z1145,Z1145⟩,⟨Z1963,Z7061,Z1963,Z1963⟩,(R Z2781 u120 120)⟩,⟨⟨Z282,(R (R Z5320 u20 20) u84 84),Z282,Z282⟩,⟨Z1347,Z6356,Z1347,Z1347⟩,⟨Z2189,Z7532,Z2189,Z2189⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z507 u76 76),Z5480,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1497 93),Z6552,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2332 45),Z3321⟩,⟨⟨Z767,(R (R Z5813 u56 56) u120 120),Z767,Z767⟩,⟨(R u100 Z1749 100),Z6745,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u49 Z2530 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5134 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z6132,Z1186,Z1186⟩,⟨(R u39 Z1989 39),Z7118,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2835 u120 120)⟩,⟨⟨(R u8 Z308 8),(R (R Z5352 u20 20) u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1388,Z6418,Z1388,Z1388⟩,⟨Z2233,Z7644,Z2233,Z2233⟩,(R u124 Z3086 124)⟩,⟨⟨Z556,Z5533,Z556,Z556⟩,⟨(R u93 Z1532 93),Z6601,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2365 109),Z3451⟩,⟨⟨Z928,Z5958,Z928,Z928⟩,⟨(R u100 Z1845 100),Z6835,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u49 Z2579 49),Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5197 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1215 8),Z6172,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2110 109),Z7209,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2963⟩,⟨⟨(R u8 Z360 8),(R (R Z5389 u20 20) u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,Z6464,Z1410,Z1410⟩,⟨(R u124 Z2271 124),Z7741,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z581 12),Z5586,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1581 93),Z6644,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u109 Z2424 109),Z3525⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5998,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u100 Z1861 100),Z6909,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u113 Z2617 113),Z3816⟩⟩,⟨⟨⟨Z218,(R (R Z5264 u56 56) u120 120),Z218,Z218⟩,⟨(R Z1304 u81 81),Z6228,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2159,Z7345,Z2159,Z2159⟩,Z2989⟩,⟨⟨(R u65 Z447 65),(R (R Z5427 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z6504,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2314 109),(R Z3235 u64 64)⟩,⟨⟨(R u80 Z709 80),(R (R Z5704 u56 56) u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6692,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u49 Z2496 49),Z3620⟩,⟨⟨Z1119,Z6034,Z1119,Z1119⟩,⟨Z1924,Z6985,Z1924,Z1924⟩,(R u113 Z2719 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z6088,Z1154,Z1154⟩,⟨Z1967,Z7084,Z1967,Z1967⟩,Z2785⟩,⟨⟨Z292,(R (R Z5329 u20 20) u84 84),Z292,Z292⟩,⟨Z1353,Z6370,Z1353,Z1353⟩,⟨Z2203,Z7540,Z2203,Z2203⟩,(R u124 Z3035 124)⟩,⟨⟨Z512,(R (R Z5505 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1502 29),Z6564,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2336 45),Z3328⟩,⟨⟨(R u80 Z813 80),Z5852,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u100 Z1753 100),Z6756,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2551 113),Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5161 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z6138,Z1193,Z1193⟩,⟨(R u39 Z1998 39),Z7122,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2839 u103 103)⟩,⟨⟨Z340,(R (R Z5361 u20 20) u84 84),Z340,Z340⟩,⟨Z1394,Z6430,Z1394,Z1394⟩,⟨Z2238,Z7663,Z2238,Z2238⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z560 u76 76),Z5552,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1536 93),Z6606,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2385 45),Z3462⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5966,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u100 Z1849 100),Z6860,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u49 Z2589 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5218 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6192,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z7244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u8 Z369 8),(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1414,Z6472,Z1414,Z1414⟩,⟨(R u100 Z2279 100),Z7789,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z618,Z5599,Z618,Z618⟩,⟨(R u93 Z1592 93),Z6660,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2458 u16 16) u64 64),Z3547⟩,⟨⟨(R u93 Z1070 93),Z6006,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1865 100),Z6948,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3842⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5284,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z6252,Z1323,Z1323⟩,⟨Z2175,Z7370,Z2175,Z2175⟩,Z3011⟩,⟨⟨(R u12 Z471 12),(R (R Z5439 u56 56) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1485 93),Z6516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2318 109),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u80 Z713 80),Z5723,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u80 Z1649 80),Z6714,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2508 113),Z3641⟩,⟨⟨Z1128,Z6048,Z1128,Z1128⟩,⟨Z1940,Z7013,Z1940,Z1940⟩,Z2742,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5098 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1169,Z6106,Z1169,Z1169⟩,⟨Z1973,Z7088,Z1973,Z1973⟩,Z2802⟩,⟨⟨(R Z296 u72 72),(R (R Z5339 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,Z6384,Z1357,Z1357⟩,⟨Z2212,Z7544,Z2212,Z2212⟩,Z3051⟩,⟨⟨(R u12 Z518 12),Z5519,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),Z6578,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2356 109),Z3339⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5922,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1763 u97 97),Z6771,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2555 113),Z3738⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5177,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z6146,Z1197,Z1197⟩,⟨(R u39 Z2032 39),Z7150,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,Z6440,Z1401,Z1401⟩,⟨Z2242,Z7689,Z2242,Z2242⟩,(R u124 Z3094 124)⟩,⟨⟨(R u12 Z567 12),(R (R Z5568 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1556 29),Z6614,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 Z2395 45),Z3489⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5980,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u100 Z1853 100),Z6885,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u113 Z2603 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5231 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z6202,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2144,Z7274,Z2144,Z2144⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5410 u20 20) u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6480,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z7806,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5624,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1606,Z6674,Z1606,Z1606⟩,(R u80 Z2470 80),Z3589⟩,⟨⟨(R u93 Z1083 93),Z6014,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1869 100),Z6952,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z3854⟩⟩,⟨⟨⟨(R u8 Z250 8),(R (R Z5308 u56 56) u120 120),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1330,Z6264,Z1330,Z1330⟩,⟨Z2180,Z7503,Z2180,Z2180⟩,Z3018⟩,⟨⟨Z491,Z5452,Z491,Z491⟩,⟨(R u93 Z1489 93),Z6534,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2322 109),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5749 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z6723,Z1712,Z1712⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3649⟩,⟨⟨Z1135,Z6058,Z1135,Z1135⟩,⟨Z1946,Z7039,Z1946,Z1946⟩,(R Z2757 u56 56),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5071,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,Z6070,Z1142,Z1142⟩,⟨Z1957,Z7057,Z1957,Z1957⟩,Z2778⟩,⟨⟨(R u8 Z263 8),(R (R Z5315 u20 20) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1343,Z6280,Z1343,Z1343⟩,⟨Z2186,Z7523,Z2186,Z2186⟩,(R u124 Z3028 124)⟩,⟨⟨Z504,Z5463,Z504,Z504⟩,⟨(R u93 Z1494 93),Z6544,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2328 109),Z3318⟩,⟨⟨(R u80 Z757 80),(R (R Z5803 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1735 u33 33) u36 36),Z6737,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R u49 Z2526 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5118,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,Z6124,Z1181,Z1181⟩,⟨(R u39 Z1983 39),Z7107,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2828⟩,⟨⟨(R u8 Z303 8),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1369,Z6414,Z1369,Z1369⟩,⟨Z2229,Z7605,Z2229,Z2229⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z551,(R (R Z5528 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1528 93),Z6588,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2362 109),Z3397⟩,⟨⟨(R Z908 u17 17),Z5946,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u100 Z1800 100),Z6822,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u49 Z2576 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5194 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,Z6156,Z1203,Z1203⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7205,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z2946⟩,⟨⟨(R u8 Z356 8),(R (R Z5385 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1407,Z6458,Z1407,Z1407⟩,⟨(R (R Z2263 u36 36) u60 60),Z7714,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u12 Z575 12),Z5576,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1568 29),Z6634,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u109 Z2412 109),Z3503⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5992,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u100 Z1858 100),Z6894,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u113 Z2614 113),Z3800⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5254 u56 56) u120 120),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1292 93),Z6216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z7314,Z2152,Z2152⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z440 65),Z5419,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6496,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2303 45),Z7844,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3211⟩,⟨⟨(R Z694 u16 16),Z5678,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6682,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u128 (R u80 Z2481 80) 128),Z3617⟩,⟨⟨Z1108,Z6024,Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z6982,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2708 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5079 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z6080,Z1146,Z1146⟩,⟨Z1964,Z7066,Z1964,Z1964⟩,(R Z2782 u120 120)⟩,⟨⟨Z283,(R (R Z5322 u20 20) u84 84),Z283,Z283⟩,⟨Z1348,Z6362,Z1348,Z1348⟩,⟨Z2197,Z7533,Z2197,Z2197⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z508 u76 76),(R (R Z5490 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1498 93),Z6554,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2333 45),Z3325⟩,⟨⟨Z776,Z5816,Z776,Z776⟩,⟨(R u100 Z1750 100),Z6748,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u49 Z2531 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5139,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,Z6134,Z1187,Z1187⟩,⟨(R u39 Z1994 39),Z7119,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z5356 u20 20) u84 84),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1389,Z6420,Z1389,Z1389⟩,⟨Z2235,Z7652,Z2235,Z2235⟩,(R u124 Z3087 124)⟩,⟨⟨Z557,(R (R Z5538 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1533 93),Z6602,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2382,Z3452⟩,⟨⟨Z929,Z5960,Z929,Z929⟩,⟨(R u100 Z1846 100),Z6837,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u49 Z2586 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5202 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6184,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2115 109),Z7230,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2965⟩,⟨⟨(R u8 Z363 8),(R (R Z5397 u20 20) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1411,Z6466,Z1411,Z1411⟩,⟨(R u100 Z2273 100),Z7742,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z585 12),Z5589,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1582 93),Z6648,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2435,Z3531⟩,⟨⟨(R Z988 u81 81),Z6000,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 Z1862 100),Z6921,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2626,Z3821⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5278,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z6244,Z1307,Z1307⟩,⟨Z2166,Z7346,Z2166,Z2166⟩,Z2991⟩,⟨⟨Z455,Z5429,Z455,Z455⟩,⟨(R u29 Z1474 29),Z6508,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2315 109),Z3237⟩,⟨⟨(R u80 Z710 80),Z5707,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1643,Z6696,Z1643,Z1643⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3632⟩,⟨⟨Z1122,Z6036,Z1122,Z1122⟩,⟨Z1930,Z6986,Z1930,Z1930⟩,(R u113 Z2720 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5087 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,Z6092,Z1155,Z1155⟩,⟨Z1969,Z7085,Z1969,Z1969⟩,(R Z2786 u120 120)⟩,⟨⟨Z293,(R (R Z5331 u20 20) u84 84),Z293,Z293⟩,⟨Z1354,Z6371,Z1354,Z1354⟩,⟨Z2204,Z7541,Z2204,Z2204⟩,Z3037⟩,⟨⟨(R u12 Z513 12),Z5508,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1503 29),Z6570,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2337 45),Z3331⟩,⟨⟨(R u80 Z819 80),(R (R Z5871 u56 56) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u100 Z1754 100),Z6757,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u113 Z2552 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5163,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,Z6140,Z1194,Z1194⟩,⟨(R u39 Z1999 39),Z7129,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2893⟩,⟨⟨Z343,(R (R Z5362 u20 20) u84 84),Z343,Z343⟩,⟨Z1395,Z6432,Z1395,Z1395⟩,⟨Z2239,Z7664,Z2239,Z2239⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z561 u76 76),(R (R Z5555 u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1553,Z6608,Z1553,Z1553⟩,(R u45 Z2386 45),Z3463⟩,⟨⟨(R Z934 u81 81),Z5968,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u100 Z1850 100),Z6861,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u49 Z2590 49),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5222,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6194,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2128 109),Z7249,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u8 Z372 8),(R (R Z5406 u20 20) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u12 Z1416 12),Z6474,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u124 Z2280 124),Z7799,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5604 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z6664,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2459 u16 16) u64 64),Z3564⟩,⟨⟨(R u93 Z1076 93),Z6008,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1866 100),Z6949,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R (R Z2651 u20 20) u36 36) u56 56),Z3843⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5294 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,Z6254,Z1327,Z1327⟩,⟨Z2176,Z7390,Z2176,Z2176⟩,Z3012⟩,⟨⟨(R u12 Z472 12),Z5442,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1486 93),Z6520,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2319 109),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z722,Z5724,Z722,Z722⟩,⟨(R u128 Z1650 128),Z6715,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u113 Z2511 113),Z3642⟩,⟨⟨Z1132,Z6052,Z1132,Z1132⟩,⟨Z1941,Z7014,Z1941,Z1941⟩,Z2743,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5106,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,Z6114,Z1172,Z1172⟩,⟨Z1974,Z7089,Z1974,Z1974⟩,(R u39 Z2804 39)⟩,⟨⟨(R Z297 u72 72),(R (R Z5340 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,Z6402,Z1358,Z1358⟩,⟨Z2220,Z7546,Z2220,Z2220⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u12 Z519 12),Z5520,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),Z6580,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2357 109),Z3341⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5926,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1765,Z6772,Z1765,Z1765⟩,(R u113 Z2556 113),Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5188 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,Z6148,Z1198,Z1198⟩,⟨(R u39 (R u8 Z2034 8) 39),Z7165,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5371 u20 20) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1402,Z6450,Z1402,Z1402⟩,⟨Z2243,Z7698,Z2243,Z2243⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u12 Z568 12),Z5570,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1557 29),Z6616,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3495⟩,⟨⟨(R Z962 u17 17),Z5982,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u100 Z1854 100),Z6887,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u113 Z2604 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5233,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1266 29),Z6204,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2145,Z7285,Z2145,Z2145⟩,Z2978⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1440,Z6484,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z7810,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5634 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1627 u16 16),Z6676,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u128 (R u80 Z2471 80) 128),Z3591⟩,⟨⟨(R Z1091 u81 81),Z6016,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u100 Z1870 100),Z6953,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u124 (R u100 Z2662 100) 124),Z3855⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R Z5309 u56 56) u120 120),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1335,Z6268,Z1335,Z1335⟩,⟨Z2182,Z7504,Z2182,Z2182⟩,(R Z3020 u60 60)⟩,⟨⟨Z492,Z5453,Z492,Z492⟩,⟨(R u93 Z1490 93),Z6536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2323 109),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R Z747 u16 16),Z5752,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1729,Z6724,Z1729,Z1729⟩,Z2522,Z3651⟩,⟨⟨Z1136,Z6062,Z1136,Z1136⟩,⟨Z1948,Z7042,Z1948,Z1948⟩,Z2768,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25031 ok25031)
