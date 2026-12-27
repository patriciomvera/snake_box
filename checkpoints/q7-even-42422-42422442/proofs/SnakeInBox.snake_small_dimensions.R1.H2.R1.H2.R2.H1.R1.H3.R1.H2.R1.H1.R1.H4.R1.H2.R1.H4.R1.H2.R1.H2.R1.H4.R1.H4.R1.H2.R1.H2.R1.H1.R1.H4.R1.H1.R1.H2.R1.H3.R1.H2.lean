import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s37233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753999134952) (lf 91268994875406) (lf 57349)) (node (lf 10551960982613777367054) (lf 819738699561877528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516139) (lf 112160789856286) (lf 516139) (lf 516139)) (node (lf 12618104422856248573974) (lf 1130538756333289492) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 9739988966106397196292) (lf 3293443) (lf 91270471270436) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 1008913530592428078) (lf 11208532105) (lf 11208532105)) (node (lf 8657575985) (lf 138550143057966) (lf 8657575985) (lf 8657575985)) (node (lf 15101321431) (lf 1130511270421233712) (lf 15101321431) (lf 15101321431))) (node (node (lf 96216999387271) (lf 3473719) (lf 127555160834096) (lf 96216999387271)) (node (lf 25841409253391) (lf 1008922875703066708) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 9371909871923351961676) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 1071971070926241872) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 3309933) (lf 140753058660456) (lf 117108257235077)) (node (lf 99517816152213) (lf 100065222246416) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 1130500272888872972) (lf 7449665551) (lf 7449665551)) (node (lf 8523735087) (lf 107761266884616) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1335435) (lf 70926889558125) (lf 6789077440436839301140) (lf 1335435)) (node (lf 6509813777) (lf 1143997876692082712) (lf 6509813777) (lf 6509813777)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 778323) (lf 1130533258909286422) (lf 778323) (lf 778323))) (node (node (lf 13490004101) (lf 3293453) (lf 8560181053094384680996) (lf 13490004101)) (node (lf 15637815433) (lf 1144013272338382900) (lf 15637815433) (lf 15637815433)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 891813891691561016) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 44531361898505) (lf 3178821) (lf 8707800052675719594040) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 16912449603) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 614411) (lf 139653010145376) (lf 614411) (lf 614411)) (node (lf 16040911047) (lf 17181925504) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546408279848181778) (lf 3473789) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 31339772698647) (lf 9371900831738748370960) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 1098963530625744908) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 8707502790911056789516) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000343173) (lf 115457138711704186634747966) (lf 129752305074196) (lf 10000343173)) (node (lf 1400995) (lf 954852741804097566) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 7896125292435443646508) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3227941) (lf 101166210285606) (lf 1155085)) (node (lf 8633859947400709554314) (lf 918841539252813888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 116560447045686) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 1044942876092203076) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 3375445) (lf 9445624786226239815748) (lf 114908697059465)) (node (lf 12953460911) (lf 7379409277394614468624) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947084) (lf 1130494775062216712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908937) (lf 1108016360619688046) (lf 1908937) (lf 1908937))) (node (node (lf 118209782210711) (lf 774708755769425936) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 7379562404179991855128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 891797947900542990) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 9445525676248111906828) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617368583) (lf 1729453183866765376) (lf 96767089967126) (lf 2617368583)) (node (lf 1368103) (lf 864785697394393132) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 9371765740242601426990) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 1130517866820010022) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835717) (lf 3440943) (lf 9445831935316424818726) (lf 112711552835717)) (node (lf 130304007577741) (lf 954873085252239432) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 9371900858127027437632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 1130531063107223622) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013723795) (lf 3375457) (lf 134153707094086) (lf 12013723795)) (node (lf 16308953267) (lf 7084333429808762830864) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629901) (lf 1130533257969762312) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 6789077433839769534472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84122774184073) (lf 10939924496) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 6420241643651337650206) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 129751768203276) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 548871) (lf 140753999036600) (lf 8781478919489890746382) (lf 548871)) (node (lf 999886538786652302) (lf 918823944382414872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 138549069316126) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 792718756635082774) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9740205143287027277830) (lf 3514795) (lf 7305703376888051138596) (lf 9740205143287027277830)) (node (lf 15637815463) (lf 13087653934) (lf 15637815463) (lf 15637815463)) (node (lf 141300197728433) (lf 7379517383576880857140) (lf 141300197728433) (lf 141300197728433)) (node (lf 14967038111) (lf 1130517867491098672) (lf 14967038111) (lf 14967038111))) (node (node (lf 6420178585566483398790) (lf 3277113) (lf 135251742343216) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 1135023662652096579) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 9372081008709192351820) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 15570526312) (lf 7047274567) (lf 7047274567))) (node (node (lf 954862087250813074) (lf 3277173) (lf 140753327095916) (lf 954862087250813074)) (node (lf 134702591025301) (lf 105562780467216) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407054862) (lf 1130511268005314572) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1144045712696983726) (lf 114358336749576) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 7158066364012550996100) (lf 114852675792889672121417788) (lf 96766955749396) (lf 7158066364012550996100)) (node (lf 532497) (lf 878297595452440606) (lf 532497) (lf 532497)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037))) (node (node (lf 13490135177) (lf 3375389) (lf 129753378816036) (lf 13490135177)) (node (lf 1044931881714614408) (lf 954870335600754742) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728707) (lf 139650057355316) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 16845832248) (lf 843877) (lf 843877))) (node (node (lf 26939175837705) (lf 3342661) (lf 129754720993336) (lf 26939175837705)) (node (lf 35737416622125) (lf 17047249022) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 96767426125872) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 139647641436176) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 1153006726154289164) (lf 123159329734856) (lf 123159329734856)) (node (lf 64329148440629) (lf 9002677717688710758412) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11074117765) (lf 141304358953199) (lf 8707908119275567382548) (lf 11074117765)) (node (lf 10773348927599370608674) (lf 1008895937332641822) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1135012671898681516) (lf 117659287601196) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749))) (node (node (lf 5167521805) (lf 3162407) (lf 9445615762534310641702) (lf 5167521805)) (node (lf 26941055082509) (lf 1008911880586788928) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1071964473856475204) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559501) (lf 3359063) (lf 8781587035567761784900) (lf 114910844559501)) (node (lf 11879686289) (lf 86871082516496) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 882790748243132424) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 6493884492663606050824) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 878297594512916496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 7896107267041817853976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158293) (lf 10403037198) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 9445561705045130936332) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 17249067233) (lf 107762206408726) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 918841537910636588) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 105564793733166) (lf 12819292335) (lf 12819292335)) (node (lf 1135030266232471756) (lf 1130531060959739942) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 918828891648401546) (lf 3178801) (lf 8781478938181588418608) (lf 918828891648401546)) (node (lf 8707709976289488486564) (lf 13423370312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 9298167925027583557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1130534361642156102) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220629) (lf 3162467) (lf 9445804931310846591046) (lf 1220629)) (node (lf 31339638579221) (lf 7895990169053459496976) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132620) (lf 1130538755527983112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 8707601867903835865096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 828746454143238280) (lf 1144003925214478352) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515703) (lf 7084333437505344225310) (lf 1515703) (lf 1515703)) (node (lf 1098995421161226388) (lf 882790749048438804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421687) (lf 140746884644876) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1204357) (lf 1040507) (lf 108861181181966) (lf 1204357)) (node (lf 253977) (lf 963853888912908312) (lf 253977) (lf 253977)) (node (lf 1564851) (lf 7379481350381815316524) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 1130511268676403222) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 110510650499207) (lf 3227913) (lf 7305739405685070168100) (lf 110510650499207)) (node (lf 12416589989) (lf 878307492533633076) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151800) (lf 7896071253637961613364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321745) (lf 1130531061630828592) (lf 6510321745) (lf 6510321745))) (node (node (lf 783713206245908614) (lf 3473723) (lf 9445804919216218685488) (lf 783713206245908614)) (node (lf 91277957943849737030778894) (lf 14362894422) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 936859236700815496) (lf 138552693194836) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798663) (lf 15973179502) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3342711) (lf 9076870068527682142312) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7896107262643771342864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 10403020812) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 130851011411976) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 2483101701) (lf 9445872513900345131228) (lf 9445561709443177447444) (lf 2483101701)) (node (lf 6510092305) (lf 819741998096760862) (lf 6510092305) (lf 6510092305)) (node (lf 4094074925) (lf 9298023798844391161900) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 828752501791981604) (lf 1810587) (lf 1810587))) (node (node (lf 9814001136676590682123) (lf 3490077) (lf 140748495257636) (lf 9814001136676590682123)) (node (lf 1400875) (lf 12214362166) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 7896071254737473241142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 1107986673805738040) (lf 843843) (lf 843843))) (node (node (lf 3288473609) (lf 3408201) (lf 8707908139066776682552) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 6420151563962208682000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 59928551710733) (lf 698134917183275016) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621353597059760200) (lf 1130538761970434152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 86871619387416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229187940496) (lf 1130493675953225742) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724904574675183108148) (lf 8707601870102859120652) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221798021) (lf 9445881521099733975230) (lf 7305649325995941199894) (lf 13221798021)) (node (lf 11611185285) (lf 13087522846) (lf 11611185285) (lf 11611185285)) (node (lf 4362592287) (lf 138550008840236) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 1130538757407031332) (lf 6241820749) (lf 6241820749))) (node (node (lf 5167751181) (lf 3309863) (lf 8781587019075087368230) (lf 5167751181)) (node (lf 90671650296583557193433100) (lf 13087801408) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839069255) (lf 109964048269376) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 1107993270875504708) (lf 1990819) (lf 1990819))) (node (node (lf 7674638247921714299016) (lf 3490135) (lf 134153572876356) (lf 7674638247921714299016)) (node (lf 1466419) (lf 7379472327789397770256) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 936833943771676680) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 8781280757807751200776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301653) (lf 878307490117713936) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 9298077831044803428376) (lf 35737953542169) (lf 35737953542169)) (node (lf 12544200348022960848916) (lf 1062934733740933134) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13798732086116386390070) (lf 108861046964236) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10134610055) (lf 17249050817) (lf 127553416003606) (lf 10134610055)) (node (lf 11745419399) (lf 864786796906020910) (lf 11745419399) (lf 11745419399)) (node (lf 17114325167) (lf 112161863598126) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 1098969578946330662) (lf 8523620447) (lf 8523620447))) (node (node (lf 2080514063) (lf 3375413) (lf 7674737344151785357360) (lf 2080514063)) (node (lf 8707709976289488437388) (lf 963882476215304259) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 112163608428616) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1153030364848939078) (lf 15638241477) (lf 15638241477))) (node (node (lf 3556974613) (lf 3178857) (lf 134154378182736) (lf 3556974613)) (node (lf 33538930286613) (lf 7379508356586416799760) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436432399) (lf 666609718919331852) (lf 5436432399) (lf 5436432399)) (node (lf 1135037413930598604) (lf 8707610875103090622472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101165338624136) (lf 878288798956634136) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003847) (lf 16845537300) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896633) (lf 9445795892225754628108) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1204359) (lf 2089211) (lf 129751902421006) (lf 1204359)) (node (lf 2080579601) (lf 10201096216) (lf 2080579601) (lf 2080579601)) (node (lf 1466539) (lf 6715425585324827770924) (lf 1466539) (lf 1466539)) (node (lf 1108007568553853078) (lf 10403102742) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 9731907717) (lf 3490059) (lf 7305793448880598712356) (lf 9731907717)) (node (lf 15637880997) (lf 12080930868) (lf 15637880997) (lf 15637880997)) (node (lf 1597507) (lf 109963242962996) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 1098975076504469552) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1140973581) (lf 3375425) (lf 9076680890955053170744) (lf 1140973581)) (node (lf 131403384938639) (lf 15033172035) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 138552827412566) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577798375) (lf 16510050422) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 3375485) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 112159850332176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436416017) (lf 1062934733606715404) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9003074032256896827400) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483200005) (lf 9335178535360133824700) (lf 8707800032884510294036) (lf 2483200005)) (node (lf 352291) (lf 900806791725080606) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 7896107278036934131756) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971))) (node (node (lf 11476787339) (lf 3522847) (lf 96768163708966) (lf 11476787339)) (node (lf 15772000427) (lf 900825483422752832) (lf 15772000427) (lf 15772000427)) (node (lf 117111747322053) (lf 109963377180726) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 936856485035114564) (lf 1925349) (lf 1925349))) (node (node (lf 79724190736521) (lf 3359055) (lf 108864805060676) (lf 79724190736521)) (node (lf 1369129474381414416) (lf 83572547584016) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 59928551661581) (lf 1130484879457419272) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 1130537662727225452) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985488019) (lf 684626312694005776) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 95667712540696) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 828747553117241358) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 8707610877302113878028) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1543577607) (lf 70927023841377) (lf 7305658333195195957270) (lf 1543577607)) (node (lf 15369281669) (lf 783720904101576748) (lf 15369281669) (lf 15369281669)) (node (lf 8523341879) (lf 7084369475098456277038) (lf 8523341879) (lf 8523341879)) (node (lf 761933) (lf 1130511269750145062) (lf 761933) (lf 761933))) (node (node (lf 112711552835723) (lf 3457325) (lf 134151559610406) (lf 112711552835723)) (node (lf 130303739125925) (lf 1144019866924638272) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 112163071557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 1130517868967493702) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3473755) (lf 114362497499206) (lf 1543675923)) (node (lf 12282405043) (lf 9297933711458680799248) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 16845438984) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792429645) (lf 8781289765007005958152) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1677893641) (lf 954842291477438480) (lf 1677893641) (lf 1677893641)) (node (lf 1405158271937314840) (lf 123155503644696) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 117112149942421) (lf 1098963530759962638) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 8707800028486463782924) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 140747555733526) (lf 13355901063)) (node (lf 100617059360903) (lf 900827139535339566) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575921) (lf 117659421818926) (lf 4362575921) (lf 4362575921)) (node (lf 6376054815) (lf 1153012774474874918) (lf 6376054815) (lf 6376054815))) (node (node (lf 81604190059559036492267526) (lf 3522869) (lf 114361021104176) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 13691805772) (lf 34637904994343) (lf 34637904994343)) (node (lf 12101424440460528091144) (lf 139651399532616) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676901) (lf 1044949473161969744) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 3309929) (lf 9445831958406169002064) (lf 99516071190675)) (node (lf 64324987297813) (lf 7084369458605781860368) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 1130493675819008012) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 8707655911099364409352) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 172045) (lf 783709902542848024) (lf 172045) (lf 172045)) (node (lf 12953526425) (lf 8265006123018195828766) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672326) (lf 1071941933398343700) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985321) (lf 90169483231246) (lf 17248985321) (lf 17248985321)))))) (node (node (node (node (node (lf 155653) (lf 1153056760913526968) (lf 7674638246268285353998) (lf 155653)) (node (lf 105014031999119) (lf 864780748853870616) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 116558836432926) (lf 417835) (lf 417835)) (node (lf 103367511432038389123694614) (lf 738675561106538518) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 8707610890496253411364) (lf 79791760533807327459983364)) (node (lf 15637733541) (lf 11677319203) (lf 15637733541) (lf 15637733541)) (node (lf 96718788228421268288241712) (lf 139649654702126) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17114603743) (lf 891809493645049904) (lf 17114603743) (lf 17114603743))) (node (node (lf 96217938927759) (lf 3506487) (lf 129754184122416) (lf 96217938927759)) (node (lf 34637770711055) (lf 14228414548) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 123158993305676) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3285391) (lf 130857722298476) (lf 117110136316053)) (node (lf 134702322573461) (lf 7527136352371890192400) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 828747552983023628) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140203773485231) (lf 9445615746041636225032) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1597579) (lf 68727329366109) (lf 82473304375316) (lf 1597579)) (node (lf 204817) (lf 774708756708950046) (lf 204817) (lf 204817)) (node (lf 2056347) (lf 9371756731943835041836) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 1071941933532561430) (lf 778315) (lf 778315))) (node (node (lf 10268844169) (lf 3162383) (lf 8781541981979301953572) (lf 10268844169)) (node (lf 15637880969) (lf 864791188510081078) (lf 15637880969) (lf 15637880969)) (node (lf 1614019) (lf 9298122882434240004148) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 1130512370469748792) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288473615) (lf 3195205) (lf 8781587028970692018232) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 16913031292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1062977065811017832) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 117657408552976) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 1130537656284774412) (lf 114912724066449) (lf 114912724066449)) (node (lf 16309182643) (lf 8781289767206029213708) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074084997) (lf 115457138711704186634616894) (lf 130851816718356) (lf 11074084997)) (node (lf 1466531) (lf 954849988058832926) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 112161729380396) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131))) (node (node (lf 3020005387) (lf 3260709) (lf 7305793449980110340134) (lf 3020005387)) (node (lf 1417261) (lf 954868679756505152) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 9298113876334496874550) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1130531062973005892) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559503) (lf 3391829) (lf 114362363281476) (lf 114910844559503)) (node (lf 11879702673) (lf 7526983229984559317008) (lf 11879702673) (lf 11879702673)) (node (lf 100344827939107644646129676) (lf 792718755695558664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 1130538762373087342) (lf 1925227) (lf 1925227))) (node (node (lf 6715326495144419672198) (lf 774698305241579536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 7822284261949826400280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 1130512367651176462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 101164465455116) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617434119) (lf 17249067261) (lf 9445525681745670045718) (lf 2617434119)) (node (lf 30239724199943) (lf 900814494413422636) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 7527136368864564609070) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 11141341222) (lf 14832804045) (lf 14832804045))) (node (node (lf 774698310208405636) (lf 3457327) (lf 7674674293757002055728) (lf 774698310208405636)) (node (lf 130304812884133) (lf 963880284506996808) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 117660629778496) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1062958374113345606) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161207443) (lf 3408225) (lf 135253218738246) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 7379481334988652527632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 1071941932593037320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 7305586267904576503816) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 101715094462613) (lf 9664225296) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 7084324430306089467934) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364932) (lf 747682760227078164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 130851279847436) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140753864818872) (lf 7674728318260832927758) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 918817891968114712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 139648580960286) (lf 1548459) (lf 1548459)) (node (lf 135804653068487) (lf 1130500273559961622) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9740205143287027277828) (lf 3547567) (lf 96768029491236) (lf 9740205143287027277828)) (node (lf 12416508041) (lf 1144009973803499566) (lf 12416508041) (lf 12416508041)) (node (lf 141300197695665) (lf 7527091336166825705524) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587295) (lf 11812429872) (lf 17114587295) (lf 17114587295))) (node (node (lf 711647915559436422) (lf 3309881) (lf 140749300564016) (lf 711647915559436422)) (node (lf 91277957880799342247591950) (lf 1144030864524427348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595131529) (lf 117661971955796) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 16846225512) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 3162487) (lf 135255903092846) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 9298023783451228373008) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322920488879407022094) (lf 891797947766325260) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 131407344877742) (lf 9445669789237164769288) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1089541) (lf 114852565098911132447113276) (lf 7674674278363839266836) (lf 1089541)) (node (lf 794641) (lf 810737553727979550) (lf 794641) (lf 794641)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1130494776941264932) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 130852890460196) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 963877534855512118) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1613893) (lf 9372080995515052818484) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1071957876786708536) (lf 942181) (lf 942181))) (node (node (lf 3288473613) (lf 3162439) (lf 130854232637496) (lf 3288473613)) (node (lf 26941189365777) (lf 1144052852273938499) (lf 26941189365777) (lf 26941189365777)) (node (lf 1679437) (lf 107762542403652) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1099005862830047336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 6641539518842936737816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912656949392) (lf 698139315632504846) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727329169461) (lf 82472767504396) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221601413) (lf 140204310388959) (lf 6125057705276382412822) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 1008913529518686238) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 9298122878036193493036) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1098968479434702884) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3211559) (lf 108862791794726) (lf 42334217707533)) (node (lf 59926672416805) (lf 1008913531800387648) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 138550679928886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 3408215) (lf 127556503011396) (lf 114910844559497)) (node (lf 106114751766673) (lf 6420241635954756255760) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871749) (lf 1130511267736879112) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 7674476113383164837896) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 810737552788455440) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 109961363914776) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 16845488142) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975260727) (lf 7674728317161321299980) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10134560903) (lf 17249067201) (lf 108861718052886) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1008900885470511148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 9298023799943902789678) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1062940781927301158) (lf 1826911) (lf 1826911))) (node (node (lf 918828891447050372) (lf 3211569) (lf 7674728336952530599984) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 1135017070347386952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 9371954901322555981888) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1098987171132375110) (lf 6778560549) (lf 6778560549))) (node (node (lf 1677893651) (lf 3195235) (lf 127557308317776) (lf 1677893651)) (node (lf 64325255864371) (lf 95667175669776) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854107422429315212) (lf 1153059502443986952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 9445471630853560107016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122707067016) (lf 1143993478645571600) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416639129) (lf 95668115193886) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 891797948303196180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 8707908114877520871436) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335429) (lf 1007731) (lf 114358739402766) (lf 1335429)) (node (lf 253969) (lf 963877532842246168) (lf 253969) (lf 253969)) (node (lf 1564843) (lf 7527055302971760164908) (lf 1564843) (lf 1564843)) (node (lf 999917328870719638) (lf 891797948437413910) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 10268778631) (lf 3260681) (lf 101166076067876) (lf 10268778631)) (node (lf 11879620745) (lf 900827139937992756) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231151792) (lf 105565196386356) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8657838173) (lf 1062946279485440048) (lf 8657838173) (lf 8657838173))) (node (node (lf 783713206178758790) (lf 3506491) (lf 7305793459875714990136) (lf 783713206178758790)) (node (lf 97318524510351) (lf 1135024762163740739) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 139652204838996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 16846274670) (lf 7986798631) (lf 7986798631))) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857885867424759956) (lf 109960827043856) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 16845471756) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 134149546344456) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630585349) (lf 9445872513900345131196) (lf 107762072190996) (lf 4630585349)) (node (lf 10625756967207314849808) (lf 864780749256523806) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 499765) (lf 9371810775139363586092) (lf 499765) (lf 499765)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3522845) (lf 8781695104366632828964) (lf 9597722763)) (node (lf 3154485291) (lf 13087719478) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 105565330604086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 1130538758749208632) (lf 942187) (lf 942187))) (node (node (lf 5435957257) (lf 3375437) (lf 9003074058645175894072) (lf 5435957257)) (node (lf 1369129474381430828) (lf 6641512492847125954576) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 59928820162629) (lf 698136016694919176) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 1071986464089030764) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615582834823) (lf 3539327) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957911) (lf 7527046284777389129752) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 747682759824424974) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 9445471633052583362572) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7231862348606289805445) (lf 9445881521099197104318) (lf 90170020102166) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 1134993975838007326) (lf 15369347237) (lf 15369347237)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 1153059504323035172) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017446539126980612) (lf 3326247) (lf 127554489745446) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 1135012670153392192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 9371846814931498893376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 1130538759554515012) (lf 1597603) (lf 1597603))) (node (node (lf 936845489248256140) (lf 3359067) (lf 135253084520516) (lf 936845489248256140)) (node (lf 3691421747) (lf 7527046280379342618640) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130517864806744072) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9445363544462503018504) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 918813493921341456) (lf 1677910025) (lf 1677910025)) (node (lf 1405158271937331252) (lf 116558433779736) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12544308438262509879316) (lf 1130533258372415502) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798700558169410289718) (lf 8781541968785162420236) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 141304224555201) (lf 130851950936086) (lf 11208351879)) (node (lf 12282290311) (lf 864786790463569966) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 9298077843139431333934) (lf 17114325151) (lf 17114325151)) (node (lf 6510338079) (lf 1130537658029604902) (lf 6510338079) (lf 6510338079))) (node (node (lf 3154255887) (lf 3391797) (lf 108863462883376) (lf 3154255887)) (node (lf 1433647) (lf 1008918477656555596) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 116561655005256) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1153059506604736582) (lf 15638241445) (lf 15638241445))) (node (node (lf 5704458261) (lf 3211625) (lf 135253889826896) (lf 5704458261)) (node (lf 31339638464533) (lf 7527082309176361648144) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376005703) (lf 1130484879725854732) (lf 6376005703) (lf 6376005703)) (node (lf 1135037413930598572) (lf 9445480638052814864392) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1302683) (lf 774708756306296856) (lf 1302683) (lf 1302683)) (node (lf 12416622745) (lf 7527136360068471586846) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 1044920335634071572) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249001705) (lf 9445831921022773657612) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1335431) (lf 2056435) (lf 130851414065166) (lf 1335431)) (node (lf 4362330137) (lf 13087473688) (lf 4362330137) (lf 4362330137)) (node (lf 1466523) (lf 7379508371979579588652) (lf 1466523) (lf 1466523)) (node (lf 9076798001593970114710) (lf 16845553686) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110510650499205) (lf 3522827) (lf 107763145932836) (lf 110510650499205)) (node (lf 15637717129) (lf 12080144436) (lf 15637717129) (lf 15637717129)) (node (lf 565315) (lf 112162266251316) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 1107982275759226928) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 26939175854093) (lf 3408193) (lf 108863999754296) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 15033983072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 139652339056726) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 16846340214) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327059) (lf 3391869) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 9298077826646756917264) (lf 1499191) (lf 1499191)) (node (lf 6510223377) (lf 1130533258238197772) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 9445795890026731372552) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630683653) (lf 2089087) (lf 9002947938064399990804) (lf 4630683653)) (node (lf 417827) (lf 918823944785068062) (lf 417827) (lf 417827)) (node (lf 1024061) (lf 109962706092076) (lf 1024061) (lf 1024061)) (node (lf 1728715) (lf 11007123492) (lf 1728715) (lf 1728715))) (node (node (lf 13624270987) (lf 3244321) (lf 8707655927592038826022) (lf 13624270987)) (node (lf 11745452171) (lf 900827140743299136) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342661) (lf 9298059833138968330294) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1130517868833275972) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015053) (lf 3408207) (lf 8781541999571487998020) (lf 97316511015053)) (node (lf 11879702701) (lf 6346391609265000529936) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947140) (lf 1130485978969063432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908967) (lf 1153059509154873452) (lf 1908967) (lf 1908967))) (node (node (lf 118208171532435) (lf 878285499884830736) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 7084360455804573614104) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 1130504671069667342) (lf 16309199059) (lf 16309199059)) (node (lf 16980549845) (lf 7674638245168773726220) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2617319431) (lf 70927023841345) (lf 91269531746326) (lf 2617319431)) (node (lf 99517413499013) (lf 783720897659125804) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7379517380278345973806) (lf 4228243487) (lf 4228243487)) (node (lf 1024093) (lf 891803996086911014) (lf 1024093) (lf 1024093))) (node (node (lf 95117487743109) (lf 3506477) (lf 135251071254566) (lf 95117487743109)) (node (lf 97318390243469) (lf 918844280247222307) (lf 97318390243469) (lf 97318390243469)) (node (lf 963880284776317062) (lf 9298077853035035983936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 13288824902) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 3490139) (lf 127556637229126) (lf 10134659219)) (node (lf 12148170899) (lf 9371720687753653223440) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 1044920334828765192) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792429613) (lf 6789068426640514777096) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3825410069) (lf 954870333050617872) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 9371954879332323426328) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470319253) (lf 1107970730014720014) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783975) (lf 9002947933666353479692) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 8707908120375079010326) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 918829992434565166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 9298122879135705120814) (lf 4362543153) (lf 4362543153)) (node (lf 1040479) (lf 1153059504457252902) (lf 1040479) (lf 1040479))) (node (node (lf 87420906365067) (lf 3359031) (lf 8707800048277673082928) (lf 87420906365067)) (node (lf 26941189316623) (lf 1135019264605519939) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 9372081006510169096264) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 1130531063778312272) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235091) (lf 3342697) (lf 129757942218856) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 7379517363785671557136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698375) (lf 747682759690207244) (lf 7449698375) (lf 7449698375)) (node (lf 1135037413527748780) (lf 9445525674049088651272) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1279072875734794252) (lf 810737553325326360) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1581241) (lf 105563719991326) (lf 1581241) (lf 1581241)) (node (lf 12617996332616565440534) (lf 1130534358286712852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248985273) (lf 8560027918612425900046) (lf 17248985273) (lf 17248985273)))))) (node (node (node (node (node (lf 90119) (lf 140753999134904) (lf 96766553096206) (lf 90119)) (node (lf 122606218043535) (lf 864774695835664408) (lf 122606218043535) (lf 122606218043535)) (node (lf 11585104751533025017898) (lf 117658348077086) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 135804116164807) (lf 747682760361295894) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9740205138888510980100) (lf 3449251) (lf 8781397866791225835556) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 11678277678) (lf 12416589991) (lf 12416589991)) (node (lf 141300197744817) (lf 9372080992216517935150) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321375) (lf 1130512369932877872) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911371) (lf 3178809) (lf 130853695766576) (lf 96217938911371)) (node (lf 61026049777679) (lf 14227767363) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 138552156323916) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1098992668690514000) (lf 7449944167) (lf 7449944167))) (node (node (lf 810731505810817156) (lf 3482023) (lf 134156257230956) (lf 810731505810817156)) (node (lf 101716973625493) (lf 7822284257551779889168) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322848423588385046542) (lf 1130504670935449612) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140203773452463) (lf 108860778528776) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1335443) (lf 114852675792889672658419804) (lf 7305649324896429572116) (lf 1335443)) (node (lf 532505) (lf 878296495940796446) (lf 532505) (lf 532505)) (node (lf 9224227824150015983770) (lf 7084369473998944649260) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 1130534358420930582) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3244303) (lf 114360215797796) (lf 110511187435657)) (node (lf 828759099600830600) (lf 900827140072210486) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 140752589668560) (lf 936849887965347896) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 44533509398543) (lf 3227973) (lf 9445669815625443835960) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 17046986878) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 85221681618958) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1130533264412213352) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546408279848181766) (lf 3539325) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 123154966773776) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556881) (lf 1107970729880502284) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056519836713138) (lf 7674512144379207122956) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221568645) (lf 115457138711704186097745982) (lf 134150351650836) (lf 13221568645)) (node (lf 1351717) (lf 963857187447791646) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 9298077842039919706156) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 5167489035) (lf 3309861) (lf 7674728331454972461094) (lf 5167489035)) (node (lf 59926403964965) (lf 963875879145463872) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 117659958689846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1062957274601717828) (lf 1892547) (lf 1892547))) (node (node (lf 97316510998665) (lf 3424597) (lf 8560226106682844512324) (lf 97316510998665)) (node (lf 106114751783057) (lf 7822131135164449013776) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114897932) (lf 1130500272620437512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 1153059509289091182) (lf 7449976939) (lf 7449976939))) (node (node (lf 7895918115861830975622) (lf 878296495001272336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 8265006119719660945432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 936833944174329870) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 8707691942095406694412) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764917767) (lf 141304359002337) (lf 7231952421693516349462) (lf 4764917767)) (node (lf 56628540203047) (lf 900827139401121836) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 7822284274044454305838) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 16845684774) (lf 16980353237) (lf 16980353237))) (node (node (lf 918813498284261508) (lf 3506479) (lf 101166881374256) (lf 918813498284261508)) (node (lf 130303739076749) (lf 13423108168) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 9371909865326282195008) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161436819) (lf 3490145) (lf 140750776959046) (lf 14161436819)) (node (lf 1482805) (lf 7527055287578597376016) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 1130534357481406472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 82472499068936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715094462601) (lf 13087408144) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 7527046288075924013086) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 1130494775867523092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 134149814779916) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 2056315) (lf 107761669537806) (lf 1106053)) (node (lf 999903581552459918) (lf 918841536568459288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 6641611587432091074604) (lf 1548443) (lf 1548443)) (node (lf 135804653068439) (lf 1130504671606538262) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 84122371432583) (lf 3178761) (lf 8707655926492527198244) (lf 84122371432583)) (node (lf 15637880999) (lf 1144009971319988270) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 100067638165556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 16845766704) (lf 1843297) (lf 1843297))) (node (node (lf 783705509597364358) (lf 3359035) (lf 9003074054247129382960) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 14362632278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 9371909876321398472788) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 15838961772) (lf 7449927751) (lf 7449927751))) (node (node (lf 954862087049461892) (lf 3252619) (lf 140753461313646) (lf 954862087049461892)) (node (lf 134702322458773) (lf 9371810759746200797200) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920488879004368910) (lf 1130512367516958732) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017663150) (lf 127552476479496) (lf 139654017663150) (lf 139654017663150)))) (node (node (node (lf 872488965) (lf 141304224719085) (lf 101165002326036) (lf 872488965)) (node (lf 794689) (lf 810734798842003486) (lf 794689) (lf 794689)) (node (lf 532541) (lf 7896071249239915102252) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 792723704772952100) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3440925) (lf 134151425392676) (lf 1138699)) (node (lf 1044936280432230536) (lf 1008906383028650038) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734412161093) (lf 7527136373262611120182) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 1130534360702631992) (lf 827427) (lf 827427))) (node (node (lf 5435957261) (lf 3293511) (lf 135252279214136) (lf 5435957261)) (node (lf 35737416622097) (lf 5829855753602429288464) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551710789) (lf 129752774959212) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 1130537662458789992) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301511) (lf 3441023) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 7084261376612771282968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734800) (lf 698140415144149006) (lf 123159329734800) (lf 123159329734800)) (node (lf 64328208916533) (lf 7305649320498383061004) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 11074183301) (lf 9445881521099734106334) (lf 6789140491931134230550) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 10940039198) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 9371909854331165917228) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 1130537657895387172) (lf 8389402717) (lf 8389402717))) (node (node (lf 3020005381) (lf 3227943) (lf 9445624769733565399078) (lf 3020005381)) (node (lf 59926672416781) (lf 12886237248) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 139650191573046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1098986071620747332) (lf 1925283) (lf 1925283))) (node (node (lf 792713258540826760) (lf 3424599) (lf 129755526299716) (lf 792713258540826760)) (node (lf 12953460881) (lf 6641602564839673528336) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 891797947497889800) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 76974940848136) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910037) (lf 819744752043212816) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558581) (lf 7822338305145354944536) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162455) (lf 107761535320076) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11208302727) (lf 141304358772929) (lf 9445624760937472376854) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 11544059948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 9371810776238875213870) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 1071947981182058534) (lf 6510338135) (lf 6510338135))) (node (node (lf 918828891648401540) (lf 3244337) (lf 107763951239216) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 1144024269602144328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 138551351017536) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733))) (node (node (lf 3556941843) (lf 3309923) (lf 129756331606096) (lf 3556941843)) (node (lf 29140480991253) (lf 6715425569931664982032) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 698136016963354636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 7305658325498614562824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101165338640532) (lf 734173610880778264) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526453) (lf 9371729702649489375262) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653250196) (lf 936833944576983060) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001717) (lf 8781713105571002810380) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1597573) (lf 1007723) (lf 8781587005880947834894) (lf 1597573)) (node (lf 532511) (lf 1008895936929988632) (lf 532511) (lf 532511)) (node (lf 1564827) (lf 7895990184446622285868) (lf 1564827) (lf 1564827)) (node (lf 1108007568553951382) (lf 1130512368188047382) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 13490004103) (lf 3293449) (lf 8707691955289546227748) (lf 13490004103)) (node (lf 15637815461) (lf 1008905283517022260) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620231119024) (lf 9371810779537410097204) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8657838161) (lf 1130533260654116912) (lf 8657838161) (lf 8657838161))) (node (node (lf 1187857) (lf 3522875) (lf 107764488110136) (lf 1187857)) (node (lf 131403519221903) (lf 1144031961552699459) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044945627757707400) (lf 9372081013107238862932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 6912794663) (lf 16375832692) (lf 6912794663) (lf 6912794663))) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 9371846788543219826704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448785) (lf 1044920335097200652) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 135249057988616) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483134469) (lf 9445872513900345000124) (lf 108861583835156) (lf 2483134469)) (node (lf 303139) (lf 864777994370547742) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 3359007) (lf 9003074047650059616292) (lf 11476770955)) (node (lf 11745468587) (lf 1144014371850010678) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 9298023804341949300790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 891820488761327684) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398537) (lf 3457357) (lf 9076870042139403075640) (lf 44533509398537)) (node (lf 1369121227842879504) (lf 7379382255796850196496) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535388872717) (lf 1130481580922486792) (lf 44535388872717) (lf 44535388872717)) (node (lf 197919140266056) (lf 1130534364192292972) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 118207768879239) (lf 3277185) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 7822194189957278826520) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167571) (lf 1130494775464869902) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 7231871351402665394188) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1105927) (lf 9408965512754617893054) (lf 8560027923010472411158) (lf 1105927)) (node (lf 12148056197) (lf 1144003926154002462) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 792724804284579878) (lf 761941) (lf 761941))) (node (node (lf 95117487743115) (lf 3375405) (lf 129753513033766) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 1135014321366990912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023060679) (lf 7822338327135587500096) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 1153059506470518852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248256136) (lf 3391835) (lf 140750642741316) (lf 936845489248256136)) (node (lf 3691405331) (lf 7822194185559232315408) (lf 3691405331) (lf 3691405331)) (node (lf 114912724033677) (lf 10402988040) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 78074452492296) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3825410071) (lf 918813493921603600) (lf 3825410071) (lf 3825410071)) (node (lf 1405154423445291032) (lf 9298113859841822457880) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 102762974726246480931749908) (lf 1071941932995690510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783987) (lf 9445624755439914237964) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355835527) (lf 17248821441) (lf 134150485868566) (lf 13355835527)) (node (lf 15503646887) (lf 878307492130979886) (lf 15503646887) (lf 15503646887)) (node (lf 9371810785588483047582) (lf 7896161322331974303790) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778327) (lf 1107976778201088038) (lf 778327) (lf 778327))) (node (node (lf 25840603750411) (lf 3424565) (lf 8781541988576371720240) (lf 25840603750411)) (node (lf 26941189349415) (lf 13691543628) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 13959913552) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 3228009) (lf 140751448047696) (lf 46732801155093)) (node (lf 64325255864357) (lf 7822230214356251344912) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747527) (lf 698140415009931276) (lf 7449747527) (lf 7449747527)) (node (lf 1067481769849749676) (lf 7674638242969750470664) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269907) (lf 878296495538143256) (lf 1269907) (lf 1269907)) (node (lf 1515701) (lf 7822284265248361283614) (lf 1515701) (lf 1515701)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249001657) (lf 81373390077966) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1597575) (lf 2056427) (lf 140747018862606) (lf 1597575)) (node (lf 6509813785) (lf 1134990677303123992) (lf 6509813785) (lf 6509813785)) (node (lf 2056371) (lf 7527082324569524437036) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 1044920335768289302) (lf 761931) (lf 761931))) (node (node (lf 10268778629) (lf 3195149) (lf 9445615761434799013924) (lf 10268778629)) (node (lf 12416589961) (lf 13087703092) (lf 12416589961) (lf 12416589961)) (node (lf 581699) (lf 9371864822732938641460) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 882806692436803640) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1140973577) (lf 3522881) (lf 8781541992974418231352) (lf 1140973577)) (node (lf 8781505959783715651750) (lf 1144037461594194016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 630859) (lf 9372081014206750490710) (lf 630859) (lf 630859)) (node (lf 15638257831) (lf 17181139072) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772796967) (lf 116557896908816) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535388905489) (lf 1071941932861472780) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 9445831918823750402056) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630814725) (lf 70927023792239) (lf 9445669795834234535956) (lf 4630814725)) (node (lf 1351843) (lf 918821190502998046) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 9371846803936382615596) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 16845668388) (lf 2056403) (lf 2056403))) (node (node (lf 13624500363) (lf 3178789) (lf 9445525690541763067942) (lf 13624500363)) (node (lf 15772016811) (lf 918839888039215168) (lf 15772016811) (lf 15772016811)) (node (lf 125908377215173) (lf 9371846809433940754486) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 3457359) (lf 9002902928456405270596) (lf 114908697059469)) (node (lf 106114751783085) (lf 6420178585559972954128) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344237589254090412032012) (lf 738675560167014408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241481) (lf 1099009161364930670) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985488007) (lf 734173610343907344) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 98966247473176) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 882790748645785614) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 96766418878476) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4764803079) (lf 70927023611969) (lf 9445480645749396258838) (lf 4764803079)) (node (lf 125906229502117) (lf 878297596391964716) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787525) (lf 3359023) (lf 140748629475366) (lf 112709673787525)) (node (lf 130304007577765) (lf 918844286085726280) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035937878814244998) (lf 7896161332227578953792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 16845946950) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3539291) (lf 129755660517446) (lf 12013707411)) (node (lf 16308936883) (lf 6641611572038928285712) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 1130531058946473992) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 81372987424776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 31337759285257) (lf 963877532305375248) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 138548666662936) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007206597) (lf 1130538755930636302) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783959) (lf 9445669791436188024844) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7305658333200028598407) (lf 3195139) (lf 9445795897723312766998) (lf 7305658333200028598407)) (node (lf 11879637157) (lf 918841538044854318) (lf 11879637157) (lf 11879637157)) (node (lf 70922862534705) (lf 9371909855430677545006) (lf 70922862534705) (lf 70922862534705)) (node (lf 778271) (lf 1130504673351368752) (lf 778271) (lf 778271))) (node (node (lf 96216999387275) (lf 3408183) (lf 8781587024572645507120) (lf 96216999387275)) (node (lf 61026184060967) (lf 1144026466477916236) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1062963871671484496) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283283) (lf 3195245) (lf 130857453863016) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 7527091316375616405520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698319) (lf 1130494775330652172) (lf 7449698319) (lf 7449698319)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 810731500307120152) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 9371810767442782191646) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672278) (lf 1098963531162615828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443580601) (lf 8781388847497343172622) (lf 16443580601) (lf 16443580601)))))) (node (node (node (node (node (lf 155655) (lf 135256306679992) (lf 101164599672846) (lf 155655)) (node (lf 855771350710796430) (lf 878307490654584856) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 123155906297886) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9445480653445977653284) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 11677491246) (lf 11879637129) (lf 11879637129)) (node (lf 141300197728441) (lf 7084369478396991160372) (lf 141300197728441) (lf 141300197728441)) (node (lf 17114587351) (lf 936845489918836784) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938911367) (lf 3211577) (lf 134152230699056) (lf 96217938911367)) (node (lf 91276186993368266130636814) (lf 14228676692) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 139651667968076) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 1107999867945271376) (lf 7986815079) (lf 7986815079))) (node (node (lf 954846693886673028) (lf 3195253) (lf 135255768875116) (lf 954846693886673028)) (node (lf 134702591025317) (lf 8265006115321614434320) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920481182422974478) (lf 882790748511567884) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139654017663206) (lf 8781541966586139164680) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 1597587) (lf 114852675792889672658288700) (lf 7674638249566820237332) (lf 1597587)) (node (lf 794649) (lf 783715955963707422) (lf 794649) (lf 794649)) (node (lf 1548349) (lf 7379517379178834346028) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770111562) (lf 1130538756467507222) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 13490069641) (lf 3277079) (lf 127554355527716) (lf 13490069641)) (node (lf 1044936280432230564) (lf 918834384642531382) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 140752589652176) (lf 12349300792) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1140957193) (lf 3293509) (lf 127555697705016) (lf 1140957193)) (node (lf 1450033) (lf 17046683715) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 90170356359204) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 1071984265065775208) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258023) (lf 138548129792016) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085524113) (lf 1130538755796418572) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 81373255860236) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000375941) (lf 115457101795695841518534718) (lf 140747421515796) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 963877533244899358) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980091053) (lf 116559775957036) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525))) (node (node (lf 3020038157) (lf 3326245) (lf 107763280150566) (lf 3020038157)) (node (lf 59926403964941) (lf 963877535526600768) (lf 59926403964941) (lf 59926403964941)) (node (lf 7822338331541218279556) (lf 9298122883533751631926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515))) (node (node (lf 114908697043081) (lf 3490133) (lf 8707800059272789360708) (lf 114908697043081)) (node (lf 12953460909) (lf 8264852992934283558928) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082885) (lf 1130504670667014152) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 1130538762775740532) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026202252887867526) (lf 783715955024183312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 105563317338136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 1130517865209397262) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 8781478918390379118604) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4765048839) (lf 141304359002305) (lf 101165136543766) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 918828892922937388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 7896071250339426730030) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 1044926383417786406) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046280383705464964) (lf 3522863) (lf 8707691961886615994416) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 13422362691) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1071965573368102982) (lf 7852564549) (lf 7852564549))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 9076870049835984470086) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 7822203192758487072784) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 1130537656016338952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 90169080578056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101715094446217) (lf 1134996725959720976) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 94568603549726) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364884) (lf 792718756500865044) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 135249326424076) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1138821) (lf 1024123) (lf 9445615749340171108366) (lf 1138821)) (node (lf 8191210140077751713934) (lf 954846689523949592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 7084333445201925619756) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 882790749182656534) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9731907719) (lf 3211529) (lf 7231952429390097743908) (lf 9731907719)) (node (lf 15637733513) (lf 819754099167117364) (lf 15637733513) (lf 15637733513)) (node (lf 9445602264933595545776) (lf 7822284277342989189172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8657838175) (lf 1044931880975925296) (lf 8657838175) (lf 8657838175))) (node (node (lf 783713206245908618) (lf 3391803) (lf 9445795912016963928112) (lf 783713206245908618)) (node (lf 91277957943850287122137102) (lf 14362001475) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 123159530176596) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927719) (lf 16846258284) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087250813060) (lf 3277175) (lf 140753863966836) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 7527172381168909221904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 936833944040112140) (lf 1712209) (lf 1712209)) (node (lf 139654017630382) (lf 129751499767816) (lf 139654017630382) (lf 139654017630382)))) (node (node (node (lf 1409359877) (lf 139104664527069) (lf 8707691946493453205524) (lf 1409359877)) (node (lf 4362280977) (lf 819744752982736926) (lf 4362280977) (lf 4362280977)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 1130500274499485732) (lf 2056413) (lf 2056413))) (node (node (lf 1006739467) (lf 3473693) (lf 135250937036836) (lf 1006739467)) (node (lf 1044936280432214152) (lf 12215148598) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734143692805) (lf 7822284278442500816950) (lf 46734143692805) (lf 46734143692805)) (node (lf 942183) (lf 1130537659237564472) (lf 942183) (lf 942183))) (node (node (lf 44533509398541) (lf 3375433) (lf 140749837434936) (lf 44533509398541)) (node (lf 35737416605713) (lf 6346364587667236257808) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 130852286586990) (lf 42336231399437) (lf 42336231399437)) (node (lf 197919140266084) (lf 1108013062084804712) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 8264852997332330070040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329702032) (lf 738675560569667598) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724936101522781798452) (lf 90169349013516) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 13221666949) (lf 9445881521099734106302) (lf 7231862349700968775702) (lf 13221666949)) (node (lf 12148121765) (lf 10603749406) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 123156845821996) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 1107975678689460260) (lf 794717) (lf 794717))) (node (node (lf 5167489029) (lf 3260711) (lf 114360350015526) (lf 5167489029)) (node (lf 59926403915789) (lf 12885450816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1130537660042870852) (lf 1990851) (lf 1990851))) (node (node (lf 936828446616682632) (lf 3473751) (lf 130855037943876) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 7084324422609508073488) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871693) (lf 1130512367248523272) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 864780748316999696) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 112160387203096) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308438262509879364) (lf 1130531059349127182) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975031351) (lf 8707745985290935238668) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355786375) (lf 17249050849) (lf 114359276273686) (lf 13355786375)) (node (lf 12282355879) (lf 13087637548) (lf 12282355879) (lf 12282355879)) (node (lf 12819226783) (lf 109962840309806) (lf 12819226783) (lf 12819226783)) (node (lf 794719) (lf 1130534359494672422) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3309873) (lf 9445615768031868780592) (lf 1171471)) (node (lf 8707709974640019669132) (lf 954875276826345539) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 139650862661696) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645))) (node (node (lf 5704425491) (lf 3342691) (lf 130855843250256) (lf 5704425491)) (node (lf 64324987412501) (lf 7084360451406527102992) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436432455) (lf 698139315498287116) (lf 5436432455) (lf 5436432455)) (node (lf 139104127393965) (lf 91268592222216) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101165338640520) (lf 711652308504789016) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703129) (lf 98966650126366) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761367) (lf 10403086356) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 9003074034455920082956) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1138823) (lf 2072827) (lf 127552879132686) (lf 1138823)) (node (lf 794655) (lf 10939990040) (lf 794655) (lf 794655)) (node (lf 2056383) (lf 95669054717996) (lf 2056383) (lf 2056383)) (node (lf 1108003719927611542) (lf 936833944711200790) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 84122371432581) (lf 3326217) (lf 9076626836764408348708) (lf 84122371432581)) (node (lf 12416491657) (lf 12080021539) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620096901296) (lf 7527172400960118521908) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12987084341976450695248) (lf 1071953478740197424) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9346855575561) (lf 3350935) (lf 8707746009480191049784) (lf 9346855575561)) (node (lf 131403384971407) (lf 15033720928) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747592) (lf 123159664394326) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040927463) (lf 16846323828) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 7822338300747308433424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 1130531059214909452) (lf 6510223433) (lf 6510223433)) (node (lf 7986896947) (lf 140746616209416) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 4630618117) (lf 9445872513899808129212) (lf 8781541973183208931348) (lf 4630618117)) (node (lf 319523) (lf 878307491057238046) (lf 319523) (lf 319523)) (node (lf 499757) (lf 7822320301741961707564) (lf 499757) (lf 499757)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415))) (node (node (lf 13624254603) (lf 3490079) (lf 7674638259462424887334) (lf 13624254603)) (node (lf 11611234443) (lf 1144014369366499382) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 9371810780636921724982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1130512371275055172) (lf 1892581) (lf 1892581))) (node (node (lf 5436219409) (lf 3490125) (lf 9445804923614265196600) (lf 5436219409)) (node (lf 1369129474381430800) (lf 7822104113566684741648) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 59928820162573) (lf 698139315229851656) (lf 59928820162573) (lf 59928820162573)) (node (lf 197919140249672) (lf 1099008061853302892) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 118209782161559) (lf 734170311808974864) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 94568200896536) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933395) (lf 792718756098211854) (lf 5704933395) (lf 5704933395)) (node (lf 16443662517) (lf 91268860657676) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1006706695) (lf 2105473) (lf 9076536757075279380502) (lf 1006706695)) (node (lf 15369412773) (lf 1144001175226966046) (lf 15369412773) (lf 15369412773)) (node (lf 4228309023) (lf 98967723868206) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 882796796832153638) (lf 8389369933) (lf 8389369933))) (node (node (lf 112709673787531) (lf 3391789) (lf 130853024677926) (lf 112709673787531)) (node (lf 130304007577771) (lf 1144019869408149568) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 7896125303430559924288) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 936857584546742342) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248239752) (lf 3440987) (lf 9445831951809099235396) (lf 936845489248239752)) (node (lf 7717969971) (lf 94567664025616) (lf 7717969971) (lf 7717969971)) (node (lf 130306960662733) (lf 9127813128) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478765) (lf 8707502788712033533960) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 31337759301641) (lf 918841536031588368) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405158271937331224) (lf 117657945423896) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 134704470319301) (lf 1130534357884059662) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 114358605185036) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208417415) (lf 1157564759124213952) (lf 135249997512726) (lf 11208417415)) (node (lf 15503515783) (lf 900815593925050414) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 1130538757541249062) (lf 8523604055) (lf 8523604055))) (node (node (lf 3154370575) (lf 3506485) (lf 9445624775231123537968) (lf 3154370575)) (node (lf 61026184060971) (lf 13690830915) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 138551887888456) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 16846028880) (lf 15906676933) (lf 15906676933))) (node (node (lf 5704687637) (lf 3260777) (lf 9445795929609149972560) (lf 5704687637)) (node (lf 64325255864341) (lf 98965710602256) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436399631) (lf 738675560435449868) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930401964) (lf 96766150443016) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1269899) (lf 783715955561054232) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 7896071241543333707806) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 1062934734143586324) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577798329) (lf 82472901722126) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1204363) (lf 2072701) (lf 8781695092272004923406) (lf 1204363)) (node (lf 4362330129) (lf 1144003925751349272) (lf 4362330129) (lf 4362330129)) (node (lf 1400987) (lf 7822230229749414133804) (lf 1400987) (lf 1400987)) (node (lf 1007709) (lf 1130531059885998102) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370117) (lf 3244301) (lf 108862657576996) (lf 110511187370117)) (node (lf 15637881009) (lf 1135006070465912884) (lf 15637881009) (lf 15637881009)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 1130511270958104632) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26939175854089) (lf 3547567) (lf 114361557975096) (lf 26939175854089)) (node (lf 8781442908838841073806) (lf 16912769148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 876619) (lf 138553498501216) (lf 876619) (lf 876619)) (node (lf 16577847527) (lf 17180917883) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 9298113855443775946768) (lf 31339772796951) (lf 31339772796951)) (node (lf 53331750363153) (lf 1130534357749841932) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 78074720927756) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9463472261) (lf 115457138711704186634747998) (lf 127553281785876) (lf 9463472261)) (node (lf 1368227) (lf 918841536971112478) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 7231952430489609371686) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 918839882200670272) (lf 15771984011) (lf 15771984011)) (node (lf 117111478853765) (lf 112162400469046) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 3539279) (lf 9076689904751377694788) (lf 97316511015049)) (node (lf 97318524526737) (lf 7084261372214724771856) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827885064449117683724) (lf 1130493675550572552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908965) (lf 1130537662861443182) (lf 1908965) (lf 1908965))) (node (node (lf 118208171532423) (lf 878288798419763216) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 100065759117336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1130511268139532302) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 8707655913298387664908) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543626759) (lf 70926889394241) (lf 7674638250666331865110) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 100067235512366) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 936839992360697894) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552868493) (lf 3408175) (lf 9445795906519405789222) (lf 112711552868493)) (node (lf 130304812916909) (lf 918844288233209928) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 116561118134336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 1044943975603830854) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161191059) (lf 3318163) (lf 130855172161606) (lf 14161191059)) (node (lf 12282388627) (lf 6715398548333900709904) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1062934733338279944) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590572) (lf 6124994647185017716744) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3825410057) (lf 1008895936393117712) (lf 3825410057) (lf 3825410057)) (node (lf 12416639157) (lf 139648178307096) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 1153059502846640142) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 127552744914956) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7305658340891777351716) (lf 1122313)) (node (lf 12416508069) (lf 1008901984982138926) (lf 12416508069) (lf 12416508069)) (node (lf 8657575993) (lf 123156980039726) (lf 8657575993) (lf 8657575993)) (node (lf 8523603999) (lf 882802294390292528) (lf 8523603999) (lf 8523603999))) (node (node (lf 87420906365063) (lf 3424567) (lf 9076734929752535203888) (lf 87420906365063)) (node (lf 61026184060943) (lf 963886874261880899) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 117661435084876) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1130533262801600592) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3244397) (lf 135255500439656) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 7822239221555506102288) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449862215) (lf 792718755963994124) (lf 7449862215) (lf 7449862215)) (node (lf 8523735147) (lf 8707691939896383438856) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080563215) (lf 819744752580083736) (lf 2080563215) (lf 2080563215)) (node (lf 1515673) (lf 109961766567966) (lf 1515673) (lf 1515673)) (node (lf 12618104419007622332438) (lf 1107970730417373204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248886969) (lf 7674593210272011567118) (lf 17248886969) (lf 17248886969)))))))
set_option maxRecDepth 524288 in
private def p37233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b64399531ba4f225c230cc2fd04d5185e30b86330c31485e03d9216a63316e430a51af8f321bec36a41a3894646ba001c0590346000c043530387524c0a4bdc91712f61cba98bc7110bee134a98ad2f300ba4c4e4bc9311810e4c3e4af8894878f1c9403784de878b0f1420883c6a61b00fc09c92d4a4cf08d49335303846e4c0a985c237074609b49488734914b08dc17d826b01f223344c688a4a613004400681c2a60f00340e25305846e09ac94e8086a6071c2c031826c89b3129426c4159846e05640e883a104da068c46788a79306229a1ccc07509b90e561cc840907294c0632e92ff8d021a7a97ec1b10d12185297dc15b03091dee32e869e8eef1dec35c8776a5f30b4c97bc9a111b3261446c52f58b2a2f3a979c7090e654bc63f685e6a5df0acc18652ed8dfe097a975c5d90c894ba605980e2841b10342038685041909ee235846f04f54b9e23483bea5cb1b4401452e382b60712970c819022146b6186881123594b7e48b897a849708d401a82cf04954b760ad818aa5b7119495f52d98166043296bc0b302114b5605980e6a38f07cc8e38644a5a708fc968c72704f54b3e43a86a4a59b088c1098bb08a8b118c2a252cb821a0adc05982eea5930fec24a52bf84564afa963c40b08261a9e1a384928d4b1a9c31486a4a58b26cc48ac405123e2452961c3af258326b447fc99311fd4afe1118213175d4af61fd848ca5771a1434f52b98166039295bc1f701c9261e4cb8986a56b02cc08552b390921e1a958c241056e00a2957c3a304d94ab6231848ca557006c36a52a9893a019c269498993062622953c35908494a96206841f05cd4a8e0278186a54308fc39186d4a53f09b494ec78d11194a6e14b82e6a533021445fc8bf252f265c447529592ea23b64c688eca5271cc413592918f1a25c2474c99511d14a3e00c801f02154a3627b84eb1a9d4a2e15a831aa513173c943c99f128b264c4a252859806084c5ce5283971208545a452818f46109293fc6d510361e7c3224fbba4e23eec59c527d974a084c603527b889e120a259c49b096549e64ca892aa4ef18c43218564a4eb00140695273846a092a938c22904462f1a7ddc225171104ce093813302623eea810c1d903a6077c810526f86361e2a412c80f104949b6138878aa4d3206c934526b89361b7427884b2a4d31e6c322526786e61b7c01c824ca4cb0f54931c8c9132a24123e2c7c5106949860ad818681db1a2c239885281d303a400780eca36311ac8d8525f8cc612e42b2525d88ce20643ea886b10a1496e21c875d1051082e0f9820aa4af1a0c92b4545856a0cf4190453f8a7e18742a252598c921a5a92bc81910da49562338852906f339c690885b1a3d125e3338836831f205c41a88370f321bd436a4189831200440c74495892e101c24a487f809e131a43ec00b10fe21f2929c74d0a51138603c84e0a4a320643ea88510c661e92927c9a712c1493619e91da89c31294307872509c1492e37884c48bbb1b7c12545d78bae177432252498e0a1cd2923c7c3100d491625285010e36137a921c359078149069128906a47f26544b8523d85860d3a91dc15b038d215640c88549213260c4845239894608f40288028a46f16e4322523589fa231a919c6f70aba1332918c5530b5548be9148732a45b0ad4173522b9bae37543225229a44a25ca913c6ff00a21322493c95f124d48964cb88bea4471404463c71b243d220e44188c6817f07dc05f5221894a136a90fc4a509b94876394831ca42f129490b51aba3de36da49ed1ab1279486e3a38786a433206413d87230e4e215290bc72909b9485611f827aa427056c0e152118b421a7a907c17b030200a2906c6630bc9482e3929209894a1382903c3f9087e0d1c2465205894a1ca42705203847e1ca413d4ce990d221ac4318ce8924b249444fc98d113d25fe2208492927326a449c48f9931a25fa445c88b11f1480640b8836a3ff265c4914009801200043718761096625fc4c68924929326a44a451fd9156258a443c8871279235e4ce88d692a3259c4a84885910a25328fdc341091d47e6493895f118947de0d881eea3eb0fec3a08808909f206442751f38e6647c6491899712e547be0f981f7021547b68f091eb8e8e1dca8f4c34123b1479e47a8993133d479615a831ca3c71b0c3648786a3c31adc35c8786a3bf22244d151dd934e26628edc43f091947661fc848ca3af0fbc8cb51d58482090c21251d3856a0bb2490c8c9132a24828e8c5250c89473e205831ca39b205c223876f107146d640791b4a37311348dc48ab933a22aa8e5c91b09054726127844305cd471e0b1820a91e7267447951c5894e12a432251c38b6a174a8e0c5b50bf946fe252872100f213728dec2b50886109248dc99b123546ee1868403075d46e61a983aea36f0f9c0f751b58cb6209a8d9c18303e146c60f981af041546be37d84ca8f1f22f43c6c995119104463c686c10f1d043e0878017022125a64d98483123b222c48e48e79116239a43dc87b12d21ad28d6d1a7108946ae4c289aea3530c348d3c9af11c7261447148dd935223728d2c15b0051468e0f9820ca34316e42f3499b933a266a8cfc069021522d64d488b4a33b26c445bc967116d269e4d489a6a33710241e0519987da465e21e848ca32b110c1744889911222c28c9c0a903e1) (ReplayFast.packedGroup 6 0x1cde3c68736a16715e4904872121654fae1cd81c6a7d31b6c3995377806e4dda9f3c57721494f9637384b4a7c71b744ce53e1808a4f7e37884c8a0ff15dc83f53dd88ca081a9edcff927a24f569ea90a4a0af198c82ac5e50c761592827c6350d3d41362bb9050a0974154826904f20ae412c36e8061132d4f6626484c70df6179a39bc9710e6b1cdc3548734a7af1a1410453d58aee427a9e9c5e103454f460379220a79f01bc26f53cd8d16083a9e5c525017d4f2671b8e390c894f1e29a84b2a5274a4c85253c5a73a1b7401d897323fe12d29e1c57721214e3e030938ea77f1c2c135539d8dba1cc28cdd19b091d4dde29a926aa6eb202c3cc8808a6c71bdc264535d88d64c8634291a2a62f21d424a53158a6a00dc36e91f324d54c2e43486a49ffb15dc2ba8ffca60b18cc2f35293a13e139484d52698dba4bca5e2c6d90e5d2ebe5e28215175d496e1168bc6a4331fe424a44df8e36137a8dcd1c524d1229603088a4a35f1c2c98549b580b64c124d4c4ef262926763859292932f1c2c9ce499580b64dd24c9c23f2431263e25193be931b015c9c7498587464d724c1c05b26ed25be02d932a8d5b018c356496d894646ba4b3c0672641259624e931692bf019c9b145dd846a17724aec80f24b51f1640b87c49057203c4154249846a0922123c235048d093611a824c8963126c25844b7893612da48fc3cd2371099e11b826689a71274269426b846e09aa134c23704d121064088840908f204442348439022210a41fc811107d209e40788269053203c414484590222112058c91f016122e648f88b89167247c459491192ce244243cc96710f1251e4b38964926f259c4a3491792ce24da44bc917112d22064af8880925b257c49648a192be228249ac985126923d64c988f4921f26744874899933a2262489c9a9122523ee4d488fa92b7260c4da49599306263a45dc98d117522764cb889c8017265400546b592de1ad24abc96d0d69189e4ae862692ab255c313495392b2189a489c9530c4d24464ad8626921f255431344059226101244dc9110809226648784048163226c0584879913202c2005c87900152206440800aa7831c8426c532f80ce4cba1e3c4a5078d0e66252839884f708fc13d52ed847a4bb2125c6e50495494e2539252892f205c24b487f894621fa926c4632499495640c9254a467128c919524b8946492a0b3c1f502cd1e9640d87a485830904160484d90322132428c81910a1214e40c88528a53129c294425f847a097a263c4a3098d133625184cc8ea320743a84835902e20d2419c817106520c640b883089bf129426f436384860d8a2e1c4a90b8508260f98208841f07cc107420783e6081a41cc817107146d621d91b48993128c26444c5894613129bec72526f90b5e12082d681db2064076520380f6480a913c4a3244d473633391cca77f155426453bd8832104c1e053bb8b7218429dcc1a700514ede07d8028a76b1e643f542f18dba09b63858237273609b2175c2eb08160bc29d9c4ff243d4ec636e93af8e161cc29d6c06f24114eae392921e89b712942f784daa75301bc9d3c721243d4e96383939b260548fe3a3877091931c24464923f25e54d1e37b9346916322c4202896712254e8e391878691a7245c469492b8c561842464c237093a2324495826d09a60e6c2f781c6a52708dc17e9292a74311dc1ec539f8e3e1d1c36a539da55e4e6e9488732a733258c4a1c99d128549a6934864502c6170a9cbc07b24094bae0af86448bbf177c9755395846e0c1413544b5893612d29c9c23704d94d4611b870b26a10b5e3a582d6a723045c04252d180ee08fc1de92d08c3308dc30c494d8c4e25344c98956a71f1c2c995538d80ea48229c5c6dd0e0a1cc29c4c6db25e54ace3a392b2a70f1d2432252df912e4b7c3985385a5be225a9c1d29d010118163058604912b225419a895f11dd4e0646986b5122e25ba9bfc71b09c6487a9bec4a500f2183c26f415980c605629bdc6630bcd4de638d84dd894a01bc26e535d80b61c4c9ae537783ba0ddc9ba497d932e25f29bac3a324ca4aba451c99511454dce16686e30a724d3a9b8c8e906694dbe08982f306694db600f8112a6ab08dc9aa5333919226544829332921b26a44868404a6d71cfc36a532b846e4caa9b4c13101114d9e376808aa6cb1b243c5536387424cba9b0c04101554d7e252871b0a0a13729aed2af0f264cee3e9933b11a517b63f283c48bd317a431585eca6b71f9430b44cb8946132a9acc6b90f154d5e31d86350c214d56135833711d323a4464535388160c6a356c6ad0d524d461d0826ca68f128c0259346a55f08dc957534f8e8a1d829a6c6c50d8e00a29a5c2f302194c8624e83a9262e4cbc990892ca6931294376804b09fa4d1e2af84c88c0b181432242d786260b5c05c82c0a68b077c0445343836e07ba9a0c747267f1e1c99ec7d50da94cee48b899092d7265c4b586b4931726544c55339846e016c957c713255d022e3a3877481130224000808aa66f126c01984b4a66b1d1c3c5523b83c648ea999c47b07ad4a5e15e842492474a5c4915331846e1c4c1d4826ca65f08dc38a826ca65b11f419b529f846e075c1d0929f01114cae17d826aa6530bcc0895327808e4982992c47326471a2c105497b92f6234a990c95f11a14c7e31a8562a63b)) (q (ReplayFast.packedGroup 6 0x209a0b3c5bd02cd53f6080831aa9bf19f4a6f54fb88ce1a0c24887f110a153e604981eea9ef119c435843f29eb0ff424854f3849e0e42a59c43f067a52caa78c5b90c2553be10b8cf4a9db1984a4a54eba09e15a2a41c6bb290553a61fe8494a9cf21d4a72c5ab0d49538e4d189470d2d538606f82eca9bf03dc10054dd88ce21ac249521380f2484a83fc71f20fd536e23083e50919536634291b0a58b20443e783532589535e23083e5092152d622094b4a94311bca5054d58e4a13622fac0f70cfa20443c08589127624fc443890f117226bc10085f5108d534e49e8582a9a319ec28e94cca99f1e0442254c1a982160a8f3d1e706f95336422893d0b11532e20c82e8a99316e42f154c788260ba2a62c0c103f5530e25581690bc9530649e8846a97f1ef441a54bd935616cc48754bb922226c2a5cc4ad22a514fe068853ea96f1eec41a52c5a58a211aa5ac3452967118c24954b188c60c82a57c67b09a21f3c2da85f8a95b1f3c42154ab90ea527aa54c65d293e18cc2f154a786a62432a4ac6810d4114fe25694a5292a14faa52c4310ca20344a51c17703f552860819320a93f1974350549d87f2526e1a68494a9330d3443a92c8a92f040c19048e791ce24faa4ac935115d524e4a889b0a9231c9426e4917922e268aa47d01703fe41c2a46c9a1126a1502a45c2e729130ae43b854878bce178ca42c04f26c5520e3648770a32f11841ed9196a9031f241e1547f81a22f9a82cc26f06353db603c92209ec711841f184909ebf41647b1806700ca3d7a7b1d0591eda018c7b1505980b2016c02e9058a79f1baca0552e383c24b8a282c505279d4906a0f8375248151f602b811f010151ee0ee9409117e02228d2c62b0bb646e243cc13101091a4603891a48a431c541354479a81604a494c440582ba0d8a119c073276d02c629080b110f224fc31384050b121a4423c8232a6db01c49b681c8a8f300c4094929928a151de344820aa8eb049c044547386a6115444dc30d11c6226aa38c085261e25e4979546f8d062142a36c075274d4f962e693e4a8d700cc4d45469910e254a932c95f07424992a33c5ef09b151960cd887c86071b7c018870b00ae223c44692250f1a1774126898d277e4e4c1a9843106020c0c9b2c90d11aa0b4a361c6c326c9518e1b98246a8771bfca1d54618dd20de404088bf0499517e34491a28f3b1e741b1545d808e0632a2dc59317b151664a585f8a8af012c2635455810a4c3c4bc939ca8a705342d754518dbe502aa27c6ff00a21332a26c0b724a5512e9f68088a89302149f6d30f27d9511e38484ef0062511636f9438a8871d3c16054418066021aa1fc15f0b8548be36f8705245e502aa1ed2df272300b402b9390a87701442655439a5be0212a1bc305277d50d627d898ea8671b74a1754318de2141c4c753d3809e4f4a4c7c04b131d50be25a84b30ca216d4a16c541285724d44a9542985920cd230cc70f0c3148d603d9234a84f1c3c4b7541f86ea507aa12c079118d508e29594218dd612caa08c71b28215056387802d022e5052a0fc6e904994f1e37593c6a83b148c3a8541b86b20f0a920d24107a950663fe85e8a82f1c3c02d8121282b0c14a09c085253a09aaa08c5010731503e27e84c8a81b13ac39851f3a3e612caa05c035059249caa04c03b06e60932a03c06307424e4aa02c5d312ab25144aa540388fa0f4a9fcc03d09ce4fe41265295866a4a5439a54018c5218529ffc6b7243d4ff60d58166a7f711ec9aa53f9a44a25cc97953f78c661a7a9fac37324ce49041ec535580c20bec3859354a3bb47744224b91a45e17725a0cb91166a065c5a053eb88260bb29f3d2c510814f6e36f922ea787499c9afd22512e61cba986c06f26bd0bc61d082f091fb00f436f873112e647fc91284b324e614ac161930c8adb23f41d745678ace18b42b6534b8f1a4d2c997801f27d54d2e38a80670f1a4d2c13553b786321c8c90a53a582b64edc971535192e647fc2ca926aa1671ecc36a405f80be3fe2848c3e309194226230848ea10b236444d5051921e258a825c2bd0da940960b3802880bf4f9c02f4fad8bc2133219bc6c10ee1017e9ed90852166422482590a500be0a2c092806d09c6424439a847b12e625d44bb91ff11da24249bb83371f5a0bcc17f803f21461c8c90a80a907360f5c1e981d503b60d9482892fb204948163a780b50581412e852805f00da412a859d09f0a0a429a844c05f00da0a1c9029088a1431c5c99a49258dc602bc01b82cd01a6249425950978bc6062a847c53324d5421684f84ff213541fe8f187ea87670ecc0e3504d80c64d42825c57924121c8485549978e42482202fd3db0e824f6c852805f132d3fee32e85e480bf017c9ed90a509c63fec7fc907f0e6e15dc8444ffb812a138c7fc908521161cde39b938e80bf4f6c852805f132f3fec2bb90a11ff60254859405f9ff2265c9ed90a500be41fc04a908480bf413402f829d211e1b7404a84e3274a425c2bb920b2121017e02f84e32095413614e84e309fe4f0c02f904b8e6e4d424cbcff927b642944cb904d053a025427184ff2416412a9f9c47327ab1a2c8d14997a7aa0a749ed809509c613fc84990a5132e42ca9f8c65f0ac5265e4cb90858af248243909084932f018484d86dd132e138485753ef8e8e25b29f6c9790e69) (q (ReplayFast.packedGroup 6 0x7d40fb81f32b66573c77e8f331c860bf417f80351cd6374411f810900520454adc4efdab6607dc0f9811303ea07dcae6823f0052128c77e55cfab6607dc0f98d9d05fe044c6b655b1ab9e56c46cc55bb94ba24b4206841f05da190c0fa84150c6207dc2b584a3005208fc18e8e932b9a56ccae795bb1b31573e16482cd1c855736ae682ff05f639b2ae6c6430c7218c431f8db32b7b0bf49154e9383ee07cc0894a5d925a103420f82ed0c8607d420a863103ee07cc7498d7f1d2e38b4ade82cf0ad6128c014823f063a3954ad98305022636da496c40d083e0bb432181f50c6207dc0f9892d1d2635fc5348e2d059e56f42b584a3005208fc3638a231caa29741258e83117a1c54033878d04d60bcc08980f71b6d56f671682cf03ea07dcae085370a723a1c73f84a3005208fc35f84c90a12141c1544a699afe3a4c206841f05da190c0fa863103ee08f491c80290ad639fc25285390dc600dc7418a69018e275cae68adf0966029c4948d43112e56f2ae6c4e709d23a3c14d8d42ab97395c17d8dbcab7735ec6b68d7705f60b2cad9492d925a103420f82ed2b76190c0fa863103ee571416582cd1aee08f491c80290ad6572cadf8af8ab970b342528d8b03ee07d41658d772472361c6bd95cb00ce1c546968d31006613a4a0955cb8d961b14ae4c41f082a49baa09c1f703e6044c8f782f3022a504aae3d29d01095716206841f05da07d40fb8a6d2b8729bc01455c183ea07dc5338a69005156feadf85370a66361aadfcd8f0a723ae2512d1ef03ea07dc0f989f5ab7e00a451280a3042227d2adfc1f31446028c10889f29dfb07cc5348a2501ee36f429c8d6c9a5b05048f7492d83ea07dc6cc892d005208f472182c91a5937de3fc88509a5b103420f82ed14d9297690f84ff09fa0aa2496c40d083e0bb4add8e6b1b321df40fb81f3094612947628ee3006e1c54033892d1c860b24375927314ba22f2496ce6b094a3b8c033871509463b1401b86bd03ee07cc12f892d1e460a6c6af812909d202144468a5d8f1a4cac13593291ba124b673584a51dc6019c38a84a31d8a00dc696841f082a139c36e8df71dfa249c49684b509664ddc26986510a5e16d433a890f1276162407782fb0636034452e4efd80ce1c540fb81f311a225e49c7826b281a37441798efd1e6f05040844df789463b142528ee309ce1cb47358067006e357c1568129070a0e1c0428df71e6e223c8ff93e4ab77190c0fa863103ee08fc01484a3094a15acadd8d991d8a3b8c01b95bf1c860a041418d5f1e4604a427a805d0e125152adfc4a31d8a00dc1648a69019256e6adf8f2309463b143758037094a3b8c1478d5f09d256e2adfc9c5094a3b8c2518ec509ce177453288c5014e4c3c6af95bd80ba0212addd5b5059629baadcc05d08f156de9af85dcab6b129425195b5059a29baadac1f51b0e362c6bb86e304fe0a041418d831a62365401984f500ba1c24398897312f247fc98784b5010e17140e581dd030e35baad9c1f503ee297452c8028ab630b2c6bb55af822a47ba3e2c665088a1f12ad6c4a9094a184aad5c6f70dea178aad4c81d0e9a1912ad3c1bb037e00a2ad2c6711022193c48755a3871a55f2ad0c2bb0641567e3259532ab1f0acc079958e838311ac34481c104155676336867119c9566e28c85110e364822accc46b035e081aacbc68903620822acac5852b27221c4a755918d1206c4105558f8656563622e87812359562e23581bd040d562631d86350c29561e1159585842e2cfaac1c5af0acd4a1e32987ab10564a1c8e155818e9214a2abfc34302a955ee21583292af553f6205840704e253f2abec6fd04bd547623883238fba1a1c428431f8646104c18f495d8c96538c4ae54efa9de54745ff557b85660b4aabcc8570d4955de2da8912aaeb1a0c434847110a555ce43786a4aae30d0c09e8320aaa3119c436955aaa971984aa851a98f0246a442354ef97fe552ca778875293a084c5c9556f8f560df2ab6c3fd2ad721c424851e988c647a2ab4c65f0b5553ee43684410cc253ec41a5567888221cc7b1556587fa21d4248556388824802ab0c3272a45557e43a86a0a33b19fc22f87cf233955764369556aab710f41f78490aa5754ac4cf555988be19fc42255578d061a82aaac46710ce1242aa9c463068a1232473c30d11ce1622a9fc4632a7d54f621b94a50f5622cc4d2953caaa321cc900554f82be1e7c2e1554d887a1242960d2c1108d46760cf8847233a0802aa5cbff2a9621d467a821d1795552e5ff8bcb0432526c5c9554987e21242a4dc3fb2935239645b88e486db0db40fd55478cba5252aa2c26f0639550e2058407081209bc18e88490781236e46d888903f555061a08492aa7f0d148eb553d8eba195c415553b8d0621a435055398cae2572a9bc7f50c2d53fe3d594feaa6b1bf440355338a3a1502a98c0a32a5f0fcc0f8552d90de52faa95c9450ba509e613c92e6aa5322044ab5527812e055aa92c453108542462309090aa470ff498b5521886a1eac413551f849e0d6c1c7551d842a3342a8dc4cf0c21546603c81eeaa2f169432f869eaa2b036c06a8028aa2718d42b455118dee132aa87d1cb104d09ce13983beaa1b111c437950b8cc220d2a84d2c11085541e06f8156aa0b147429d55038306179aa80c68310ca1a82a7fc43523ce) (ReplayFast.packedGroup 6 0x1bdc9b9543d8d821dd2a1cc6dd0dbe39fc0288e2ca7db1c1c39952e583ea07dc36792e4a6e7154c264534d8aca1dd279bc1f503ee4d326fbc7d51bee1e92799c5811b6d1de636087789e473a0c2ba8e869dfb1ddc3dd85e69cd722fc0404005800a3a2a6afc12f0a6a2d4a52ec1f329dd00160028f0c839f01640e78080925b103420d8c3f02ee297460e83f3071d00164968005008236440fc8dee800b00146aa4925815e046c069439789ce4bca0b5c4e30e6900160028d9081eb01740fb81f302260c646bd80098e2a504a002c009125a00ac206841f05da04a40028397124a017407a816b1b9a3a4c17983191cce1c541359413119613a49128ec10496014471f416b80ba1b64277947081eb017424e8129005602bc6af80f51d8201440278e3f1be608d412588bd118a002c987816b010103d609484e901e9357e36c84ef0e1250f2492c02b124a04a41668edf1abe223c46588eb066a0bcc735804f1bd63a4c6e0938f28fa396c0e781dd0e4648547098ec5876e3a82735c6430c6215ac7358eb49abf1b6432181f50c7218c431f81f723fe489412593c924723ad429c84f50965249616686430c6207dc0f98721243e138c27d856b1abe3b1408983191cd63b044928e569d8b0b346de8e6b8a72310a6afc12901ea3b044e1d3ed27210e5e0028129059a01fc496802b081a107c17686430c6215a41cb85372b7e3be402890a5046a514445e88c1118a23b4987833505e63a4c0a88dc500ae270ca3e43978c8618c42b48129059a01fc206841f05da0e5a492c05b0e16504a1cbc15716a5001609482cd001224b4015840d083e0bb432186310836357c12282350dca502c45e88c5261e39ac4928569000a127402e8479010213a42768eb91e0a013c1cb8ded06f23074062816b0015001632186310ad21b94a0588c5261e230444f88bd046a04a4166807f0056103420f82ed1dfa138c002808113860544a368eda938700ac5a989c30a6e56fc062804f001605ac6f64005800a015c06985371d893bf6372940b118a4c3c460889f02520b3423c9391000a034c29b95bf1b8a3b5c27e946c924b357c372940b118a4c3c004892d005607dc0f992231dfa11e49c8805d00b637044928e5a9dfb18c42068e6b10721b94a0588c5261e04a4166802b083e0bb476d805d09d2020475e8f15009e3bf46f78f1d03ba1ffc7534efd90423142735c2cd081a107c17684150ff21ff42478ea71cd63c72771cedb09da3bd2762cdc528da3b5a735c47d185d357e09482cd125a00ac206841f05da190c0fa863103ee357c71d9239009a095414c856b1cd63b1429c8e9d1cae37a40ee805b010222343c692af0fde3b42762cc1d0c6218fc6f781770bca30fa735c6310c8615ac206863f107217ac7358c1d188a30fc6fec7ab02ee37f2735c5391d3a3b346f483771841366649180849abf0a0c71d4d3783ee07cc492c319022503d629c89248013107c20a80f506420bcc496840d05da07dc0f980091abe00ac69b8d991a6201140218d872b6235dc371833524e6374691288ea9b330b3419a88eb12fa48949b9824b1b3201440228d3c9b3335240218e329a6f190c3188d9d1ac60b34022856b1d9214e404c8b528013107c20a80f5063a0c84179892d00560024ad88d370dca49cc46088ed066a107c20a95af0641002620f841501ea0c74190892d03ee07cc0048d5f822a042a004c04d03ee07d491c82f3005607cc0048d5f1b323744166833511d623bc4be930f26e602046f481cb039e07747078e9d1c870edc9844dd19b0e13a46e84d999b3202126afc2f31b3a3b2416682831e4e13d494a400983ee07d491c8d5f001202246ccc89111da0cd41668d90801307dc0fa92391b3209fc00481dd1bdd00263a28d831d3a0b3429c80089b3337e40ee827f1d55357e02e84e31ba236646af8ee69ba3138c6af8d8a9b330b3419a88eb12fa4dcc75a8d5f8e520e6269bc02b0c8618e4318863f2b6235dc72381291a6e0cd447588ef12fa4c3c9b98e33009e37844c094750102138c02e8d5e930307d40f981cb03ba073c7188e03076e070a07ac98101ea38ea6afc399279134de38187290e3a38dc71f805d0db213bca1c40f59b22103420f82ed125a260407a95b10496230447c88ed17664dcc0fb81f31a6e044c6de4d37925a013c0fb81f3022607e46d54c139d2605325f2c1f703e63cda5d9c2ff02360cd207ad5b11c8e1b946ce802b04962304462889f261e249c07a8045009e358c6fc86430c7218c431f81f703e60764a3e8a69822648aa07acd9d0056190c31881f30ad63b2429c8c1317ca12cc25b80f51ac6010404e8df914bb05cc5d940f58c8618e4318863f025213a427984f501a63b9c7808f2701ea50449154981925a01344c08d9d03f237e24c0c6310c8607dc0fa92390ad624b4206841f05da0134021802b04aa36444c081f703ea48e475e4981859a14e43719373182630744c082fd124e12cc25b81771bc634dc14184f51be524b6206841f05da07d420a81f7125a297411e8245247229a401495c51abe0b34ada8d9d1af60c7417e8a889abf129431886430ad6107c20a8d991e663b147718d5f063a39ac17e80d114f9357e386803705020a0c6af8f23025213a402e945494bb24b4206841f05da07d420a81f714ba56ecad88dd1063a08fcae14dd1ab62)))) (q (q (ReplayFast.packedGroup 6 0x15942898ec115b62b7c0618029009a37cc0b7888f010905be8ff887d02de12c2041cd951ab63be476f95d726de0174276802d0c8607d431881f72ba638fc11e92390aca144c7608c3515be00a4026825b1be6325c0b881770106248c25855d3a6de0174276802d03ee07cc2ba808508f23c9c44786a9113a24946e6941302260c64733536f80ba13b401681f503ee07cc29a8ec1247238fc1648085112223b42bb936f1b99570e0b695c31e11304e2798c12aba33af42798ef4ab871d0446355b385ce1ddaa29c085253a1862a14c04f1bd94f1e6f681dd1d494e0e72f84f31cad4cb602d93830c313cf678084f31d9134ce3d987a50fe620d2570c02d15c2397c72b8e2918274f3c8fc93c695c300b402d8085111e2234912878d0c32391c9e78ec88a7f05b47848a93083e103420a853f05ce304c6b18ae11a9a0a0c18e85811d2634ca77ec5811b65304e5498c131d16574c20f8415064207dc0fa840d0a7e0b9c11e8251050600a4ae68efc95c308f40fa81f715c13bf60a689c89b530c747494c13881a107c29f82e7152610547498283063917ae01680331b0d14fe7458d5502622a4c0028efd1aaa14fc6d4841f082a17acae183208bd72a4c7458f3d18263a4c20684150bd53cf67498e8b029a3baa6d4ce8b083e10542d195b30642574c6d48eeb96d62e24718c32916ad36a674595d3083e1054190840d0bd72dacae6828d091914fe002840d0c621ddc6d488350ffe00143188da903ee07d437687750d961b34014802b1dfa3554549858f1d161d4c20f84150c7e38c4141804d04aa0c742f58eeb2b8657346378c1718ae31c429f8c769dd7138c2808e932ba64cb444791ff1dd650a476495e11d693bae7758f3d0b023762a14d3e51bdd38c60028da903ee07d437687750d961b34014802b1dfa3554745942909c638ec0988e30a85310346d480051dfa1ddc31888351aaa21bcae1814d0b6138c62808e31265a223c912941f1d9a4f3c6d04da983ee07d400286ed0eea1b2c366802900561ddc77e8d5515263a2c20f841503e620b4a2984e30a02576474982f3063a0a0c3fe8e310216138c08a85a7265a22446d488ed2ba235da996c08500ba3b6a6d4c89111da50a49968da8a853224447694289c63360c7508e9d1c620174af1c6eb08f157660a68639000a1ddc41686310d4216b2a29c0050eee20b477e8d550c7218c4ae186a128a5570e0f994110fce53ba77ec6ed0c6218fc2a98507290a3bf426255b38b4647ba99fc78f0c3137f63ff87fd10692a4e002874715264cfc6fe55a3806200b46bb533f8dda1dcc38b840d0c721054318878710c620d43f788509bfb05b47844aeb809a568a549c16d15263c22570c4a52bbd2a4e38b80050e8e103420f82e72bb218e420a8ae12b8618fc38b81f703ea103420f82e72472001437c823d0e8e18c420d87f90bc61e9436a8787002a1fe420f886323922a4a570c717000a1d1c206841f05ce1be4aec81f703ea48e411e8631083618fc0f987f30fee1fbc2f18835267e00a454983932b661e1c0f787dd0fbe0722549c1f5031a1d045708aeb1bfa2a4a99fc717047a005499f55df84a200a2aecc1f703ea48e427193a72bab35543f3cebd09d23b6a0b6c005083e07d420681f70fce05b4aea95d924720b9cadd55d989c64e9caec95dd89ea3af2aeccd4d09ce3522aeacd55243a1f9a917d22f09ea13dc75c522f9aa213c46a4521d89ee3bd20b6c7e709c63a2c0b6921d09de36447628f11150638ec6e482c928a237445d94ec58c8618e4318863f27923b14773521d82da3a2c6988d631a7a3b1638286df26be51420b6c7e71aaa07dc0fa9239047a138c74584f509de361c75a84a5005205b4541c41f082a07dc0f98113243a0e620b6c04d1bd204a40168ec9083e10541908dbd015e015c17f8a871506095462b816d02e221f444780808fcf3a2c0fa81f71aaa576491792391b2200b409487e72baa3b14384805d010a224498788ed12f25774aef938b2bc316046de55dfa73a3b22aeec1f703e647bc08982f329de168c2d395d1866a0344ae855d58fce35549178d9103ee07d491c823d094a00a40268def2baa56baaedc113029956be788938b1d79512602b8dc89d8b04a401681f703ea48e40f98ee71d6a4e2c36e897312f247fc98784b528ea02142e281cb00b60164ad98e5b1c2637ac0e181dd1d894b7e3c6898c8fcf00146aa922f1b2251243f381f703ea48e475e86dd047a1cb476d84a50e424e9c01492b32b5e013478c8ea71bde1c1c0ee92df28e91f9e3a386f9047a18e420a8edb094a1c8436a92090f0e1f9c42854499aaa3a2c6c88129005a0174a2455bb8dee56ea917ce8b1aaa48bc6c855d99b22190c31881f703ea576491c85650e5a3bd475e85190a6a33c2aecce8b1aaa48be9178e3aa8f33ad4a238e32a45f51e4917805b00ae3c447318d371b91575e09a81291b1d511e02e9446abab25e498781d928e9574e08f81291ad957460f98c01042e340aae7c0671339571638f92b2ab8721443c355af800a1be411e8747083618fcad785150e421b5495987fb0f4956fe02792faab77154c04555b9811251d409a8d8e9e833d04391871f1ce93d067a087271cd956d602e84d2ab6707d40268186ab631d1c9504a07847a08fc15349f183e627c410a8a06ab5f128c2528514a8e3) (q (ReplayFast.packedGroup 6 0x49da0b6c0f51d1629740978415083e0c6c44a80830c8607d431881f714fa15940b68a0d005129f60fa81f7094601140144a5d882a107c18d889501ea020c7458d8b1af635b409282fb14b929de431883494bb12940fa81f7141a3cdc014921f014e271a506c6430c6201142b2809916ca16440508b62912b03d452e8895082a107c52e831b0c862834206824705ce03d40418e8b0c6229f453b856513e214d456f8adb059230d404d8d5e95bf2b7cae04a77882a107c18d8a7d025e07d40fb80451e6e00a43668a770f16573256fc2c915b715dc6d74a77938e029c53b4a7d83ea07dc27289f1008a3cdc01486cd0f16573452c82c91ff9297650680f501063a2c6c8812f147e29f452e4ac1814253ba549cb8f01a22d4252eca9314ba029c8f74a9389d63c2253ec0050e8e103420f824705ce020c0fa8631083618fc0fb86ed26ce49dc3b980450a16544401482a30f76179c1c881850146278251fc41f082a36a2506c40d083e091c17380050c8618c425186bd0d964d324fac2c91c65091e07a80831d160014321841f03ea105431881f7047a48e402185651e6e00a40b68247063622544fa93352b9927d653e853513e315dc6de48958aee35b2123c0f503ee07d491c86430c62159411e8083008600a40b68e8b1b2207dc0fa823d008600a491c824723de0a5c206841503e6123474e847b146e028c10889f0848f04bc0f9853509ca275c51f8adf014a0844506416d894a020c206841503e6362c75a8535147e07e410882151bd6283456081e7091903d604181f503ee05b476b84a501ea08f4021802881eb22546c78e8b23de371408d80f482db363c745812b02da020c0fa81f7112a48e475c81f3048d22566c780831d16107c0fa840d03ee07cc17390a5059214fe04c89f489630b9c3ba42478536029c77c816f89ce53ba0b6d1ef01eb397c6c780831d16107c0fa840d082a07dc18d8dc505f627244e3802900860b9c85282c91695020e20f841503ee07cc29f95c301ea3b5c5498f0101060c7408985811b89020e29f80f51aa2570c76b805d16a63a2caeb8d8f02da020c0fa81f7047e05bc85282c9051a3a9425882470052128c75c84e92bc5091e02e8247009e13a475c44b19d4a37b49e38e6b28c5091e164808508f2223c37592251d72518ca14416f9d1614fc0b695c30506020a07acadb16a605bc745816d0a7e570c04180050b22091c00485351b1603d449640099d6a01742ba85771d9236f43a387170f160c640048e56848f05bc56d8b530b223a2c29f95d70a5605b4ae18083000a190c20f81f5081a18e420a86310c7e07dc0f984a324720b9c9b3892d112a4f2477382c9096215e447588ef1b8248949878113048e56e418e823f005205c40278dea912b190c31c86310c7e07dc0f9805d0aea15dc723922b0592044c04282f3112924b64968d8a96a707d40fb95a3247217aa56dc16f0a563a2c0b6853f2b86020c002841f03ea10340fb8d311a9a14d46a4923905ce4d9c5a9416f800a3a2c0b6853f2b86020c32181f50c6207dc0b78adb1a7a48e42b28c3726ce08f40fa81f715f2577a56dc16f15b530de5a98d4c95b7570c6a68adb16a715d46b14adb881a107c12282e71d1600140b6853f2b86020c376874726ce1dcc93b8c97081a18c46fe82a482df14fcae18ee302dd12c60fb81f317660cd49948dc082df3a2c29f95d702da570c041816f0962362a496c5751b3912c60fa81f7096235dc91c85eb0aea367407ac57701ea35b2258c05d000a1bb420f840d048a00c41738085111e47fca108d870aea36743a38773192e35ec2bb8715282635b20b7ce8b02da14fcae18083000a190c20f840d0c6200b4258824518260b9c0b785651d6a4d9c491416f8a7e05bc74584b1081a107c12282e72bae570c61b8b532b8230d40a8804f097e30fc4968adb1bd530de251840d083e09141738e8b0a7e575c0fa81f7186e00a40ab89c0986f103420f824505ce3a2c016853f2bae570c02784bb09862d4461b815115b637ac0b98177011222fc1234adb805a07dc0f9805d0aea11e404286a9111e48941238113282605dc6f18df904de4eda258ce8b0a7e05b4ae18083000a190c20f840d0c7218c431f8adb05ce4f2401686ed0aea391c3a393670ee649dc64b84b095b705bc0168e8b0a7e575c002816d2b86020c32181f50c6207dc91c85651a660a0c72d805b010a223c446889d0f1a249430c8ada9a670174321853f0c6207dc0fa92390aca05bc0168e8b2bae05b4ae18083000a02142ba888f113a249456dc283047a07d40fb8a6926ce0944014874115bd29a6321841f0c721054318863f03ee07cc18e8a68924715d476444b180ba34ca0b7c16f111a1e344478e8b05920b0c016853f000a05b4ae180830dda12c4491857515b6391c3a393670ee649dc64b8d339c5215dc38a94131b5d325e251840d0c62106c31f8d3325412b6e2ba91ff058600b432181f50c7218c431f81f7247215949b38ec909661aa42bb922b28260a0c736492385920b0c32181f50c6207dc71b92390aca4d9c77386190506396a258ce8b0a7e05b4ae184b1010505be74582c90a7e05b4ae1808302de12c602e805b1cb60a0c71b416f9d1600b429f95d70109020e32181f50c6207dc6ca8d5b1df23b7c01695d709da127402e936f01060b2471f823d2472) (ReplayFast.packedGroup 6 0x2cb434f83f9137534f604493911a793546002807500f601e400d8f0d1caa36dc7478d7f1c123a1c385802d09ee505c9c88e97111e223498787470e4247fc3c6897926ee4c0c73f8e9b12da4fa474c4d4d8aa6489a6a4ce5f05f637126a1c2e10ab603a251bca371d5534f60e98d74946f16046dc4247848e28da699ca2914f234c62c08f00848f08541234a4b83e634c251bc1f3146e08b45254d31842608a451b4d2d845626ea64bc55b256d29260f989df0426292261fc40d0c621ddc3ba86f5106930de0fa81f70d961b340144be58e3e1e2a5d9c2f30f1a09aa5c7c02d272202bc005c00b11192e1e17d81d7074251f494e826696a7052c2d54b518096155495b4b4d83ea07dc11f807b0051228e375803d0d634a64939419b83ae022207cc05b0109002e11b88a30f1a09ac13380f90d62066c0054b4789ee1c2ca224b3b85f62d92597c0751d252b7e0068112937f48bca2a8eb8937707cc4df89ba95973a1c78086191cbd2b0632d843b10512aee74784ef1d052a0e53c8a289467280c1088a32950315e46ce4a798af229962bb8ee69453190c31c86310c7e371491585751b8127460cb8e18937f08b410a8b46937707cc53c492da8a2374419a453fa566063a0b7c2fd18bd03d617e93710c3102863909334810700140418d7f024e04646a180691b6d020e098812b024634c40348d6c800b028404180050152103420a80f5091a49c207ac0a10106001405483fb24e1028604180050152029c05081f503ee07cc07a8029137a08444db40f58106001405480a703e626ec10889be800b001404180f51d16107c206841503e605bc29f82e704a609443b3823d05020a5c79b92e50daa24b424689d0925b001404180f5112a103420f853f05ce094479b8253047a4b940b787670daa129414d8e8b125a2ba229fc16f000a020c07a88951d1607d420a81f70a7e08f437c804305020a6c12f8029094a28a48cc8a65125b04ac4964a6595760cbc5324a299e6e107c20a81f3233227464e281410b4a0c6c99a95cd1502085c51449c583e626fc10a89d08a7f020c7458a83025614fc74582c91c7514fe0fa81f703e614fc0fa81f703e6270459d89c50052084404e8b2e952700f43758ac1279d2a0e07a80831d1607cca778a8317ca35b4565812315252b2e04180f503e653bc5418be51ada001404c8f37266a487c6ce85811b152a0e002808301ea225420f841515be0c8418e8a8315952b7e002808301ea225420f84151a5a4e9c18d8acb851e24b2549c08301ea3a2c206841517ca35b454982fb1af60a2c2468eea952707d40fb81f313922cf44e38211005202745984a79ab0e2e1a496cd871b2a139c6c5416f810605bc07a80990b5512c675e8f0909ce3b6a0b7c1f503ee05bc35e86bf005105be0028083083e07d420681f7125a00a4365816f053612c20b7c1f703ea24b401486cb000a05bc3ba4a5d88fa2aea4face470b0236ba0b7c16f03ee07d44968029094a3cdc002808301ea2254745841f081a105416182e7050227d453c8eb514ba0c747648be52bc127d620f841513ea129476f841f082a0c747938be50b02373253cc4a5083e1054549831d17ca573453c84e71cb63704773938f11d22eca549cf3714bb107c20a89f59a5a0c6c99a416f83ee07d449680290d961294002808301ea225420f840d03e6361c6c5877505ce0a6c0b78d94925b001420f840d047a1b3425848958dee01142849372825f21c424940f5810603d411f8a7d025e363c00288950e8e190c3188565083e07d420681f705020b9c49680290d7a1dd2496c04103f237b2097c6430c62020c07a823f14fa1594745841f03ea103420d81f7125a04bc147828b05020b9c52e84a50052010404c80a1013a0e3c5498acb09e227d46f48b2f02e22d32565cec11c7e0b246af4a5d94ba3b0471f8edf0a6a00dc16486eb24e61394560d1f90965297632186390c6218fc52e8ac126ee4c544948709110651449e44ac19d6a38cc38493db28a1297627584f11d6924b604180f5047e29f46c381f3051e0a2c1408d951b0635dc2788ac1007a1b7427881f503ee00a42528d8b0e1250344b991ff244a12d412692670b8a0d940c68d6e912b020c07a823f14fa3a2c0fa889505160a0456f892d1aee36546ce8d871b0600f436f84f1271625cc8ff9225096a093493385c506ca35bc020818c925b3a2c04180f5047e29f444a828115be2d444968a5d144924b63218e8b010603d4318823f14fa159444a840d083e0a041738adf16a200144968aca96a308fc0fa81f7094a1ca401480a1243d2b7e6c78eb91e023be485293cf0e0a1b749af492d925a248c29a8d5f013630d427284f11dbd248e4918eb4959707d40fb80290d7a1b2c3ba4a5d859215d472349f593ea361a44ac0f5051e020a123c217159505b60ba928681eb03d451f80f523de03d47458083048e103420f82e7112a05b451280a728d9289632186390c6218fc6c582c9279105b604c8a2481eb2254206841f048e0b9c07a80831d16001420a831b14ba05b4ae690a1141a00d41648a7b28a22304462889f124e2b7c9bb95ca95bf04bc37b804514fa270405384c90a5624946e080451e6e4eca53dcdcd05f6399a506ce2905f636ba0b6ce8b14ba105420f831b112a103412382e7010605b43638a590592034471b8a7b2766))) (q (ReplayFast.packedGroup 6 0x2ecc075943925e52ece295855b0abe3a1c9358e7e96a33c3416182e50bba38b2534c1f714d115fe02e8f0d03ee04542bf802b006603942af8e7e8aff045478681f70afe039464b80e30a56157c74382c305ca39fc9358e2d125225b644185dc8aff04543848d290182012c02494391cfe38b42bf80e90586177445e88c524f2249c26984b30a3a19d42ca94328aff012c73f87091e1a156c7439351273911e603e8f0d08f204544b68e831d2e01745a8802b0afd2d4674b8c971e4515fe3848d2901823c3402580491cfe38b42ba8e870ab603a416185dd117a231493c892709a615fc2bd943292db045478686430c7218c431f811f026a25b45a8922b1e02325c00691ee96a31c247868b511abe4adc074802b009601241618e330dbe2e425a8c70900ba03040f9803327161b744b9897123fe49e425984d30a5615fc2bd92b72866003495a8d2492db3c347738ed70ab6325c5a880e90056012475a82c31c6e4e2c91485dc88f301f40fa81f308f208fc69e8bb31dce1c144b6938b0dba25cc4bc91ff261e12d404280890b8a015402c81cb1c26070c1db8ea103ba4c9c6f5496d9e1a07d40fb8eb50946012c014896d00aa51125d9c0c11e1a07dc02e8709010a223c446930f23fe489493c897909a635bc6978d7f1aee3b245d9855f0bba361e16180ea9aef19d438486dd281a35dc2594d7f9a5e19d438480c1009601247648e470dba5084a068d778a3a50ba6b7cf0d0b0215d49c594471ade012c02494789adf357c0fb8abb01ca03ac09e8d6385ca42926afc55b0abe3ae269ec23f1e1a07d40fb802b006600c45d9896d0b022aec0398029094651e417280eb0ab615d475c496d8c8618e4318863f03ee4f244b68eb4976707dc764896d1c8d2aee0fb8dbd12da36ba534c02b14d1135e09e91ee88f301f420f8415063a11e47418e970b02135c6db4a69806600c473f8e2d12db157c4b3c2e501d5135e0f98f23027a043a23cc47900b601f406084d71a5e259c006802b00920214723830314d1259e26b8d2f00b6030478681f712ce156c64b80eb027a0b946ea8e4700620c0c042496789ae3b9c03f8f0d03ee07cca238e4705ca03ac491d4ef0abe144a26bc05b1e1a07dc30c899d01ea234436e82c3261e021401580eb0ab6157c4918eb888f301f478681f71cb639b4a238e2905ca0124075855b0aea397a03ec00500fa01cc731800500fa01cc4b38f0d09ae25b455d807100aa020c3858bb3005a35fc6c58d7508f23674ae7929f0db6360c3f88da09767001402a8083010a22343c693bf1e220bf47454abb800a01540418e8f1b2a399c793802d28a5259e26b8f0d12ce25b655d8d3d12da3b7a4b3c07d1e1a1d1c002807100e6135c02a808312ce2ecc6c58e5b1c2600b4042888d0f1a4efc98182f317ca3bb25d9c083000a015426b807d00e601c4786874712ce103420a81f3176611e438f8be5256604042499282976700b4042888d0f1a49e470c8f0d0e8e259473193bf05e62f9478c49679dbe36547338e1d005a1c544b380851e5e22345d98be493870bcc13544799b2a35d46bd8da509de259a03ec4d708f201f44e18ede9aa329e46b7818e94f318e420a841b0c7e1e944168850938737047418d8b1e1a25b49c8888d0f1a4e3c72d80051abe270a4b6c4f712da3b5a4e1cd8b1b823c3453c8ed7138625b627184f51a9a3ad203ec479000a0154041807d09de358c6c8802d010a2234987927912f2372400280771e1a15dc2c0896d1abe388a19ac2c3066925b602a82611e1a1be400d801d081a18c44b28f4124d225b47888ebd1e321d1c2a98d5092db09847a08f0d1d723c04783874712da4e247824d639ac600b46c84d639b9213bc002805501060214446878d1d164e3c731496f8dba12ca03ec00500aa020c7478d951b9a00b469e8085111a1e3403e8e1d00ee399c38a896e80fb373400284d700fe06446b1807c9adf1d1c42487889ac73c342c08f271abf1c8c3a3926c9aa314fc3b8447989ae001402a80831e1a107c20a95a31576021444792251aa211e4138831a9aa33b7c7418a250bba38da23cc00500fe0aa413b808308f23544a2389f49aa34cd47864adb95b6429223cc00500fe0aa413b807701060154ad18f0d09ae2aec042888d24f2223c912801b1d1e38fc6ca8dcd1c3a4f3c23c858112ca3b043748f271e5e4fbc7954abba54a2aec69e8edf1b1613dc27a8ed71d6a56ec7624d3d89de3c2226bc00500fe01ec26b82a8971f13eca3844d7882a001403a841f00f60c6c03c805501063c3426b80a11aa22e3c74b8e7f1caa36dc7478d7f09ea50525c7cb8f1a7a37546e68db327c636f269ecd3d111a4c3c3c689791ab62634a138f269ab7399c736938b1cad354627d8d4c971f3c342718d4d1377577478444d780fe001403d82ad082a01d420f831b010605446a884d7243a3c2226bc07500f201ec02a84d71b2a38746e68e6714f62e3a26bc05500f601e403a800b03e626ecae68b3d16c6135c5b48d5b1b6636b46ea8d6d032e00b49964d5b9a7a15e444692df1cd9002e6e28e171b1e397c69e802d015e0bec00549bb80363c343a386f9003a1c8436a807500f201ec02a89bb1b6636b46b6870b005a0214446930f0f1a25e498187311bb61b6c3cc8dd8937701e403d86390c6207cc69e888d0f1a4e3c70281ff03a6) (q (ReplayFast.packedGroup 6 0x3400280470056021404381d90f3115fe006800500260054376853f8e8e1c5c36a84d789ae1d1c00980150a2710343188787039f14fc53c412180b6098408f8085111a1e3430c8a65159501f6006800500f601fc03e826102421c6c0258ebd0096574402d804900563c340e7888f111a47fc3c686191dea04d428984b31c763c4429588a305864d9a289c0491e1a1aa4375826b1c8e0bcc28941cf839e0212289c013002a1bb420686310e8e1b543c48d5109af1dc4070877280fb01ec006922300fa073e09a8ef480fb01ec0068005009201f4731804b039e0a3475e8e3b1d4e1baca3d44798dd65022181c17702e62cca0e7c00d000a011c6f74121801a001402481f50c7218fc0f99245054a0ffc3fb83e90386185203ec00d26fe01ee786807d00f6138c9a389ba811708f4024802880f73c2403e807f1e1a07dc23c84a5024201ec0158033006200bc5a68d5f0a2603ac2bf8d6280f7048423c807d1e1a022c03d81cf09ae12945a6804b1d79073e03e84790242022c03d84a506062d340258047009239fc0e78115023e47bc6de430380fa11e4090808b00f63c340fa81f7060648e42bf90a51e023a1c72f86df10250c0e72b873700b639fc6de811f060602122bfc6f728690c0e73f95cd10f101ee7868d5f018207dc006805500f601d407592b712460b9408a8b8f1c6602146958e57060636f2045c12108f201f4786841f082a07dc255808b0afe003402a80750636248c2ad80a1192e03ac08a82c305ca02144518e2d141a21e2491ce871252397a2bfc08b024211e403e8f0d0afe135e26b8e5f00b6248a26bc41f082a028426b831a92471c2c49149299b8a047cae3898c92473c3420f84150142504c18d457f81161b74255812100fa3a2c39b95cd0afe015c43c811f010921e6446930f0f1a25e49df8d5a8aff36cc2bf881380b6267239bc07f01de47bc2bf8115027a1c1472f805b137d022e0908479094a01f403d8b4d008e022c08a8813023e1cdc8f78daa9027045403d91ef023a36da39bc813022a12945a6804900f61b7408f857f0e6e1c144b98979278a48949878879010e47bca24481380f634dc4094897823e3712409cdc9023e3a2a3cccde7023e36aa045c07d08f212945a68049008e1ca403d86dd02423c3444b808b1bc237b49c5855b1bf21d1c69b8dab00ae4fb44518dff05864acc61f408b88f212945a6807d008e012436e889702423c343cc888f23fe489469393e510263c3471d8f150bba1bd4161808a902712acad74799894a2d3402380490dba225c03d808500ae512469b8737a71615fe32186390c6218fc91584d71e01048623c807d0afe1cdc006804b008e012440981210f3234dc0e786dd0e6a225e006897312f247fc912930f096a02246f78879924626020e7c1f31c6637a436f8ec90e0a1cc44b98979244a4c3c9338089039e3a740e58e431c1d1e66006804b0242012402384a51e1a21e47198de91b7a1b7c02b8085111e4c3c9128979049a1cc41bc87070e0a3b3476887991d9121e600681210092011c2c784a500fe3c3444b926b0a56055407482c31252223c987922512f217749c5939d1bc21c1c9f2887892530214044805703b236aa44bc1f3125247fc44b8973010a02249ce805700b2072c3838dad1bb60ef4984492382ea093243cce471c9e392c3ccc7470f321bd4950412183e6045409a8121256a36da409c737001a204c08a8135024246aa409c57f1026021440ac05b1cc5204e03e87370092011c02580130afe11e498789791026205402d8b46902b4c3c4bc888f23fe12947868e571ab6378c3a3872127ca4e7473887070dea39d43cc86d4902738cc9d88e288e6f15fc23c84a500fa3c340fa81f7169a1cdc295855f1026205443c8085111e22348ff878d176649ac7198e57047a26340148075157521e60fa81f700aa016c014823d1c51205623c84a5169a01fc12282a890273c340fb8115026a038c5a891f917651cde23c84a5169a01f403f8f0d03ee03ac17282a88aff11e4252807d00fe3c340fb802b006600c40178a69169a04d4289855f01d60b0c1728e290e6e4a5455d82f3165d144e7198de90df20b9412f8385055911e603e807f1e1a07cc23c857f0a2600ac01980311026163c49181f701d60b9440a8e3290273c340fb8d5f01d60b9471d45139e1a07dc409851310f204540728c9701c6349c16182e5125225b485248798a26204c786887900ba021444791ff1a4a349e295896f1abd349602e8085111e489478681f701d60b0c17285dd1c7521e678681f71dae156c64b813d01d6370416182e500ae38dc04288bf0bb9144e289858f00fe3c3440ac517268d144e2c7807f03e6144ca7748139e1a1d1c006804b0092204c40a852b01ba21e48ff896f1d6a357c7198135288d204e024804b001a030432186390c6218fc16180db10f247fc91285dd279238cc098881290f3349444788789a4b07dc0f9805d00b6015c72d8dc10632042240ac049008e012c06081f301d2045440a888f010a022402e805b00b2072c75a8deb1c6e396c70986dd28f6390c75048159e1a489440a8de91c661b7c126877506f21bd47664815a3fe3b6c409c6dd093601743848085111a4c3c93c897909a635dc40988151a4e08d443d457f9e1a07dc741805d0afe29a4042888f261e47fc912897916a2) (ReplayFast.packedGroup 6 0x2d34731807b1d16002403e800b000a01e403a8f0d01621c6c2718dc900aa18e431f80a10fee185426c40a19c322e1c753400b80fa00242718e8b00f63c34050800b00aa231a050c115026a047c64b8dc500ea47ba005c00909c63c349a3807b00165044ae8400b9e1a129403e8b4d00f6107c20a831b039e01f400484e31e1a4d1c03d80a1284a002a050cf0d006602c475c8dbd0af23b22005c4a500fa2d34745800909c63c349a3800b27063cf499680a109e615e46de40a183a6385a005cf0d094a01f45a68e8b03ee156c07582c31cc603d478840099d1601f4786807b083e10540058009094a2d34280941106360284ae68c6e80af11ec568400b801600260048eda8017002c745807d00f63c342528b4d2692091c02b91ef022a205475e84a5169a07dc0fa8029047a04840198085111e22448ff88ed28262cbc35482f3096614ac19a80ea8243067472b4057894a01f45a6812100b6015c6d94121882a129403e8b4d083e0c6c74581f703ea091c014823d186e002c03d8f0d26921c6c3c58120833b07dc714819d051a228a123c00b00f63c349a484a500fa2d34745841f082a07dc02a807900ea20b418d81cf2b9a0484172829901d614ac1238033010a223c44691ff0f1a12cc56586a904d636cc2bc8e6c848f383c72b8ec91d3a1c3c94f41cf8e364cd2090c82d039e048475c8acb0066571a0e7c1f71c8e3b2401888a3010a0b0c44780eb23fe508a090c1f702420b0c075852b033a1864468930f010a15e40198dbc833b38a472b80311b325082090c0f51c52228c72b400b80123a2c03e8f0d00f61bb40028083003a002c090819d169a01d4a0781cf254a4d9c5708a811ad9067603e8e8b00120014041800b0242015400d801d1e1a01ec3768d8b005a0214446878d048e01cc72d86191dce1d1c38b819c848f21e454141cf80fa3a2c00480050106002c0908055003a3c3403d86ed00fe107c20a8b4d00f201d4a07831b02a217ac042888f0532073c6bd8d751ada2e1c6c141cf883610541df81f3039e395c7028db3093614d405789d3168651945be41cf89fa073c70782471b5913f674e8db9048f14d459d41cf882a106c1e583a1170e0efc6de853516f9002e02a801d1dae2d3403c807500150486002801b003a020c745807d1e1a01ec376807f083e10540e781210e362d3403a831b02a22d8cae687470f1215fc36a4121800a015404180091d1601ec7868d8b0f3200b4042888d0f1a04820e7d277001201ec27e8eda8243015477386191cb601cc5414009801200b46c880090062048471d419d8f0e1dc40e786d482433c3403d807d001202c4267807f03ee07cc17280eb0abe1cda058c031006607dc23c85eb1c66156c4b3400980ba01f403d8f0d03ee204c00480b108f2156c64b813d01d6045416182e513ea228c49140b18012204c2678e8b00fa02c4699807303ee07d411f80290946133c03f81f30e6d02c6060805d093a107c20a81f3063a1c3409080ef147e043c0388115010a223c44688910f1a49e445d8acb09a615d42b98d2f1cda388c11b8521265e074c2f982f905ea0e940ce819f016221f2090c4cf14522a0c0908e5e8013204c7458f0d00f61bb43a3871700121dc43b9855b05860b941238f0d0abe156c38b874700ba1e2c1798513063220b4451889793e23ae2416c135112d144e786855f0ab614ac02e8513026a397c6af852112425082289c05d010a228c4468e570f1a1482123c05d214a04d4042888d0f1a15dc3c58daf05e60c642908e28801301ec38b8f0d0e8e204c02e84cf00fa1bb420f841503ee144c4b68115010a223c446889123fe48943c688ed0f160bcc290882d06364a8412380eb050614ac2ad800928422b6a004c4a31e1a1bb43a387171252133c004424780ba3c3403e881312da0454042889111da3a2c161833108ee26040f994ef0b4e091a4c0c07f02a900260048eb8905b0bcc786807d12da0454745807f027a0c644c082c305ca0cc4714848124e639e4374882d1ce126060f994ef03ee03ac2af851092db07dc072876f01c524a600e92aa8a271c5c3a386cf0da2144a0e7c747081a18c40e74813800a3c3403d881310f201c4039801b0dda1c5c00e87470daa01740418085111a49e43c6878b0f0e0bcc2908e0512ca1f5473a48798e2e1d1c20f841524de001400d86ed0e2e00743a386d5083618fc43c87a50f660a0c952877290f3006c3768717003a4d02409ce8b10263c442c08dc8902701740418085111a1e3400280731e221864731470d8e1a1c5473647998036007437687470e2e1b543c3857f8c72105420d863f1bed14fe78681f701ca038c29582c305ca38b437584d7896647e493944798a0e51c2146c52b1b0d01f6745800d000a0124023804b005601ec03e853f09ae15fc3cc828d1026017451b8879124611e44fa4923abc23b2243cc00d000a011c6fc85811b5511e623c81dd26222312409ceb51bd638dc6e08ea10dd6047ca3d4799801a001403f804b00fa15fc3cc81f325691e660f9813d0e6f1444a77457f801a001402587e689af01ec29f871d001a001400a8f0d0dda1d1c26b92a08a7f15fc03e800d000a004c00a8f0d00f61bb429f800d1cb639b451f8efc8aff01f40068005009601ec786826100b61f9c2bf8a3f2b9a1cdc446878d0c3209ac38a8ee68e6f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0433d8d83234e211a6d0c1d71f2d36763a082aa9b33170cad44d9580d6071a12ec25d0a25304e3458c129b230d1c24a4d8f855e0a9c03692d284e706f41394d8b8fbe1cda6c1c7811b05361e32b85371051360e079830e9aff06fc10449938d1611cc4c94d7b8d1603b439b820b23461df43e4819101de46ea6bbc44510ae52fa6bac1b103d935be3e18183072935b69b3880a9ac709541ca478588e21a2c8e286d516c61e141924d5f88260bba6adc77d0f922aea6a8c62b0c25352633d94ce9a8701a403881ea9a7b1d044054d378c5618ec2b54d3383060d6c6934d318c52544a697c81d057210921d3c3a7061134b60d693b89a5711cc07793d49a53349426886250c05349e0d381669a4b16642688584992f266c4144b63820e2d8a62ec245071d2cce8d180b3166530fe34591b0986f19a43224c13884a468c5d9c0b916652b6e3318ada8197195c3ae80ca971f14945994b8785564b440f74993932601cc9ea4b7d8d6e4d625a1c4190816107c5a14b698832102c1c84b63820a00a25a8c5170aa614525a6c20b238e071a5a3cb1b162e1b5253dc663097229ec2f142c18a4614941604b43a3aa412c2124b41889e113462e4b3d91f2230259dc07713252cce10591a300e20432598c04b09992cbe00f81c68f3f1e7c36a4ae18a324eb42874adb8972158a565c73717ca03b255dc68b08e62152541c7850da9032e06585952a6529963ae8a6495030ae4a0e4a7b8c76158a53cc1830bd129a625c85e88fb31f643f186d494cb032c1694a4b82d20d441c94a4991b20b4a51fc63b234928de01c94609453016c5c34a258dd64fe2506c709281927d623287e693e319b48e041218dd204824e9c32d1c6127460188c1282db10d40b649c9888255b24e3c5932b3d271633d958e937f110ca7949bb80b650da1d9c16107652676030932a908311644204573888a15ca4c6c1491a85260601e94208a43019c290496d868653f24b3c6532a4125962209554807700ec9f2492380d64b8a490c6612a010196032896487071194990415d87060572123c6fb048d22ee220954a9147142c9f0489780a24bb2448c46724aa4e7c428488d88ca564243ec6850d4121e613792e6908319dca56482d8d0611b442848158f86179a409cd931b2219121d3c9a710820e9c48647e78696124a3ccc46920b11cde345847310a11c3628e86510c4d18e631486330bd71f0ca81457f835e11ac1df45738f7a20ca2aec44108ca55b22a5d1a329dd144e22185128a7f110c1fa824f0a27532ca7944fd809e177ca8844d78ede125a20dc7db2679105623993cc866b152c2ae864484f709ec105428d8cea16d4aca85fa82bb05743ce426d80b64efa123c04f1f59073e2859378833b01ac0ad81e1038d022e0fa81f701150546390878682430de412640b1801a487a050c5530eed02569cd826a81071e1c3ee94d480fb0e84136405f80e20722005c071022500260048d5500163c3402f808f09c613f40028f3700fa4d1c90f8edb1d7a139477a405f801607cc05394ee801713f478681f503ee017c002807d256e157c005823f0052129414781ce8017017c00281f3256a017c00284fd1e1a135c00584e3256e157c12381f701c60b0c295807d083e07d420a831b0106025450689c7139200a204ac00b09c63c3427e805f000a01f426b92b70a56157c0fb80e30586091c04181f5066a12944f080288107048414680b080bf0254005ce8b00be0014041841500da107c034831b0142002c03786390c7e01ac3098f0d03e629ec0a8819d01262d020cece0505f636b20a8c4b1112a06742758eda814301bc31c863f00d6184c0f98b69167a024c4e88b308017017c002806f0c7218fc03586131e1a1e64005829b0141002e037800a814300140378069082a01b420f831b010657340a88b6316d21344512405f89fa3c3431c863f00fa135c9a3841b1e6e01bc036806900d6184c02f833509621c5c050433583ee038c16192b70a560a3419a441b9e1a13f49a384d700fa106c28980ab039e12945a683ff054d073e95b8f0d03ee038c3b382c30a56135c2588247039e38fc760828d8dd60a32289c4fd256e3c340fb80e30ece01f4037806d00d214fa20dc4fd1e1a01f414784dd08361e6403480a088373c3427e807d09ae4d1c0fb84dd05460a3c0fa840d0c721054318841b0c7e07cc0558513005215cc3fc87f30bc60e4430883c1031a07240f64573881a10542478a4b1389144e2068639082a18c42b9869d091e144a2b9c1f50c72105420d863f03e61fcc30883c103922abc70c8e6307420ea4758453fab920282289cd2d1491140606f877089fb003401f800489af07dc17280e2866b225c75a41cf83ee039429580e3058607d479b81cf00520cd436e828d13ca47bc058433593ca47bc09041cfa3de073a146c03d09ad091e7168e7f007a14fa0e7c23f2b922a0c5148d311dad06766a48e8682a3020c20f840d16960a6c17340a18142190c31c86310c7e3c0477385772455028620f8415063a0282090ceb9024a36f2058d0a5024a36ba03ec147192d01ee01e86eb24e5002e7418e9700d23cca004cf0d00fa0024005807b0fce11e477140a183e6043c5418a290b023b5a005ce8b00fa01ec03f8f0d083e10542528b4d0016001404180750636073c05081512b9a2daa050c4a500fa) (ReplayFast.packedGroup 6 0x450a3afcb3d0ebd4c46988914b09d2456a994c24105d14c9e9888f81262b139c7c2531189de13d489c435b8b820d6a97bd227098a21fc37d8394a57f1bbc37983909e931bc426543b188b254241d84cafa0ce44b41d490c0965b210465746a7842e1a3495f8227165904ce3538133025a04dc7a452ed87e6060c8c9427b8e4e4b4413d52df847a4b7a973c4c900261b52024c04901d54b9606e802886b70d6c9fe47798d6e1de2084c00f001a0422971cabb08e64df410552df847e0a9296dd15922d613bc7c44bad842e08b41138baca5b31bdc2624b318dee2cc2961c17f00a540960f381e520494b061158b78a56f078410552b3845608b4ac252ab80de055286bc2ff05f6435a952c30522094a867de82cf21154a7e094932ca53b439486082fd22554a66607843918d52cbe00b8b2ea52f0064006818ca52b19e40cf82009cb71ed472d5287814655fa74cc6651d311f9e233843f0fcd49fe0f98f75041d49de90781f0a4df0d4c82c526d8dda47aa1b4c46706d149ae1f4826f277a1e62934c0710389491603b9214a07b225c12f86f90ac53dd61dd842480bf48bc02f4df7a45e37da7a5c2b3113523862398d8b0646071a1ddc3bb11c11a9e0998f4b02563dd2139c2731dc50ed61b9903c84e70ed41398467087e1a9a707c00f1c1d48e60f2820aa46f003c006810aa45f007c00c81088f3f47143cf8644a3df1dac3dc8832876b0ed47714eb58a2a16ba30fc25f009a07c21dac61f04e6119c1da89c9257d38163b18eb4876b09cc233861f088220640f9873701da1a2c4b293f304160ed4201842506d223860b087a0876b0ed4702461f8c3e3b8a46bc3f304aa027415247a18f420d8a30fd1ef04e6119caad8ca5245e347a186ceab29d10b461a9843305661154186889b11be238430f88ab11ae23fc0fd82d106e60eba917cc4f23de0fe424a8341064e10d44078273022a49f463f80ed0d164fcc159877d236203bca398cc8876b20641da83b9084a0c5c20a4e0590320ed41dc84251c0a1052139cd21045209ca90ec433243948a61ff81ee84e709cc673521d8caa528a8fcc3f91b2109ce139811523de0ff4220849108ca49f28f7c22317b1479e37a87c690f306a443c496992d22102139c2731dc708a4673491b923649ea6d7c19f08010da61f6954c86cf06d403481ee84e709cc21f8347092a124c1fc92da84e7347c62784391022045493e84650446031c32d8bd907f22234aad8491092a345c6528409064e0d0463f845d056609cc1b3836903f509ce159845d0cee10e41398cc90f024b12139c3f908ca06bc1398daf02223b8c7e351df88ca53d20d0c4590341476634493189d3b11042308e9ca377110477a51ab846e4e0413451a9885e20a28d2d1e72095390e7218daaa1671c9493f5085929217ea5c7c635171d05d60ba91c2a0b30acc2188898a09710d4415437d879e0df27fec1110e553eb639d88089e83478491f4e379a3e38dc62744d7888e135a793c6630ad63c9c2b44f3d9d06109279bc79d1e67007c00c810c9e5f1f7498c4f2b92b21f42793c4b90b5d3c8e21f834729b93c6622a94a69e2b011c0c2436186c20f02788c45925820ec2783c809276a202a782c5e50bce1efc2644f018f9e52e270ec01f002203921bdc01f01c906961e7837a834319dc70e4007834a001c0d04efda3be259a77cc251013a0aba74ec8711d393bd633294b69ddb14742ca85889dcf3b8c69040e184a203841754ee38f0231fa1cec39d06113b7e01f80e49daf11948ec4ed1868e3b36232843f25793b260cc84009d8b22f43c685209d831f3c48f4eb987d20f0275ac41b1d43199c7504eb18f762012755c0ed062a4fca752c4632a813a863b487b91061125e3338497106a1d8c3b490b29d3b0f842474e9b8e361b5274cc7bb10613a5e4318d8a9a5734ac186436986e60da484282d086cf10c41b34e938e820ab2747c46d0fbe3a1e435885090f30d7c43c4e838b7a16ec1b14403862e38121b3c8a9115e243446c840306ce0b42200c4590f9e4b0c420430f86821252185c30f08020c2a73fc1772add39e63df87b50f0539d63df880a9ce3196c0bb94fe9cdb01040c24e6b8b724bf2733c1a706c5398e38c87ea9cbf118c19e848e9cb71efc36a4e578042004c0724e558c6a1592727c4a90946178a725c445297d01260248047071d2a0e22283f12ad51e0e3c18a829c8f00340c3407386420c7403992b49c87005c00680e69c7f008c00a80e29c6f1d746814e3389724832718c6f50ee538b603b831e9c534bdc16a4e238df21dca70ec7cf108d376e6ed88449c33207494b4e178d821dca0dec1bd037200a253bc4450f7a29da709c663246d383e006810c9c0b02e4a214dff8b8219126fec46b078109ce23582729bf319ec8d442c1858210926b1c041030d0e9e22e88dd074d09960bf8d6284c7099413195289bef01c40e14df390d6362a6f7c71d242937b633a8939129237ae2c486250bf937a6435955a9bc7198c2b14ddb911226c26ecc46523ad375631e862f0bc9373615a833b05d1372633d94cc84f306cc13c4dc5a98e123a6e0c6c50d961e1a6dec465092136e639187889b6f082c03891a29b6726644d388409b5f4b641034dad80d6070a180c39d060136ae01f80aa9b53170c3224da587021092180c45507460c049f34d8388ba)) (q (ReplayFast.packedGroup 6 0xa6c15090b1221600f4a0f88bd0f1a073c9be91650e2a14844ce82f3203a050408785ab0b5e08149f141cfa83e22f43c6907912be0e84031916504ce504417d901c815b138c2c7943328520a6c150828f26fa43748aa918f2162442c83c803d0742018ca0f88bd0f1a1864133918d05f651b480e40838fe6020c05681cf21b90cd614d82831ee5073e1479235286d02b63f98083039e3c74a1b88a30e7e138c02284cb0cc60a8414d80ad283a1fbc8c791652162442c1ba86e908f222f4461878d12124cbc4af839b20f20cd42f391a10b7a36540e590f6866b0cd40ce44798492502c1658fe9268e462219ac7f30fde463c14d90b1283a0dd415085c50e7e1c643eb83350c1a41e40ea86ac866b176445184a30bbe0cd42a6852323123fa417586d5284e29b20e7c7f31e3a1fcc3f780ad231e11e4271937d20f2507439f8719039e3e5c85881d7047a50ec91385c50d5a0ddc82384d909461f5c30585510da91ab61d083d5120a23343c686ac88f350743f984e326fa41e41d0873f06ea1ba40e78479099617144668da107a923364838905130e1e34a0a45518a46177a23cc02b009e50d492040ad8fe63c82041c4a309c61cfc38c87f3286202b4a08855108f2105c207881b084220746ef80830daa4b9c7a2823d047e154c1778e531cf60c9479d82cf060a296223cc7f31e3a138c0568479015a138c38c80b08aa350c43f98fe888f311e439f87ef0e32132c26485510a8e177ca1144798c165352056d43109c6507439f87ef0fe602b4022829b0542225445184cb0a56171423c8ff31f663f047f883750dd20b2c94f824888f31cfc27180ad008a132c2e288a30a56225414d82a10fe61fbca0e8479119a438485e908721be0dd43749438919b02b4451852b2862225414d82a105d650743fb87f3221611ec095849522ca46248588715059e00d444f8b4f0282407244ec375283e230c48490f6815b1fcc3f7873f283a11e4a18918f146e233486e805b1fd200b405688cb11a248949879274815b23343f994311fd21fbc39f941d146e11e486e805b113a02b41cd87df265e4e4c133870f05e604448b4489d805a437402d918f09c650ec858941f01a723149879442815b23343f994311fd200b43f7873f283a28dc23c90dd1faa154c2a3852b00b6463c38c84c31f36049c040888f112622749128909283e42c414a910b21ee0d9412f82c326ee249406980ad1de614844af8f2120f2407417985df00e208140894ef380b63bcc86685df1096478c3f581110c1a0bcc83683a104cd3e6e2e287f30fde463ca0e8f9b208d49d6040941f025249d48584f9b80b600b48c48f9b2887049c0404f9b8dc20ddc016888f244a261ca0f87b121621acc7cd9275852a442a87bc47b07b13f568c784e30992489c01590b1283e2314987802b00b6020408a85aa919b1fcc7cb489f933a249444f88cc9f370b344be8760946f1fcc7ea941c88f350c4271828f05060a24858918f146e013c26584c908f217142958f9b1fab077c7cb4f9b9f3600c4a0f88c1118a227c9878fd500ba442c7f4812901013f5601890f71faa04a4164927501013e6e1ba86e91ef63d4c7cd943984960b2494fc8c1118623e44c487b10d661d8251bd4351f2e459488590471fd201740948a36a19b43dc8668fd5253e45a2a1bcf9722ca13b48ba54359f2e07748235429a8524592514c03321ba442c5149078a8673e5c8aa84f322e950be018924091d33e5c27491548667019c17e861911d20ccaa14d15509ca45d2a13c2cf053642c2a11d1a109b150860188084929b25343014f4b88aa3d2a954c715255150763fb87f3225d505e1ba82cb049150563d886af280d504e8549129230a503e01e941ea81b052c0a290a522da092c7eb540989a23e129fec37522a14fe690b831aa0570de481553ef88e6082a9f6d4a10f154f9e32f953aa7cb197ca4a53e38cbe1a829f0c21518114f6e1a28494a7ab18ec31685e2a79b1a04a7853c98c661a729e3c43d2682123a9e2cbcf01a22eda9dfc6630bc545e6852917906ea44929dec14b09294ee6856882121614ede86e882121b1391e00c8e469b8b10fc6e253b589d2075c8b2937d20f14ece21e934109214ec68a89155104245329d6cf8f1f2e20847c953a58cba5322419c44110654e7e4398834a73b19748d0409f801e003404f9276a70f56ac3b8881d270d3b261a98ec8a73711044398492a70711bc34593f30416069c5b1538190e2558a702c8631d32381439b51bb90e246ea9bfc71b09b14de64b387ab2a554b0e22f82009a7b0ffc69e5295885a4b0a8f7c44723dd115e22b929490f30f9c43c426587e60992693c17b1a4d352622e8d488243197443e4039807204824fac43f13e94dde20f80090ea6103417648c980ce23229a5c07126954b1622c92c48beb117c2fa537380e24e92377c45918b10976377825ca6e31f94308536f88a6113c2268c60a54b3e042788f8ca1af435c800901b05fa401286bd0d7254a42e29adc439104d4cf60db935aa58710dc99e425b84b64b0a64bc42f192d35be1fb8d6ea6b3005c00680ea86b705e41ad53518df613329a6c017001a038a9a4c7290da92cc62af8b30857f0afc3a85315a6223e0498a8f8ca68310442038390a65308f499452ad887a4ab299ec43b18614cb62f08564a65716f40e44b3d89ea) (q (ReplayFast.packedGroup 6 0x1c8476744d38076356203ec2dd1c45000e09282950076000c6ac8e6500fa1c9478d42f189ea510203ec4a5103a206c11e8ecf0daa1b5c1788f0b00b601f470d42f19e1613d475f4003824a0a5420e8417077e00ec30d8ecf02de3d7c26980031aba35041788d4a8007134c001897c89a7206c40c8e1f1c4e38547088e530fd617bc269931b072d000e1d081d70006257c8268ee08007206c40c88cf11a2229c9878003010e17bc01987eb1da525f67348e071cba39640eb87198dba51aa30dce650e0600ec7af8125052a186c38f8f311ad2389c77784ef209a075c468878d261e25c4a3a808727d2369c0178f4705b62bac700461b80763d7c092841d082e0efc30d83a11c35186e38193930f1a25c446789090d6e0a5401d881d102e3b7438c861b05e60cec3b9897d154a35745e28d6092fb1c0c01d897d1aba4c746b0497d8d6e1c0c0eb89b512fa0f5230dc70327261e344b882950076186a552c03b03ae13bc1ea8dd106ca225a4bec3650056097a38ccd3b1c3e389427792488c37186c62f84e3103233343c087351e51186e65c860f9e1613bc6ac412580760ab439d823d083a105c1df803b055a1bcc092881d10363b3c36a84a502de1d0431b863d094a186c20e8417077e20645528ae315da1f3c7598e770742389a0b7cd591dba13a475f4125903a206c31b88190e321facad686d480770a0414982970076138c74381250c1e52440b748e99d7e13c477b416f883a105c1df8421103618dc40c863d1ca6184c26a87eb0e3e0c7475488e91d0a397470a8ee9074205ba474c4eb1cca37a4474806712be382c30c8e248c1f3a1c01d82970502183c092803b09c618dc31e861527a11e5e36d872e8ec32eb45d78211044a2fe2092c7610076138c092937d094a3a1c14b829305020a6c40e881b047a201c37e86d50e061c847328e8d1d523c6c7898ebf07460bf436e897b04d11d8620e841705020a5c01d84e3024a4df41e0829308423b3c390831d1cca3a347548f1b1e260e8c0b7412585260a0414b803b024a3a1a355c10f017d0496092860e8c3b187427584f11d6d187676c84e71d75183e72984d51dba13ac7328ea91e3637a403388e9255d049626a8ecf024a3a3226acedd09ce3afa092c6b70e3e3b742108417063a138c20784e709d639947548ef71e263afc17e8895131e37a424682ed1b2611ec1668c0e80770a6c7858f450f1a0a5c149881d10323a3401d86ab0e16049470d43718a060e62092c063280e4c0c13586191d5a3acc1798ef280770a0439a897323fe0494381870b0076394a092c293052e3d14746873512ee24243c6881b10320494355938f04d64e4c179839b09aa0dc4392860f0fd50dc693c878d0c324e4c1cd879704d60bd4179938f0c82206c2078637082e18bc40c863d0ec206743f5871f1dd248ac6fd92a90cea123423d81db0c3a0f640548371258a334a3b0c81d103217bc26987608f2f206c40c8ead0e3e1fac2f7860f09a63a8a26ac39b052e3aa47a2878d0c3249e414b8293081e18dc20b92af1bba3d0c26a848d1dde11ec95485ef033a4db470081db0c3a028c59981f91b4d187693c92a90bde4d2c0538bc080770a042528043103a206c317863d047a3b3c36a8e590dfa095c739803b1e763792092c12509c2187435547619de63ba2355c2811cc9049614081251cca18760338edc85f333d42c98cf0824b0a0414b812505f2399226ac297094a0a6c40e881b047a1c84a9a86d485f33aa41d18f1a824b107420b8281052e0f041498f451d1a1e3440e842110320be418d81250c3a4e3c17e84d51bad187640e88191b6a0bfc26a8e6e824b09a462d8db50a06029c730812516bd0be61408f450f1a0be41348e6485f30a041498e8d103a206417982f91cee0bf47a184d58e421e4217cc2811cca0a0414982971e8a3a3417e82f3083a105c1e0806b13160be405480a7094a207440d8819047a043459785ef09aa1f4c36a87910f261bf479f42f985360a0414982971e8a3a3417a82f905fa107420b83c101de133c39a897312fa262c4068817103232ec65e8809100e215c3d38f6d0cf635242f789ab135e1f4c4cd88870d661aac3cb858d1132187428e84390ec220927a2c9710e6a3a1a79dc1e102b6425a779c71f0f213b3e40e881b047a128c37f86d49d0f0a6c7854e7b85fa1d148d54e538e121c2c72e4de99e1e225477b4ddf9cca3a349c78dca9ba33b8476184e91ab9368636e86db1d9d296638a899d146f1e3c03d4a2988824e7a04ac067012923a636c897a919b3f442738fcc917f048c9aa489d80c20bec04a488f85963eba356cdd1067118360c3955b0319182e5d3875d17310e5e36e8396880b0e0420240958e1602522a8c20b29dd153622286612a5911e62398de8866b119c74341cf8d0a119410540ad888646f4697878a81071fcc0568083051e4372041c08309c650743f981cf22aa4ed47cb41cf8fe6020c13380ad039e0a2486e426791d245920e7c7f30fde507404180ad11d250cc0e7941104ce0cd47ce8f7b1ed600f444e4267806640748c790dd221651f4141888f21624894a0f41cfa2ae43247c1914105060a24a08909d21de403c018947d117e507a056c7f30fde507404180ad04c2138c8aa918f22ea073c4748f9722ca00cc9da937d282241e480e83a11452490414a90b0839f) (ReplayFast.packedGroup 6 0x8ee3c7941e847308e411d8898909711bc105480d868a465a3bcc6631c9d1cc625284a30e8202a428a47199d7e3af48e246fd8d961b1435e86f38d9e2d1a36cc8b30e191b5e40c868323891ac688485f720c1186e600855f842a336226dc7470e960c82269c6b728790ce623d88be814f029c7e68139028e40342bb9142814f0a4c8768297222a0a048638115014e13ac8a1814127f64032053c0c10502431c033829321da0a5c88a80a709a6450c2ba914f235e454c26d95c5229a159c16686d90a6e0ce461a44dba22a43b423d914322aa12543528695199d134e3848115028e052c0a08fcd21da40340578281014e431ca7781fd11490ce61a490ed058604548a18a0d12ea23b419c847b052e445225ac05d00621ac2247c1e51b290e5e29a8a92870f41ac0ff901085e31a0c2d742db90961e1a148c03d096909f63308a2884d30b2c93942598d3e21da07cc70b026a03e212bc5791ba500ee40e87170075077640e8421082e20643c381110e460c6a0cdc57b122505665918b2910b22d1a094c78119f103d640e88170ee1022676e8d5909da3bda042c4ef1db901f69468d5309de3b6202cc06101e9001e17f8c168007000c02c84e3242e001c76e4059810a07740018283000e0164770827f1d46134c03e8ee902524e2a042c059000e000c13e8e850262134a02cc4d3000609f402c81311d19016611e8003024a095c12c86fd02b2134c13f827d050618bc31e80591d2239f40cd85e304d1016611e8003024a095c12c82530dfa07740ac84d304fe0a0c14880890336383402c80850e69066e39a8979261e066c70d42918c5e18f42f18f0b04d33aa4a2581cb25ba09a20eec15909a6000c13f827d05063a7c7618e810e6a25e49878131268905660038003047a1bfc0928edc825325e49879344824b207440d84a5269100ee40c8786800f00ec0038d58823f33943c08c66822f15d46b28723103a20642bb8791063234d2003c0070113000c1418f0a80fb207440c93a2800f13bc39a807d0006001c767872704ee09d413e8e8d09de1c244b892792b6a17bc4bc930f022e04c404481cb038e056c13441179c36019478d407d800609fc754400789de0174001827f04fa001c08b8e7d1d3e3abc03e8255049e0e5c042c03312e625e48ff930f12de021429581150252047c6c292d51b75045e00384ef0e12203475f80330e3207741cb897312e247fc93c812512de56d432885b50ba6147433a895480fb1bf440d88170f8e17141cb91f1024900be40d88190e4e0ef43f5400789de1c24001827f04fa001c74093e912f24c3c9b481df1d3d001e001827f09de017413e8033271225e498782f1010a077c0988e7c80073994269802f00fa1e344b8800309de1cd4017400380fa1e344b888cb23fe00bc0018117000e12ac77b861b09ee492208bc117000f05646d0800682b3206c40b83870dfa1f1c2e28ebf024b1b7427a9336822f001c36c873509c63534787407d80060a4403e8e8c81f31cc49c280f880fb00bc02d86191e2609b417992e0805f000c14c8f0a8007000c0178f0a80a32bac403402f8e7608f4379802f052a01f4754803b103a206c76786d500a23b72043c3a31565014602884e90e822ba2028c0511da63a0420784170fe61d042478ed502de2972028c0511cb101f60018ea9007608f46ae82950de61cec767802f103a206c36a807d1ad205bc6a2840f082e1fcc3a0848f14ba35aa03ecd4100a3105c20e87c907460f04559402f903a206c2528e9a8007000c269402d8dba001e385872e8007000c75f84f50dba001c9878979275e3992003cea91cca016c0ef82f080073aa401d872d055a001c2698051000600bc0ad8e65010e00b436c86db00fa3ce2016c02d09de4ebc4d4897903964c3c464939100e2372a028c02f0bc20142043cea900761cb415684d3022e077c04341179d9e205c36c86db1b463ce416d855f0ef1021e754803b0e5a0ab400384d31cca13bc02e8ecf0e064ebc4b889790f1a4c3c135808905e6045404382db1b25021e9d789771212225c1b28158805f09a4043802f1be1021e277805d022d0146277805d099e3b3c38186ff00a21cb401d881b102e1334a1d87c70a2e0d94127838d0aaa168c0928e65010e09a60ee8df0810f021c4da889305e624240acd3a1069d0496016802f1ae5045e9898734800f3b3c38186ff094600ec39682ad1d52207432084230c6e105c3178819083a08f40038d411a9e42cc39083c11ad235941d1807d199a35845e289710f1a1e041344007800e00ec39682ad00fa3c3a003cea91dba3b3c31b86ff047a128c317881d0c82108c85986d90e063c6c732897b2671000e7548125052a00ec40e881b047a000c3e484d30dae39a470f805b07461c4c99c81d7119e2344453930f022e3b0c019808709c63744252899506ca056426d8253000e1b5226dd57d04be3cb435b946713090566006804d1bea136c0ac4117852a39a499c88d1261e233c45381d707461f247678007112e0d944ca4007852a39a402d881905b60cec1a48d97005a51d404084e3022e373c7fe810f00ea07f491085ef000d1b5e09280031cca01f438384d300b64ce4468878d261e25c45e28e2103ae26541b286d705e23b1a36bc07d112e0b6c6cd802d288501f640e881700f9054640e881902a1186e76e8ebf1e26)))) (q (q (ReplayFast.packedGroup 6 0x427c37582611dba3b6c01984e3003a00541c38141062e02ac4f2915f0e1e08c488d86d321e60a848ad8711039611fc39793f512e240d43c681e1209a41aa369c4a52236072c8af909f04c20c9c17e82a715121de48b2847d15a23a9423191ce8463129476e8edb0d961b1435e86cf053a0fe48798ad1090208c48b2878f168d0e1e25284a322720ce484f803d006600540119011070e446c14e82a321e6456c9c788cb244a51442ee8fd105860b2c073c14701ce156c8ae4387894a404419c909f0066138c00e80150da643cc0a582a10156456c1c381e1206a499c45e878d0de50e1e252906b070e0e84528959915651b4e25290110672427c01982fb15121b4c09189e48da70f2c25281471fa211ec1648ad1249a29ba18bc6d30d961b1435e8027003a005436780230b5e16ac086810b0f0e197c18b87848ef312942519139007a1fe43f9916122c61d7e1d192408de701840e5870b094a0ce484f80330d961b14826826b255e41ac179830522c607848af90350f124fd4424847f22c90ce625284a3227200cc14b829b0526446c8ad90f309e2456419c84a5094644e4019829b22b613c48ac829321e60a5c88d8edd1db6138c23d8ad10de61252388d1650de71e3c2d7433982820ce480846e780ae052c88084e721d917c687c84e521d9171e25284a32525099e25284a302b2139c46682cd2299056685382cb22f5021e1648fe080af015c8a184e722d5015e27584e5229500ce25184a502b24c4437985c704ce1fe43f980331076021c14485f110d6015a2f8c159094a128c2e5d0ed09d243ca043c159094a128c2e5916322c2432c3c9933907461c4c04345cb89d2454c8a890c70e221e4c99c83a3010f3cac4674033894612940ac931104ce1fcc3fc86f30b8e22fc04385f1006613a48b191610dce1e4c3af90cb0506172c84f475f894a45843c993390746260c46588cf206a261c48486fd06ca1ebc1e9881f08ee21da37ec027002a06122f8c4a3094a056498887f30ff2171c013801d002a44e48a991510be2426c14190c7130a260c2f785f7206641a40e381c508d6490c0c245f1894612940ac93110fe6454c3fc91510f26171c45f80310b97507c1ba890b1186207c484887708ee077c1ec4087894612940ac931109c6099c3fc8955117e021c3bc85a8810f072c25184a502b24c4413387f30ff2215c37985c70b9622fc37e8877103e24142f884e922c645843c9890b213e0a0c04390ca8be3128c2528159262225542c7913922a645443c9890b21360a0c3af90c706ee0e8c4c28aa90cda17c4324925927321742485c031283e1ba41ba88c313121eba482c1cb094612940ac931104ce1fcc3fc86f30b8e0e6c4829151121650bc84d490b894645440e58027002a0a0c3af836506ee063481949058736072c25184a502b24c4413387f30ff21bcc2e3803309d2458c8b09241213e0a5414190f321964ccc99c46fd8396128c25281592622099c3f987f90de6171c23b86fd07360f5c4838905244a1e34485803309d2458c8b09339283e432c141909e92171294251913922a24cbc8638283213600c4a0f46fd8396138c3798955117e07c437e8465004e00542d7834d2332063237ec477094612940ac93110d8a138c13387f30de6171c4aa88bf004e007400a80230b5e04541a6818d06ca4ab41ec92150226242c98786fd0ebf454c4ca90c68dfb00cc274808121960184808426789c6255445f8267293616ba133c4a50946099c37989750b8d1bce2e584a3094a056498887ff07f6099c3798ad110ba2ca2379c4a50946056498887ff07fe0fec3fb85cb0e6e2eb22e5c6bd0d8a22fc36586f28b8f056425284a3223613a488a457b8dc600f4165875f04d1056645f84a5094615ec9938f851f1a1fe413385c702b21bf4591885f15a2119c191897c82b31b2c36286bd0d9e05622e3c95509c622fc25184a5264e3e342bd87f90ffa3df43dd87bd0b521af400a84d704be3d9c2e38f5d06e62a722e3c027002a06322bdc4a528122c444da86c5094a25542c78f931f0a355c4d488bf0d9612a44eb8f950c2219ac34387871f222c6c58385c70b962ca441e857b20a249624ebc8bf12aa128c25293271f1a275c35e86c50d961b3c3f980830fba2d1c594885d10b22b4459184410cce20d24ebc4e30b5126d635e84a3094a4c9c7c686cb09521de42f186290cca1dc458886110fe64eb459149a989463e024bac47f15a10b862ad82e101cd22fe25184a502de22fc4aa878f04ce25d498889a9136a526c568847f0902446c14f90f2936b26a4271878f136a5394252855b13ae3f424dac78f094a007425384a30952539432f86450ad61a1495a9011023a27924d4c4a3094a4c443c78015004613a44d4865f0cc226d40728fcd13af049c4f249b58d961af4251877129362c8c56893b108fe1ff488a49a9894e12a4322868112fb13445884975894a3e14251816f117e25543c784e312ea13442d5865f292a2c424bac4a51f0a128c7c0816f117e25543c785a512ea12b457c497589a22c1caa38b1092df1e3c4b784d113b925beaa3868113b64714256865f13ad255625284a312aa3e047c284e51f11255625284a312aa13b4279913892ab1294251914309d2456245fc4a509465752453c86b13e9224e23791a28f1f129c25486990d36191238cc4a30e31) (q (ReplayFast.packedGroup 6 0x20c1338ea71d52401c8958141062d099e0738715046226740338619021600cc01182a3051e0a6c07a84e3003a0054251847d12be099c05582f11c7a38ec7fc831721550bc60e582f107b2241c91283390dd2507c124803d0596453219cd15105b64612178c37306ea41140f0907484cf4ef45684231821600cc01182a3051e0a6c15080f501ce439484590b92216440c0338231117a1e349579109092a11fc3f7910710420dd456a8573152108c6251803300460a84876829b211603d4881807b04960b0c7de81471c7d042e019802305460a3c14d82a101ce128c3fc87f3021643b4872908b2172441c884803d00ce08ea085c0230fe61fe401982a3051e0a6c15080f501ce128c085871500ce099c13488cb244a08c484d911522a21b94a0b42318066008c150828f0546138c3f980e701ea0a6c3fc810b0e2a08c4033826911964894251826709321b8c16d8e3d1c763fe484990ad215e05043c983a3062e39ec85542db859601ea134c6cb0d8a186413582f304d24abc3c5929c84d31b2c362878b2315099e8a690a9230e44a48c2803d047708ec957423181ce03d4019802305420a6c14782a30ff2042c38a84a3133a232c912823128264532118c0e701ea00cc01182a105360a3c15187f902161c544ce88cb244a128c2c082310dca0b2c124815927fa4452118c0e701ea00cc01182a105360a3c15186c50ff21fcc0858715133a233c4ac86cb212642b485783a321561e4c3e8883b0f0d05661658a588217430484090d521b20b2c1ba8a6f0a7e2a72053c1470155008e01184a3094a12c407a80e70066138c0ac84e7201a042c0a3814b0dce029c13382eb14dd042e36586c50946042c3c38581229d056601180e7202e05642c0917c82b303d48bd8023202e128c8a584a50962039c01984e30d961b143c3878b05e6042c08a81471fbe05643738037059a14e48698715113d056614582870502449c88090a702b201ec46088ed08f60cc2085c5ab0b5e197c36b4023803a00cc0a08023021a039c00a84e3003a00cc0a080ab004613440858b11043711bcac840f58066138c3a982310436051c2ad80f484370e1c10d85570a561d4c118803309c6007425384a30952008c2cf864504d20b6c1788dc122fa3f8c150829b051e441485585592036042c34285ae85b709a4253821b0aae12a43a9823100660e1c2cf864501ce1b2c3628027003a028c0a0833922fa0b6c3c3917f0d161a1c0e29071291e17dc5234339843600cc0a581410146045413484a70aae12a43a98231070e167c322852b01ce1b2c3628027003a128c14d828f05460ce436986a91fc63edc7e190a105b61e1c9358fe70d0e071c1d186ad15551b4e36586c5004e007487290b9220a428416d878724d6442434381c707461ac455546a9815e1b2c3628027003a128c2ac908121561c54452878703fa07fc34381c520a5156601a82c9124a2284462927300f61aa444f90c686734034802901b1f3e3fe480090a1279e0bcc7624269870e039c01984a304d205040a5833905360a3c2c0900d200a3e7c7fc9001279e019c99f43398672039a134c4a70436155c2548753046200cc1c3859f0c8a156413446ad9fce17dc7d5455989c615642d7459f8d961af440b840f0842000c785877305420b9a2acc0e70066007401186370d0a042c2ac859f05420ce22cfc0e71f7a401408c896e8ab3008c00e8685021618dc07385591f3e048c4b745598c6e039c095896e84d300cc251914b1f9a0a8413490ec870f086c2ab80e70066138c25284a30e5a139c4668719070e1b9c251801d004616bc342810b201a04644f243878aae039c27387190066138c36586c5004e00742518387229e1e1c178868b0d0e028c0e2906914a22c440cb8a1a870f128c1348141070d09a609589e48437086c13443878b02403219cc581202d09a63a9823109c603d635e80f504d108c601984a5094612c415080088437128c01980e70296086c19c86cb0d7a1dc43ba8141088e0e1c1738ff921360ad42738231214e42c4963828f090229d417d9080870f00cc05180e7004e0054251829b049e06141c384e7014d0e1e7ef81f9207d0ce6845829b0dcd086e36586bd0eea00cc0a58771088e091417384130ea600cc0a580090d961af43b887750282028c40b80e709c6129c2548231258e16a499086610c8a1a042688a13158e086c52342318ea600cc0a580090d961af43b8881709c61e3c2d440e78066129425191390462432c145828705020a3c88d90f3213e456c2789159067200cc252823121960a1c8798281213e0a3c8ad84a3227213c48ac80e7118223e43758edd1db6138c1c3915d059629bc1758269094a3b7476d86cb0d8a129c254852b0ab24d3c322915f05e21e1a1c3c4e3094a00cc11890cb050e43cc147915b094644e4278915913ca3b7476d82690ab604ac7e842698b621e3ca7240e7894a128c89c86eb007a005401194510bba09a47e882c301cd0ce608a81471fa211ec16486ad28a108c625284a322720ce4019823122b213c48ad82a105460e1c05184a5223643cc23d8a1b03b62b4481a949b0ff21bf49a09198870f129401984a3227208c48ac84f122b60a8c88d82a121e61af436284e30672427c365801d002a1b3c05581cb0ef2459423e89e515a2167c9678b468463129425191390672) (ReplayFast.packedGroup 6 0x1dfc43d47898c8218dc317863d102515e62b295b281f335644828059012a04d407c84f10006207431b8819172653bc2bd8db90252392207cc135120a02542788327103a2064a238b9301f236e418c815481f3206490b8ee90af204a46e1810329dd02561938003055101660018e350dbe016416182c91b12025472c87891a9613dc01880f88f1339640018e350dbe00fc474889d1b7e04e49744095812a0a2c6a54095800638d409a944711f101660018e350dbe01646a584f7026a00c407c944711f2396202cc421064e103c001878905ce18dc20b803f012a3b2c1458e590aea3adc037805901560794474855080b3045409c80591b7d0256970828b01291876055923925ad025672c80031c6a1b7c1938421082e0bcc18d946d1d6e187404a4789864e207421084171032241c6a58c3b0c3a04dc44f872128da1e24145831a913f485c76580031c6a0c9c21084171cb20c7417e80591696227c6df81391b11241e27b8c3a8a6724142998ec311d2000c71a8ec705961084193840f05d230ea299c62f0c82158c193890500063c3c371890b0e0224942998907214a17c401e95b6920f14cc00184f1120e38f2299c00308420c9c20782e91c823bec16585331885249600a862f0c82158c0018421064e103c174881d10361c0c36a89251c823bec165853314cd249611f870b11d239842998adc92171fec79049078dc600f41658b90920b1ffc79048f9a42e3ada476c2cd1af1233e63c87811a3504a60948c6e919b000c72482cb1e69231601e91ff244a0a443d5824c9183051c6d548bf9252487a452c04100d6078405548a18832102c1c7489f859224b2449c01501ae4b923e8d0211eb607347b047af802a1be4ad8408b802a022c002478f80224c1a29ac5350f1e3f5c2998fcc8f1f14dc29c91428a6b45b47f0853522991e1623581af07ba506a3bcc1032b31066e33b88110b6a192434b8961134e252441f819b0bf11cc64d38d488e330ad419f83208e2b11bca4b47118d1215ea37ec68310991bce31786370d451b9e21d81fa8daf0d2c76b46d390e253a2367c68b0d951af623086bc87b70f6c92146cb90ce4952033c8592a71005603380151636089c50d46c590e215ca35ec3db28351ace1d98424825f110409740678e62019a358c46323f51ab622e878101e63722354c0031c7917c600190a505963a2219ec4210679128e21e84a28b8f097c157459f8dba00f48f9457b8206224a2b0cefd24391566433897e867b000c1744023867a008a2abc10327e509a613480ec8a7f23849f744b189a2160a254c4730645129e3e18a7885e34fcc17880ec894b0b240fd44a387b64222199c43d06651266239959088fb11141c943d987fa07c21ebc42f2a1d0e1e21a91cb12cd0ce605281f086670d641ed8392862f1194aa442f182061e2a16dd24f0d2d09a63f98aba823b09a47a8811d1f4509a609381191eb1099e43e94ee846308c409381311f7d08c67bc812b1e9d042e08c811d1e9d03d67ab81271f41020e2d3930a802b005457487410105029e34086108107005457480a701061294251851515a2279411780a91435029e25284a300ce169c287408387f61af4367887501061a1423286a10922198432e843d01cd020e04180a681cf1f1c40540a790ea1a9400a8ae90b4e2792041c21314a1019e00a8ae880af1ac487940338d02184a013c46528bd008e231928a803b14ac25b401581ce128c019801d00ae0a3c04190c700ce0a8c011829b0b8e0a842f884a5014e03d4a148ad1004e1fbc8a992af24c60052013c4a322a24f1c1ba8a9c802b009c00a84a30746500c1eb836506e6072c0c2903281eb128c3fc87f322a2454c1ba92af0746498c1e940a7894600cc073801d00ae0a8c01182a108f617c2041c4a301ce007401980570546008c14d85c7054217c414784a509ca00f48678067014e45b407a847d2852020c3fc9173047645c207ac28f219e0a8438a80670d961b1456880f500f60ccc53788bd22de3c8c3c689c30f1103d636586bd05860b243ba87731fae158443884411d3a20d455987ef074645ca053c0e7003a00cc2518057051e139486780670546008c14d85c7054217c416582db117a1e34957917308f61d4c3f980a680474454272911e803b039c01984e3094603d4011829b051e0a8c118801d222a3a9c75490c12252424c16d815900ce22f4803878d0282186418b912a803b08c4085803300460a8c14d82a1003a42c423e8268803b039c17880670462042c0198023051e03d427184a3003a45548c48f211e3a0b6c0ac88bd203a1e340a08619062e463200ec231021600cc01182a305360a8407a847d003a0b2c053cad11b8a29ba00ec23108fa039c178806704ce00cc01180f509c6007400a84a3229a1fbc8c392af0746232c467922512124f3c1eb8fe10396029a178c231021600cc011828f21ba11f415182a104d3125456842678462042c019802305460a3c14d80f50946099c86390c12102435486c93b70dc60dd417888c30af6262435987ae84cf08c4085803300460a8c14782a101ea039c03387150672232c133826886730a8c14d84a3244a0bc41c390b085e30ce417886e905960b6c124837522290e1e8549093277211f4591883315a10bc68a6940f2251099e07387150462267403386190066008c151828f09c6))) (q (ReplayFast.packedGroup 6 0x16c150807280cb0194754407d994e30843ae8c9a80e73c2c790805b000e01cc144807d0ff2359a03ecd41000634fc6a3881d1036103c20b841d0f4e0dd41c880590fe635a202cc0150f920e8c1e08a8f00b101ce0018e3d1e16016c7908007051201cc03e87f31e361fcc78b841d082e0f04001840f07223aa473283750746322203ecf0b0ff23c82039cf0b1e42001c039816f011250c43fc80310c8218dc317863d1d523c5c76e8813283e01740ef80d280e73c2c39f881b0e36207445f405b9e16016c40d8007103a005496f805880b73c2c0038f210006103c20e805b0ff20e4202dcf21000e3c2c02d87f300d601f40398e8d08f63aa2039c417081e123440c8c950c6e107431e88c70c22324478d87cf190e0a3c75c405b902e3c84003807d082e103c24686370c5e206420e863d04161fcc1e1861510ee1a7c042805b192a321c64887cf1e35016e650863d0ff218bc2f180030842103c40c8e8d00e6025417480f900b60cbc0a38b7681f3306460d8c23183e3c0460e4095903a205c376877080e7000c40e8421081e205c2d2803b00e61bb42ad82e70ee501ce00184210c82103c20b862f05d215ac4e9807316ba0cbc6064085a86203e444a805b184101f63fc80031d5238f4032c3751e2d016e00183971c5e36041678e9480b31cec9b5403980d602ac0a5834d04b1001e02c805b00720c9c0018905000e01fc154400780b600e400389051e42019400187fb0fea077404a8129010a369c73b807d1ca102160a881dd064e108420b831d00061c1c3978973022e48940428e2a822f1c1c2108327081e000c173806f03ba05444b98971244a1e349c79303026a0e5c08b81e328a249cc6cf80010c31078e11b80031c92393417e87450f26296c4b5413588420c9c207800305ce207440b87890ee6502c35b83991b6104a603783ff1181045e0018e211c8a0794a2888c11b35019601c805b064e001c7908065022e1fec0ee8d5909aa394c0018045025238e472e872f12e625c4912878d28a24e3c6c68dc3028e155496a412989aa011472983270006190431b862f0c7a38f4732872f12e625c4912878d28a214846ef881305e601a409a40a1800638f416580a0822f03e426a40a19bd21352032c03900b6001c4828f210ff61fd40ee8f1b012a18f431b86110006045c4b98971244a1e340328e391cba51449c793031b1a370c70a8147007e01a40f280aa80cb49e43c6832700ca39946ef8e1b028207949a54085a8a235f202dc28b1ab2485c0428f210fea18dc20b855100ee0edc02d84170c6e154431e83ff0c222f2491d81d91be1016e20b86370aa20edc2a5823329de00e409883cb10320fd41ff8f1300b6040c094405b96e22e545bd8ec9166900e67468f21000e1aa4107848b0ff61fd412b803900b60a746ac405b8e16000c207805b09de00c427a8f1b1dba3afc0a88f13014226ec13593031b960bcc70d814300e20d3c91892ca8143205c465878d244a25c49398bc5058602847874039802a1c2c31b841710321ccc4b9897112f248943c6930f04da152c2a894ef00e20a746b380391a72056c0f188c91a9e05441cc8d650d8e1dfc0948d4b009e2d8a136c05b006209b4a1085dd05e6045491e4257850a3992107c7fb03b901664828f0a800f3c8400380591d19077600186df0db6393208bd3af0e661c1c73b40598c6e18bc40b881909160962003c81d102e0c9c02c80f903ba001a03ed4510e164d7a003c05900fa001c08b820f008a18dc20b92390156468c00a8045064e03e440e8641103618dc20b862f1032040c09c80fb0ad20e5c10584c914c630f460881bd0d6e569c3c08c270f2230e43f587cf1e85083e00394ee822f001c03e8637082e01ac2a84007920a016403e86a9064e03e42108637082e001c036806f00d601a408b820f0636023c12b82fb063217c416585771dc90c665a580f117c1095e12b8dce800f3c8402c800700f9095e6e384eb1b85045e7348e5d09d63982003c00707f618bc31b869f008a0ffc05584170c7a1fd41f48611022e06741058760822f18bc31b869f008a190420b81170ad21d8409c91a2822f18bc31e93d8800f0a2c73286a90516011419380f90842105c08b831b274e001c18c8c17119a0b2c12b43198c8218dc317863d05f656f2003c3270be23c0c0038dc6822f0c9c210841728da0c7408b81358c6e105c09c861c822f19043178569072e310c60b82fd1e6a3c0c29b8d9e80fb0c9c02c80f9120a000c2bc8319067a01f48528e41120e34fa03ec327000604d403e82a90e6a25cc91285dd0062354c08b8d4e826b3bec7928d5d1dc204d437284ed09690c6619380f9103a205c0ee8327000617c437b81350632391479294471dc90c661938003059638e42ba88cd0aee36c4154881d10321c8c18c87908def000c69f82cb1ac115e648285788be317c477f457980060c9c299d21705510e5e001839711da39121cbc2cb0592366a19ec32701f2207440b81dd8dee1dca07cc0030842103c1739347067901664828f0b00b23bda00ec5c500390166299832700061084320840f0c5e205c02c84f101f20e5c5728579113a077400a803f083a18f409c80b3204a02aa44ec06903b90e5e78986a90e0a13c431b8417072e1e2447e854a8eff00f4912824d23fe0a4411a849b102e206446287a919f6) (q (ReplayFast.packedGroup 6 0xfec503459f8a1a560c2d84059847e42ec11e908d0d9a004c00d86d10486142405583f921ce125450387f9221a0dd43f98059230d138e36686bf0ee504de00491d5087a0bc40098021022a038c36686bf0ee604dc0958115047e08f41188fb11f723f642d685af0a56138c28685091fd63f3c385859e9253004c00d802101c60012492c4650882475247ec6cd0d8e1afc3688b468bdb089c1128ac885e30bc450b85ed05e2233435f86d111fa1f1c0098025031621d41fd849510160a84485c90b1efa076c7ae490b83be07648164907920e074c0ec9022920f3d740e68f648fa340843e881d51ec923f646682f129561a1447e8a1713c20864526490583be074c83348fda932233247cc5a7259d23b636686bf048208f472b877105dd1406994850105cd23a611f801b004a090c0e28dfd038d23364668225159914fe434853e919b0bc450b478b8d9a1b1c3c5453f80360094342853e8f1721443c5884c91232b344488b1e9183197ca7542f1918208a417848c9865e29b2460cacd07fe0bc42f686bf0da221d4a9188c10542202c3e38121021523061ff887505e207c4464887d0217084c52640f5821603d2178c9e107fe0bc4460834d15992326009802511910bc62f682f1163d183e1ff860e919319740c642f1842a27841788a4d29b25284466886915322abc5428b2511920f3421786918d2249ea466d4d902422a645578b0306a60f3473842f18d9a1b1c42b889105e22932464c327118b0ffc460c0a325bd22fe32e953a917b29b4a9c8af4913f21a4254489d87d21d04403478b88e21e2a448c85b164917b62f68891107f084450b47338b421a722f6c66110de21f441f953b11221ccc1f59567113a227c23485ec913f2b5c36686c700360084538879102261e0407b9008913b0854448473390de1984a4a887d2a760ffc39948918cc221bc43e8a4c907f29341e5883f0bd91cce36380130036009436881c90fd607b4758818c8bdb21bc00980250d4a27242f685a70b4a1ccc0c6860e907f0f2c4378013003600942038ef5031a20b40f681f10392535c05185ed842a084c4e741b7836e17b2418c51d285920b643794ec89ff13fc30848138d0e3cba3efc013004a090c11e8391071e1f0c0c347d98b421a923d7ca5f02e227ca3cbc5df0ad51e260548d9c8f07101c1df477f813a094415247618b2e2e4a3a3c60b16ad1d16346945b179d039600b800d01c90b5e23286851b6e073c1c181f3102e110445d88732736124416b86b28e6b129c9138d6e8e6719743dd886f10620e5ca4294a88aeb005c00685748e63203c329890e8e5b11bc99047238cea1664268858a8e13114c2278ccd0aae317a383c2db1a911bde2378103040d1b96194927a8dbf21bc35045758d0a09b407f8208802b03ec00a456f902215bc2ba890f135620fa36dc2b50636474c3d782e68dab1a0c436846710a11a8e2f395bf0bc51a4639889188c3b1a149908015041518663a993808c1f028c0f845f18d061984428812910a517762d386a48af30b6417184248ab7507c3c988bd13161f4a2a8c6830221148641a86290c6221448ea81fe89ab02cc0238014896b10f4aa941298e3e48043a38128892f1f7c416448b80ea488220dc81908e6471a1e9c68127750ede32f85a50d450e5e982949e867b06a40d98892863b1bec41c43198e9202dc2944015802a1a42167c0151c090a4600a9382813f005404f428b802a49da142c0151cb506f600a81bc84db0054696426b802a125a12cc0150f05095e00a8e78849700545b1420f802a2d0a0ffc0150835079600a95b083c700543ec41dd802a22420c7c015241d05be00a951482a300549b94135802a4ac2094c015031d045e00a86d48053005401440f9a43e1b0429440d38d0e1f7442640a18e0e1e5a04ac5b500cb194c9bc405b808a131a01cc34110ed00d63988998800f034c04a803900b6001c00186410c6e18bc31e8e3d1d521b7c0508edd25e625cc91292671be24f4c78b8065283e092401880351ab2204c14393471d1a0b2c78740d3812a00e402d80071d7e485c0018e3d0dbe206c40b8edd144a4bcc1b2806512e647fc9128291130201ec2e287c70dea3c3c3ae8cf68143485c01c4095800e016c01c80950f4e000c36d8e3d00ca485c76e870926be3b74275872d0c1e000c71e82490142034a04acea91e2e025490b84d481a70a1c7464095802a000c71e86df047e207440d86fb27a61b546f88703278500e602d872d000e000c01c82aa8113154ca42403980b61cb4003800300720a9a039d4910c2500e602d80071e4201cc3548089000610742078819102e18bc31b8039071e3aa47328df124ce0dcc45e88c30f1a242404a83a30fda3c6a04ace650e163aa420b841d265e4e4c76e806126fa372c1e0813f07aa0f4c1178b6c81131aa4001881d0c8218dc20b862f102e107431e83bf1d52399470d83a1209a232c8ff922524ce37c49e98ebf007a01ec1618e311e1e092c8478813281a082ca778bf109aa07fc03792b51b9501ce03986a8810b25ec82640398082078401c407380b6001c79080730e5a18dc3178817103218f47548e6500ca1c2c403937d1dba289475f8045007207842f38df12a22499c787922512e62f12039c00700b601cc037872d2756201a039c0071d5201947328edd1c360754932405b9e16) (ReplayFast.packedGroup 6 0x2af415984390eba4be4a9c47df8fbe0bc24b7c64d29c6259a085c9e1021608a4566410b93c208ac58b810b10ea0c5c178496b809a17a241cc667107125661568043054d255690b82ac8ba719540bb85d2925b1cfc73a46278cae14743134929816e152492941c7802200340e349258692541a47ec1f502de4dda476c16903f515e6001857888371a2c20d4317887a0c5a474c3cf1d911c163828bc48c7f18cc31f41b787d606da2a7c43f1cbd0f6e23083da892f19fc961420f8826083a18cc869092d08fe2a78318824b08fc09248cd8ece2a02464c503275122f622a8d7a86030c141804263846e098a458cdb716990e9e40883a690cb19d4694483f8cee4b123d7c43b1cfd1e4633a8d248f1710e453246d188ba37e231fc63f147d1b3634592e284bb1bb412e420f8842083a35fc8631de917c6233886b06450056991801527e5140643285f08483111c3b794e0847b10fc36686bf048208f428046c787ea0bc2321c5a725750f5e1168b1685ef0bdc1eb85ed86e2167a2d8c3531b5d167e46284e2804b009451944e389c617b450142f790e20f5c17b8a4d293a20fa1ebc9e106e20efe11588fc86e3153417842f783e6205c492424390b22102009c59f042a293423b88cd07ee090c11480130d021b1c11e95910362565c203846f268207bc17b87ed0c2e1854315837125750bde009868108ee1b3435f86a50d42050432f89e913ce23b43a3877110b60bdc1a7910e8487004c34088690fba1e2a10ec86906450096112821513d9004e00982151499004e00986c710d203b436693ed004308a44f04013964a004c1e58b1f042a08a452689e110b611dc466842d294200844d58d491509008632d8243047a22ac4cd882715821e9c3a98395072205a422181fb018222f400dc5a51181004e58f8013042a006ca6c8a4c803711dc466801307ee08541148b2508a6216c010801b13c1008632d842d0482090c11e844307220e3c3d38169104e0f5c4d1832711125314173401b90b6114c21684770036120c10e94a11499006e48c89a7155e2104586401388ee2334363823f0036009436882430c861fac1ef87df080e0efc0e28477119a1f7c22186cd0d8e004c0108225045216c450f89b70c3252843c88a0901d627dc3c080d11f8d190e23b88cd07ea009400d8477119a190c0e387df080e089410a89ed0ce71a141054643847e0f7c47483c48c331a14a8b45b1844a27ca2cfc225142d138e2f6822d14290bfe18282ff216d04b611f824108de04b2252c67110890bde56688c913c10876542813794da0ca45664005848608f40028407043a0fc41c89219026d08c64d3890d05ee211210ec00508c22abc10e8231000a118c233844b164a2a141788a6d15320d4c21a880f0d9a1b1c35f86d1056624544d28b47090f193442c935a843b0014232821d14990b263c080f72339087617882c9142e1b3436386bf0da208745a342c9a9d221c458f423184622c7c164800508ce121c25284e329d2087450f44e3894a121c164800509c653a4231821d13ed138e1648859094a19cc243864d000a1184232844b0036009427188432ab22a64a7481c30b3e08744ff459f886a08fc1a9859f217a0ea4831459f901e08fc11e82fd05ee421c82e8915032a26944f982cb1051138e25284870592138ca74821d13f5138e407800508c2138ca74822713fd138e4d5800508960d4c82c94e9043a27ca252c2c9101e0014231846108ce11942258a23145629545178a270ce221641a98781108a41644d5448794da2a640028467164a00142308aaf000a215c2318a8506a6203c225905907db26ac6a442c985e223f2118c2f10f4e0014231846108ce112c2038871237620d4333823114d62c745568a7f152a2c04579881106a60acc21888b1294908c63d38871002600840028407106a199c075802523760634231846108ce1194225823105922a8455a8a8b15fa2c2c2188353056652940688177115235c448642c98592085c51542c9902210c410b8a3b148228bc51394a506a60acc4584231800a119410b8a22800b0fec002840f091904de1f68a0680b3169c3bd40058482090c0028441084a18c430c8008800b001421e8231026e001424394e8800b29b409b82c900b21d4c35f80130482006c1218021084a124c31f86310c86001449480eb028e158c1f884a50ff6138c052937b0995138e11e84a5003607cc01283e50386285c27182cb1bc2073470144e39bce073470444a5802600940f38184826f0b2424a86cd0d8e1afc3688875168e12940518136894b08ac4f042c9a592129495e40598012475402c82c9094b121c96f42c9a9d210f4118c2f1046104b6081831a80b300248ea8059087a109c096848705e253a4118c6cd0d8e1afc3688b47026f089c50b412d8026008424a812d01c6215c4f38ac11346222432d89c113961b3435f823f048608f450387730ff208c409b83750fe6420c75c918707462732118d09521ce0b247e2412d892a1b3435f8013004a08f40968a0701461dcc3fc818522664254873902f0f5e0de416489fb1f8a0844113813914560e0c54a412d825a281a09bd10d216a0dcc252412d892a1b3435f87730ff2028c0098025030a410411e81db13f60dcc1bb90b480b300248ea801300420454071843d05e204dc27182311f7e04b487d80590b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128424e84f9137a20f42e8807f0322067c3e481690d7a0ff40f4489391262c3a4bdc58f259e273a35ec9cf045e28040bb86bd13f91f7e40787c9107915d63be87c912610a360c880ef05190b5e250849f102219dc489422f8aea08bc16b8ad9117e2b0a2bac2d7160a25ec96789831442163c32e84a1093a127c43a94ab2376548c43e866b1656295c407865b12a615d444387df0b0a2a34078834513d5260e4498b15295646ec33586851656295c407865b032e1e424bdc683295524c6250849d093e19d42c195930bf120f6250849d13390b5e16b89cf149e084c4e542d7939e0e0c34282d71022224c43a92cf2a4652ac43e858f02862bfc32f89d90cee25ec57742d7939e2044449883d15fe283c33b82111486073c16b819113061e4241ec81111260c8c24d84a1093a127c43a91bb293e1a9433586850b1e27345228a3913de294c32d89bd121e0664498893b129628c427c85830bf20f940eb883d225d27361098211293226e24e0c86f10f926f640886770f2125ee32c849b0942127c0648980912726f4340822f0646126c250849f13822734449881112f62ae455f859d019214f4499867b122525ee4bd89cc9127273411789d50be2224c109888d14ad275656c82230426281424c8a34939f08bc56749cd845e2b3c4e5d49913c5270e33088730d41270632386a1045e27044398659157d270632d865915f526f6340865f0d4226d61178875159d25ee1118213143222345274791894212744bd46cda7e651b4366453b826e00a426185e4845f08bc29d87910cbe2bda3c8c791257626d247ecc9713551e4629d85a515ed1ab600386448b33564c301422f8a762bdc4f1865f045e54ec5938599043e293a2ccc32315ce166424f8685236221f455888570d5a2a1c237872d2b2203bc5878791127a210229dc8fd10d214ea4cac4d924421adc00684c88a7714ec32e955711f914ee191865911fa14ac24d84a1093e2c1443489210d4a2c842c7880f137a2c3c33a899512a6244c49a89410a7526f647e889f136923f64da868511fa197429583230ef61a8442b85ab0b1e127424f94a1150e2c9c6a487810cf6534a47ec8fd1609261e40884a1093e261a47ec9b50d0a23f44ddc6610dbd265624d849d22aa459426384c5001a4ffa47ec9b50d0a26548d886510a560c8c24d8b2716422ac442d89bb15360fdc97b8229222a23f44f1847b161e43b4acb81b1027e07ba4ddc49b0942259c3d59288936f4bf430987e1073126d610a8a4e8a7714ec41085ce935311fc889499d8aea5162117ca19045e278a4cac2251431262e3be898590d203b247ec8110942127c33b94bb1081115e05281b125fa1fd40f743238646169c98583230b4e128424f84570d0a15ec35292bb164e2a1c42b86471022261a191c9e304520c8a22bc457149d0c8e191898511f9261e6a4867b2975260e32d8655161125ee2ba894b0bf522e64a085ce864723f422b858f0b420c8c45c493f90e6198443e48b9959e2bdc24d849d093e293c1c180ef0cb2032429e89331272161433a867b162a2234449c22314410c8e4498acf24ae1df42d0858f08ae127424f8323147a2bec1c1880f01de196c2c3893b0aea19d4578888d0446282a191d2570efa119c436858f08ae126c24e849f0cb2032429e89331272161c2c180ef0cea0e0c1918a44912753ec567445788ae224c4908b2688af224c437897b0cfe117c4498661103e127424f86a50b1e16842d389d501e2161449f88b90402525422b497b93061a944bd89858b4e278a4c1c86f112525ee08a852b0cfe204424e849f12f603c42c2893b0cb215d24c0d42b0a7925fe231956492fb128424e87cf0c051cce32f873291272c8410a88930b424b3c10a8ace9127224c47c8ace912719f4449897b95ee16544f149798cbe48424bac0a503d523f69678ace918b0e8486548938cb6203c250849f12a6221c24e849f0b0a03c44f148918f4e09f222bcafb15e2275422b8197043e2a9c5059567157d1f7e33e80f7093a127c49d85850f3f163c35246c78d1253c230ec43d254d17b607980f117d5167e28e85f488fb0d6423e4575893e1284487453f8cc61eec9ea85e31bc616ec3b1810a8a0301d426f44e3808e0dec0c3433b86761e6212ec73b049e465412e851305721edc08544d5835e56640f480fb01fe04da1ebc8690df90efe37a87490215001600288fc802b001400a4371800a135219ec0050ae90bde002833c8253001409442f1800a1872167c0050a010a460028892851700141674285800a0a4204fc005013d09b6002879e84d700141454259800a0a120dec0050379095e002826c84970014135423d800a09620ffc00504ad078e002824a83bb00140ff418f800a078a0b7c00503b905460028a7c826f00140c7412d800a05ba08bc00502a1042e002811680530014014406380c64cc2010c45d2359004e2d18156800b042c17b8013159a0fec0098021159a042c002843f092a12342328875077e277c10b89bc804b4d0495b83948043042c010812d118a0092096c10b025900860858021025b08f40024021821604b40098a71118a138c29f82f10c321b1c3ef8443112204dc4bc89748027042c23b802106e2004c2cf4371804211dc2f6810b82160d3456683d706e22b3400983d7159925e653080d1157925d65388a6115a6) (ReplayFast.packedGroup 6 0x3bd42dc86650f8a1eec20386a304150cae634832b185d149e2c98b82857f149c15f432f93a60cbc60b4135826a0b9a1bac3752055296e1fc82ac94af075c8374a558c524c7a450c24f11424722529c2b7017d294602280410bc91cf6968861286f7144428b804b0e79039698480e506f5293e522861486f70dec0e14a4d83e2091c28a4a47808a4d42522d4250c210cde35b83368f3b1e743d088069487522c1754a41849e28fe5b491c8947b0fec7d640e7a6ea039a51dd02921ca07448304a398c561db490986108df30bb437c82e6946b480c3f9871d248a185a1bec35302e20df2519cb8910be2e9a517ca2f10ba217c6914a31844e2f1a517ccef10b233b2078c0f101e62fa2516c5b90c2201e498c4a2b8cde14742c985849453185430881b5274d28168ec87e1140926de0d88689136d289e25f8514944b01149b14a23826e179a510c1f51bfd15a62b480d900510c0e1818b3702e22dd250fc5931731287686783a1223d286e90b90ce94330bb4175804d02691cf639e84cc942f2aeca368414942b1d34509c0bb0a512846155944f0a2906de99e9217036d283e1e68b7e9407164c5cb476d8c5650023b3c76d0ece042a2b4ca03005113f62d7856509fa15a2506c80107122022505c0031b491bbe229845d0ddd282639c873d0215281e2df8614940b16e412c87e909824efa501c13527952806676896719bd27fe90b946d23c927be0da89ee93fb104c6db813493f71a2423791a3041606ec0f149f987de2a0c3de86c50da60b749a04883842e08ac44149f78a36030405f49f38b72198c2f5488391062d224f7c1ab005127b66058859181127ae5d48859174d27a617382eb0dda522225dc45d0975279e5ef885917b9279603a802893c71e04a6848839da2278235ac8830d692786115822d1711277e1138b3893bb1c94438897c93b70064006818a93b3111c77a49d7a3de07724e5c9cb19c5275643180ed0e6e3a844e649cf90c647bc0768737139b1f5411e476b8ed61d9408549cb90ba346a4e3c4692a8926f639387ea937310f4ab2497b88ca5592392c7251a31254e32f86990b421ab23c5c06b03911c964a9878b12fa25ec392868507fa21d44c183172956153c32f8cff1942342ca9e8c488e4b1c944a9c95317451c964bd87250cbe260c4be49b581723cf4322499d887e0d1c76b472592fa25ec5d1872512a7084c602472590ea1e2c1fe92cf0876196c5d18dbd087e254c67f872503f605a48c985aa8e4b22bc46c8c790e4a31224c3c65f130721d443e497d974608a4671497b9a2e08ac5d14957830207b24a9c0c9018e3102131cd491a3501fe03f8262929b01fc4ab46b580fe1ad243dc07f10f5220603f88808f171e2c5eb4941887a3a923c5c22317451c9619582b30f15143e287872515c124c6697927f1e660d8a497c46710d6552248bc2b301ee1b42449c66113812246237872d0416069c0f1455988ce156241ec86b29d11af648b89c68d1f03bcac644bb8f02164ca6842cf888e0b3a250c71f266a15ca24fc4bb2b35127633182910986415224dc72511210c86077959680ff01fc11589e300fe08b4347864f093a1af41908ad90936261c539449b8942127c03f95a5129619c4113822d140a1bdc388877903222b144be8aa28643127435e807f044e1a3c3278321164221c42ae94b51442261c4fc4321893a1af403f82270d1e193c1908a21130e27e437b8711032226f4508432187fa0c8424d46d7887e1b5a24dc68f00fe193c5938987150d0c86232880f00fe193c250849f068a15ecaa981030cd6102c4a98321110e1df4943858f09351af603f8217149d127603f8217149e01fc337822d042e1a3c32784a1093a127c9f980ef0d7a03b439b877d0fb6163444389531126224477846bd90d62b3a347c07f0d1e2c9c35e807f042e089c3478b27149e2164497468f80fe085c527885700fe08b410b8893103208ac11386950e6e11cc076932527e61f243be868f107a24c4562483d8efa1f2418b894107762532347d3250322215c39b87c900fe08b410b88930d1e20f24a6c1f30882157421289b913ea100a4a0c931162524be50c855d164120f641e8b0e92370d14a7448938be212a451a4891a412138442ac07508291fa63f087d7021511b623687e910a9204e0d88812907b196c40784a1093a127c4a647df8c6616f40c0879183c6468a35ec85d159d19e625c85a327aa159200ac4730029173e1ff91928aeb02cc0f58d43007e00a227cc2b30041126e24e849f0cde160a23ed5390652246a097c465025d0cce07f80fb00510c8e23781e3040d0b5e12b9324851b03fcac5422f90ee09ca0cfc3df08f901fe58c889300fe0a3433c82d70646067c0cb8a20833f273c03f828d05ae19e4191819f156e11840c8822f0caa26d41f18f632ace102459587df07850c8e1178655139e126c250849d0bf61e444a5880f12862cac44885ce85af19e41178655139e126c250849d29f61b543e485f9107a252c4078943042228742e8955102ee2a7a146c07f12f6273c16b897b139e08bc24e849f07060a340e742d794ae495c2ba86d480ff273c117849b0942204444986770caa0b5c4a0807f137a20f42e885cf03221f3c0b481770f4e073c5188333145901fe19181fd29de224c33b8811045e195410882d7128224bc4bd89cf0936)) (q (ReplayFast.packedGroup 6 0x448c68b85770f9e44749059134874f0acc194845310221e046a483a7135626bc48c889911c60e74372468f856620448d881c109aa0be4314866b1a2e343c42b8e4b0db2329217cd1b12b3219ac34742d199ce00d416882f91a410cfe37b8103034e06b409687a486770cfc137887906760f9c55542f9905e1fc41ff82f891cf11fc87442f986924fcc9928c3f132603fc07d81a715510b46690882f05a2347c627803518fe113c19482b3042a301c24c93f3264a30fc68b80ef01fe03ec12b8cc90cea025c28e8ac710ae1cdc076849b0efa239c2c7859105f21d0428b4ac788fa0f2c1e68ca5158b1dac0f84abf8fe62e1a168c2d11a4212843f846db8dee11bc08181a7035a1b6a555c10101fa2aa63bf802894bf1cd41fb80a52365275e3a085a88943218c22381f309410b4669082d1105f155c3f842d1989e31fc194886301a220ac6648215180e4fcc992873701da03bc0c887c90fb61df499a82d10ae63292415ce970fe3085460347a581460d0c0a6476b82f205fc014452d8c561d943b5882f13ae1e9201acbd9006a23845e78a910a5a1a043f889bb16724bd45ee8875292a52ac18b862b17a62ef4064851d0cf654f490e8bb7115252cc4d3893914be2ee23f8c89f17bd14b65e7852d06c22a42296caa90e4a21d459c8bd317ba19442da880f0fe22f7c33b8a91062e2ef421d80c90f5605dc90e88a9115a22cc4898945134a1754296882a8fe32aa45ee8bd3167221d423386830daa3a3c4978a91177a06240648383039e1eaca9e8177038e2edc95c843f1f521fc42484aa9927e2a469668b38927724ec2c44a618be616324ddc66110e65252470c03529322f622e4c5c903f5237e42b949482c30acc194958c815b36cca9c4035979e2f1c46f8bd9006a2afc34294a11772113c32c842d0a3a02b45ef88110f0219ec4dd8aab17ba35244d589af1156266c4878887152246d43a9816117ae0d243e280ef1b92163c6c3877b155207ea3e2d321041a4f5c20981bf03761f120b0c5b509622f4c02c8bca815b1a140f9881927e64c9423988690632227c07f82cf01da1cdca4f88e1177e2f5c5ee87db17a6058440780ad13162ef44788353079a1eba4c5c6752aed00d601a8953978e237e1148b38806b2f6455f8ac5103e52845e78bc71772298446f8bdf155600d44a948dfa9422ee42278bcf0cae2edc40f880f0d0a4fcc23980ef0a3a262c4a9885728de214c3ee877d293e2f5c9778bd30cea237c2da890e93174fcc077844f176e266446e898b25dd2b165ee8661176e2f3c342892117be2044437854d292a527c5de8bd717a619dc36c4ac381d6053a55fcabf176129865308bc68ccb19fc15987810cc92afe10a8bc6874b0e9424b44b18cea14742c884b08db352942da86d886c31a14a55418f88d209bc1f4818f06c12af632e85e68bfb1cc42fe4ab19562136255cc33f23a52ade1a18798956b487c1cc92aa9563122c5584ab3978605dc5dd4ab18e42485c18f45118a321c6c2884aaf90d25472556c7dd07ad2aae5ef8bc710b62f72554c5c917a5273e42e8cd88943273c23980ed0e6e4c942508be5077634ba419c0ed0e6e1c7c3458441102e11940f98d8b0a42275c4e79335057234bc4198f3724fd17f64a585fc954f10f4a6b4aa583321f3c8e041758f5605d2551c33315392a863e1880a86570cac7754a9f8d1611cc5d993f28d9f21aca4d46b38d1611cc6db932527e607cc40c84410d9e259420186b28a43110c40c88630f7a15cc8f787650a412a2615d8a88883310642058392833f1ef40cf4545953e31ea13fc6711535079660b95391901008e081843f249a151401191e323c2079413f8dcc953f46ec63a4a9d841206740a64a9b8c962a662c98706952b21c4725471997be21745e346db867e1c64096844723c61b6a013c227150a29fc344857b004d2a4e1138bb095232f748d48bc6951f314c42e8c2e951b2e2442e8ba895172f9c3ae8c08951311a49534a8781fa04040144a83895a54124f3cbfb10ba302a013c9d30be2009a35ec75d0d79009e0138227179d199607b8020804f009c249c2271771009e1138bdf13a629fc013846513ce11041138a8310ae1a5418b866509262a145de818917a60d2c09d814302ee4f147d24a839506274a542c22b167129fe1138a7e93cf089c4f38a7f17be2a0e0138a8181de12ea53fc217176129f6438949a94f3215ca4d4a75aa721d7406886bc94e7320c42c8c8094e31174408926e929b10fc1a594da924f249c4a64a6f8f02302a17fcc092a722f9a17dc2fb05fe400c17e8ffe92a72edca9c8bdc90cf0d348cc473d8e7a184217dd0fd21a20bec80a47e790ce1f9a293c59b0a4d19e642b89528c4f198c33c425d87ea0972197c80f0c4d0cae1958115065d1d862cd876086fb10cc1be4a1f8b36287a505c38b1415275e43189d694db110ca8f461d88c2187241bca2f106d24be21e892e86770ad419d463f8c7a18fa45ec473117915be33d856e8a43218c290430190220c021cbc65d072d29ae07780208e13113c229845117d91136226870894cf02fc0144a658b263362531c2b7057214a24b5d22712d519263258649179929861948bb694bf11743c088470b061f24a8d4a5d82e6323a4e9c22d14611b9621586e488fb10bc23e47c5825a0bb2332c6890cc916de2db807e8ccb) (q (ReplayFast.packedGroup 6 0x841138bbc95032a04acb493190d6477a3d1c02104562dda19ac7a306c50ae621f868b1d1e497443583350d1611cc40c81f315960ae44984a31804221661168c928db732a442c8ca68043008436d8ad314612bb624d899715752b863b5952e9463008436d847913c11b6e010822d125e28c2010c22d15c2008456f8cef0db6215c1ad959d03d22ae46718cdf139626b4442819b15cb1f3c65949cb908232ca36dc1e902221e0436d8a650cce463236dc35b1572193cace8ae51396337c3c08707139e1b6c65949cbab3a272c3834ae5ab3a1c1c333c667145d066e32785b5033615be2b785f880432b844f080210ae308ac5d44021933a08ac232955b10ae475c193888d13ba15741fb8ae50c9e19b45ab8ba7173a0acc2da87811a9200844d589b10e62251c2b8869695d308ac5c44a1d943a41ba573c5970d2d2b966b7829323652b5e29386968ccf199c56b4ae38ad618cc5994ae1845a2b741138bc715bf119443342c18c820b0256ec22b13bd1afe43186670d7d100e2248402893b03fc07d8d27026e12741994ad388e61a2c5694ad99906210462f4ad790ae392c5174ad58132055a569d3f3264a36dc568c0fb0ed6095c04b952e959b217c5ee4abf844e2f7a15bc2b7279505f62de817d26f52ae61fb80a323650d6e1ad817f06b606c404b81ea94b700fc974491f8f9e2104a4989f09233199c7254627808e01040a6453b8dee040c05192870f4a069c14885a90e82293440343c3a9b610241f08465035e14ec1e1461f814610a490a80ff035a4f72201c1f3103211cc076873727e6100c992442987f2296c152873f0c3d0db632d880f0862034421495391332268c486888906d914ee051949b07c21fcc55f853b14b515b61a9845520b215b22b3c45b29bd14ee1f380a311ba07c41de8050889f198c29d44298eba0344714953885f30d3417c43d1a66a1adc8f542f985f2339a1c3c4b9070e497a17ccca501c20be468f43878a46159c718862685f30d241a187f1123e0c9c1c383cd07a2313c63f8bd919920acc61f82f91a410e1e627880f085231fc227927b056608941c38919121a2f64687835309aa332248fcca501c220dc42b832706920d0c3f8932501da1cdc6c581910efa1f245a08c4f18fe3324159891f1202238c6954aab802200340e44aa584b22272531c14327e5100e2018f7491c34a947c447e7809e13223dcc6c316fa1f1a3b7c00f15bd024604d809100511a3e0ad92a286032a94120d49303410386180824101c221c44fa8aaa85a3071c97d42418482339a13bca630c89090611280e18fce0b445ec8301239a1ee43d9844701be1dbc55c883b0222233408584d70ff21fec051834901c20ab41208277056e1a3c180834904820adc22380df0ede2ae4aed42d18602238456882d08fcf1f9c566830117b633ac568c34b0da51f9e5668301103e33a426b87e705a12b3e1a5909086b7565c1ad8332959b0c0456684d710c63482566c47705a10e9622f881105661e0407b8899074a0c42552c677154907a6acc81af051a0f740f4478388620acc32b435f88121e0a0b3c35f02f6059a564c6750db12b1e158831a86030c0453e8ce6955708446034a0ba34e35224dbca711355237605191b6917b0fac9a1489b869a536a351c5b90d45063e0c7810a9057168c53d47d5869a43a2368c66715290c065058d03060208546038103044a1bdc5ec8691835a069c190c2910f490c06627842b1416340c63f89b705661b4466487d5042a301c5558d2118fe113c33387810cf60c846528d770d220c046a4432190220d4c41f889b0642345a3eacaab1416340c6278c7f136e1b446648215180e1a2c0f986671056113c2158499264a069c45e89190906215c35fc73701da1f545f286bf1b3122f66648c7f136e237447d8863117920ae1e68a7719491b466278c7f056626dc2158215180e20ac69086d1155708945ec46d18f022044235844f2b3206bc07783eb11361b441a89480955307bc427c4e1100d11b6361846c8d7f218c75086bf0f763a64204840724a21d8c0ee810b109e1c5c4004a6b82f604dc14893ca941711dc295822505a126de1948c4e92d3068449e84b091fb26dcacb48e78a3a1e042c646578f0220fa0f4c0fb01461dac0f444d581460f9c26a42d185a2340a1cfc3490efd0c064d7802111c60c04184437ba36256643358a6a85a3339c168883b06f620dc01a8215073e347c603865704361de419f8d17199238dc47e8840873f0854168883b06f621dc41b8035180e31fc1cf8c7f10760d24088878122220ffc44bc47b226d0e7e68f8657085e114c40887771c6e313c8d4847d05660ca44cc82f9121a269c664839f108241f40d88d1686f70dec673482f81aa04b44f7808d03dd1b6e28e858d902216d4a5d81a0874f114c4b4437b85a220ec01a837b074e1b6c3f843a7806a0b441bd834301460ffc10a8c0703e6086c23781030f4a4a1c2d487410b9e3a4c1578047272e03ac28a80b51416225a1bdc0a308a620ec1d3834918fe085460381110f020ffc41780ef01fe03ec135837b0902239a1bdc7810cf614740518d491b9226bc2c78591110e055c67a858d099e0dea417c14d01b60354347c25703dd0e9e051883b042a10b46038c7f189e0ca406883ff0d1e33241d3847f02221e047e390e926b204ec0a495972012) (ReplayFast.packedGroup 6 0x1a5a1eec021043632421ecccef07ba067c1ec88110cda1a4453287068d23318c36c8c0e87bb067c1ec88110cda1bdc3bc8191123e32b436c8c2487b319b401087790dc2321a121c0a30dee040c1a281a7029a51741ec419b8c9e067c0cd822b045a090c61f83dd0eea2dd45c28b7f086e15741a98b9f101e30fc5bf93f301de21aca7480ed064e3aac3be8f4b16cd0f760cd822b048608b424c8ba3264a069c0cf83dd096715742da83ed02ee01945d343ed833e2dda1eecba30b6a2dbc0bb80651716275424343c394e20fb2121c22b03362e740cd83c3033e08ac1168b8907ba163c4468ba30b6a11945d38243035e23643a98ac1133e25145bb87ab0ba50f76115888d1746067c115866d16ee25bc5d343c989661f3449343c3833615744f042638aba1c920cdc19b04c60dee435949c84c7066c2ae83dd0792098c6898691188e0acc3c0837b064e0f0a348cd13111a1a44010426387ba0f24010888d04c61c0e0d788dc84c705dc381866f0f22331462489b704c51e460bb85b500ca1b8466547039a46025468d4691988e33043c18d0a87bb0f2463b855d079200840bb888d18f200842da806519010f2605186f702060d140d681a704ff0a440a6419b84fe00840cd822d0792126466f822d02ee33b43d58967133e338c4a291c2879309fc0cd822d18d219bc0108cef08ba1e0442289ab133628020cdc27f045a0f7433780210d2256640e081af08d603bc6348cef102211743c08845135626b44d7888511c630bc159905906220d446718cdf04c2066c1e446918cde008463487032b22112c67787810d222112381ccef18d2166c348c9ab185e29c4659459b9396098a1eed3250932069c243427f8dee040c348419f8c9e067a04dc0dd0b46026c0a7419f833e09fc4e9419f86ca067c1ee802101461bdc0d683f70b3629cc562459b8d1a067c1ee8365088b008455c8103250e16a41fb80a303de07c41a18e930e8209c4157876b071a03f44278acc87bb09fc393423d845a2fea0cfc3f704fe0d94959802107ba067c11e93f3050a05fc1ca804313790f763e182650f21067e13f836525660084237959107ba067c36d897d04861c0c2cd8ba6833f0d9413f92b30042067c36d846f2b2225f443d84450ec21c0a222c4450f7a20e41fb8a7690f70d9413f92b30042067c36d846f2b2225f450f87038cda1c0c43d49f38a5230da46cc20b13e6285243dc22d25811b6e115822d171909fe1b2827f0eca12d41138a8504ff10f41b2827f23d20082121c81f0e4a15c4336822b17022e7436d82428eeb08ac5aa427f8d9610f444d86cb157224bc1b2953f04fe19b410b8c0b18061b845f8474b8872207c13c8c0113421d74a3f8a488da319c422c91dc8d97085c43d46c584562d6235ec6bd00cd187653988d902020a44a93802885ff09fc2f78a950c6218a436888710d8a1ef440b880510161cfc9b386cb09a61dd4364874b0c3a1faa13cc2ff1801067e1fb8445102e067c1ac827915121daa569c0711c592a260fb8a88847b1edc11e4acd8a2a145ca278555100526f6082810715890f761ac81af07ba09e4acc81050ed607b201cc2af055600e44de4a979986210468a479188de34cc31c879094ef02a43a081ef109e2d42539c2bb01fa149406b80be922b4a3c93444b587e212d211ec7c1047915ce4318572847b245411e80ec946313b48ad4a199f2a3d942fb8f84942b081c10592e91a6127ce698804b14a926f64de8808922b1f043db87ed1229066e3e4819a91074e5c441831e922b08f455d48838636478c8f08721041d136e26d8e3090bf01e4576480385764f2a3b2c02114fd1aee35d86b70fd5192e3a587728a4304b450c43ef959a2f1a13fc27f0042085c60242d5916a159a13fc7650a42008440182170a56009c1f7843d10f60b541a5885f091a215c233827e85ab220c295802707de21ec21e85f117ce0b54225886685ab27b432582b301a210dc17f8c091346203c44488ed05a9220e53e887a85ab54e421c875d05a9217e42f888284ff09fc60548d982aa054c04682909007085c401485f86961252401c7650a420084401887b18021b442f889ed0be229bc33789f31816117425289b1128e217ca778c030b2e496242fc3ef069a217a43dc22b1691217e19c85a3014a004c0aa884d86e207ba401c02115251e8e33885970e0d0b564cc89a1121a23641a88c5d05a91cf6901873c874b35244d589af1362238c45b83a48f2b2fec42f8c088ecb0084393c22d0daf085c5fd46bfa57e201a296cbfb06522f9a290c0210a41004e05280128a43085c5f544798f7a218c53b85210ae647bc31484110eca14b40ee88030e2e2132078c0f116c1008611680210d7e1b5c62b81e906b631a423c855d14e62ae463c866d19062b6462f86db18ed1c0e16d88408daf008436b46e190821b6e3e789ad110a066a36bc22b16d51afe01084928c3f4c940d3868b08e636dc9f9881903e621ac92e83fd0aba49541358a150cd236a2010c0210f461b3c51844878d1607cc35f4021804232a40108a3115a6187c3d186d7090d187e2ae86da890f2b4c518855d1a9226ac4cd89b30f021174408888d0f4604440108a971842329c65082b3086e121c56089150dc21e543ab834d01460f0c30f8429191a1c0c39d92030e4e1f3c43d9167232225c426893e895a7)))) (q (q (ReplayFast.packedGroup 6 0x1a340d3819d03c6468c04f86331c6616bc3b090a506820f741b991210596438a1eed0390596409a04fc34109b5003e007800d0302130c04f826b0b5e00fc82b43d987b20c8c0bd85bd26f50f6623781a7033a078c9bd863323450f0e0c084c30bd10e1e99293f301f6095c04b84730d1636dc1c3419b83364c949f980fb04ae025c239868b1b6e01941c3c3ff04d5066e0cd83c3070e1c0c65f8a7518510f0e03281e5070e066c1ec83dd00420f0c62484590ce233fca9c8999134e233c42243c3989a34041e18c7c87bb0f6411684d487b3066c1ec80210c9a0f7442089ab133611641a9866d093a54e454c8c16893b066c4078021086a0e1c44c8c710566310a1eec19b070e341c53a8c5287b312cc116839b00ca079434683dd19dd0796acb80ff01f604dc0d8897508f9066e0cd80650e0608b466591bb1965066e032819b03ca08b428891bb097630b20f2c19b07b219c40f2845900ca08b426a849d14e226ac42187c91cd634648dd8ce2893b171428f888d2b2216e423e8457093a31aa28fc54518cd13561cd868d0e220f7467144bbab2216e423e8457093b101c77a41e580ca067c0108711194646ec1168c9083370e1c33681e507b21274327822d0336193c336846513922a64622449d83ca1154179802106a60f6442089ab102241621ecc22d19de11941ec41e5893a210411684b31356266c1c38c6908ca27240f28690896712cc1a98841135a23fc3e7845900ca19b423786f70206028c0c881ad075e0ec41e5826104d60aec1a1831a89670e6c2f7819f0d1a00841ee8858893b17bc24e84b30e063182259c77919991276032849d190a46ec1168c6c893b0e6c34683dd045a33ba1eec6f7035a028c081846f068a0ff476b888302aa0534205853b20fe55c21ecc9c91a450e1e03284d5070e0f6466283dd00ca0f24010838707b2346c22e88cf094a26ac5388c4887bb01941ec8387079231e21ecc47d0b460f721c3c4b3093a019426a83d90976019440f84d50a3e32e41c3822d07fa32ca28fc64d0f4512ee03283c909aa0f640108435093a12cc32688411356266c53891b510521e9c3a9882b0f4630ea259c065079213541ec8021086a2b6432689ab1362266c4a391b510521e9c3a9882b0cda2b9c637449d80ca1354666806509aa0f6424e83c90042314c22a83530cda10d4326880f056641644868963133246d441487a70ea620ac5738cf8893b01941e48c8287bb5644acb841109390f6603283d907ba0f2401084b3045a12ec6a489ab0a2229c4663888d19691446625888d186112ee68d888d19dd12ce03283c907b20f7401084b3199621044d58a7118a112ce1ec8d22870f02942d18387013e07bc06b825687bb0f2464043d980ca46ec1ec83dd08fa08b4671447d8b7223f21eec065079200841ee847d0c9e33343d18cb888fb08b461782b30862195c67743dd80ca0f241168c6887b31eec052882b0972168c28887690a7d0f262bd86f714e618cc0d681a7089d0c361e6847c84870444195834f10ee44443c08b6a833730cc54c8c2a823f21ac186406784c625f2032c11f00ca1dd40cd80e90d1a08ac1168b9714062e14068855d0b5a1ddc3a38fd880cb0194992819127e603bc24c811f0336193c115822d174612cc33682391705019608f80650eea066c1158b9701a22e843278a030a3a090c5cf80670eba5232121c065023e08ac116855d1709019608f822b0336193c121888d174619b4032855d143e0fb45d4896f10221b643624065911a2e8c2da819f16e605dc032855d1735090e116822b033e1b6c5a78b6f170619c4a5288ab12c62b5a08fc19b023e4fcc992849901f6095c04b8243045a1a3430f8cde87870acc22a836c8487047c99293f301f6095c04b84990336193c346822d0486187c67142438aae4c949f980fb04ae025c0c880ef093219b411c8c3f264a1a3430f802102ee16d40328191195a30ac6318cdb06a6115443187370f9227c44a58f1f20b108e62c9851d0d2e258449c89490b12356c4f8411f8336047c116823904860f0c4468d0a8787335466e9597043603bc25d8c64848733844468d0c847308b408f819b0c9e344c67e8239048619b42c9870718ed090e33680a302061de41a281550b1e1a5c4b089a71082330211cc66d0b261c1c34b8c6512c21de44d38b2c823f066c327819f045a047c446866f04720f0c1e483d90486157468c953d153630521ecc88d19fd0f264468c4d1a0254f42ae8d1c8787067c1218020847319bc1e183d907ba14bc2c9881102ee16d4219859718e211746a489ab135a22ac4a195a50472221490e85d30ba2147c2b787a90f5a00dc1e4452f902205dc2da806508ca1a5c4b08963122622ac4a1921d0ba214bc3838691939231ca1eec3c302ee16d4032866f07ba258c34b85931a0d0f7623288ab07ba52944e48c5487bb157468443d98146040c1a28155029a163c060869723fa48721e1c5b50cde11940cf802101461bdc0818779068a06440aa858f0d2e258c1e1891f2b4a147464543c3833e308c64e895d139232aa08fc3d919de19c4348811f2b3207040778cd70976319a08fc19f07ba0f0c08f8c2d1502303a08fc6ef0ce2529445488b3134e210c25287c90ce2204408f870d0b664bf21e1ccad18560f0c6314691833e0f7410d8cd7185a52942c988ab12c6) (q (ReplayFast.packedGroup 6 0x344c0bb8ca880a7085c0298349001d014e0078053067e08f2029c451047a003c0f9806727e64c9424c8473187e0d9425080fb01fe069c12b812d012e055c2c7822d0cde116c029828488b719bc992825710be06449f980ef0d1a16a422d864f19b2338c11c8cde88b704dc13584bf2832289a228c00f08a2037c009822d18d233bc32787a319a1114611e809f045a1c0c532864f0cde31a434b8961134e166c67744318dde31b422a8cb68853164c6004243803e090a20ac58f0b26055c06f8c0087bb1e04634400b84ae002a069c7dd1452034a121c3f30ed629b2118c45d102208c20aec3f708f1014e0c084c30786014c121815d0af10f662ae86b286f71b2c93e41758ca605d219ac745006909a622882688623192401a42c1887e2b3a15bc3650ec905960b2833484eb036415b419b8c5228e204fc1b10339019e19f8020801f003c10b819a801f085c00786cb00ce0dec04f806704ea003c0cf83d91812302c1608beb056611741b68c01069a028c1ee842908160674307826100ee29ac0778a6f14160c42160c00f18160f6413a8067033e118c1a283b507fa028c4b682c104d609bc53980fd2b422fc413c877d0da10fb68f0825e87bb0ed4a4e834d07f2028c44d8429033a183c03b818102f6072490a8a350d6e171a1ecc067237609d610b819b04ea003c3654087810e4a84166888e810f42a404391028777431c8a5904d20d10dd642681f085830d34214427580ce0dd413a868d033e0ff41a680a3033a183c0d5818d008e01340ab89d7055d09d610b83bb08620dd4160864f00ce003c1a680a3033a06ac0da82910cde055c2c7869712c6266c13a43bb842e027a1dac3fd2aa50dd61608217001e067c5f78c09180a300c04ac17701290d8e0ad81c8858329f4033428b814607aa142cced12de337a13ac19f1812209c60187ab17dd09a622f845b18d9098e0f7820582b606320ffc34310f218720cec0a32451066e0078be682cf06a40b3416f8a5a2faa04fc00f033e2fba033c00f0e4d01960c681f525d5003e007849d27e6066c04f8e0f00424c9403380650aba223461f819f0d1a16b450f877701d20ff443591771fba24b48928747024e097c7c590a5033a0ed204fc00f023e1272033c00f00ce01940cd868d03e6206434584731b6e4c940d382050b7618ec1fe886b023e24b40b78b331e4d019e032800f1026003c0cd806504c6019c04f858f0ec212e428782690fde49b453d409f80ce098c032819b001e027c55d858f08e61d841e88b8f15b5027e55d847303fe027c3b042439a6e4832033c243001e019c0cf82630892066c9928473103207cc1dd8c128487003c033849b04c6067c224819b001e11cc345881900ca1a34992866303e606b40d383bb040a3864212863b057604dc12b84c30bd21fbc7188f270ac600fc75a406784c6066c007806700ca067c346828515761124239881903e60f441a7832b0d860a2c160841504863ccc707836325d20fac1e28f2704ea148c55242c1835e399a145c425058248147934285801e2aec03281ff07860a12131c00f05160192121ca170b5e43c487f85f720bd081633186450a4a113a007c19b001e08144468262840b08ac121819b040a08b4293420584860194007819b12fa1a240d893190f9216e430984cf040a19c4acb80ef2b22086c2258843135e221c2c5878114562d92102c22b0409090e032800f0336019c33181f30d1206c42dc86132632281440e85230c0908160cd8ba883c70d4c1e6840080731d74676400f8456003c24e846513921ddc0cd8a1f0d1a16b407487471fb22e640688b56801f00e40f183e3035e08ac32780650cda066c346800f03de0c8c05487610ae21c1c5b54039845600e40cd8b8083c700e40cd822d04562de423581af0db6019434683eb001e0c8c195834f04861eec1ee415d9d060574906409f8972198c53487df0bc500e61cd819b00ca067c346849d07fa003c01c809f2afa078c25c80a90e820aac901851483c7027c0cd849d08ca00e45c780210d1a01941fe800f0c9e198c0cf85af0ec212cc0f193dd03da4ba499641e387fa003cabe85af214a001c3df843308ca272412b81e3018207ec1b9911e83c7198c0f983d90aca08142eb409f8072066c24e8465171e1a3403283fd001e27241cd8663013e4f7410581ef25d218cc0348f27277e56ac44a84b90ee61d8436092151439027e01c8021033612742328b8f0d1a01941fe800f1392198c12b81e31dae103c04f84b90bc618cc5998a771e4d027e219864f0cc607cc0cf868d0b5e1d8481e90a50966027c10280b309fa0dd481d81f91fb5078e3468065033612741fe800f04ae119401c8b8f0042272433181e3097229dc57185e283c710cc232864f0736198c0f9819f0d1a001c2d78761207a45e424484b3013e08144da409fa34618cc9bd93bf02d213040fd80c107b100e63468065033612741fe800f08ca27241cd85ef033e0c8c0d3825703c60aec40191a3018218cc25d87b52afa0d04a7494b106361fe43be8261007208ac032832303220e6c33685ef03360fb41a9809f16b61f3c78844bb80ca193c0cd937b02d20d0476b842703f612ce45489a7108215c224ec19b13c10f763468b8f0416081c31992e9277e3c9c25c85530ec243e21eccf270c964f2a191c32302f607b204fc3d908de) (ReplayFast.packedGroup 6 0x1a1419e87030c1e028c1a4819d02b604b454e815701de163c4f143cb8cee52843428ca71936323462b865b0f0214744b4858d1932016464f42ad855a0cee10a8c0a855b0ab419d885b27c10cee1e5821517ce0cec1de42ad855a215c42d86a518123414640858f0cb2167a156c61b27c20f2c10a8be7055a0ef61da8bf0855b0fac10a8beb050a35244d589af1336221c8da84b10f4e53bc0528741113a0d240ce83bd05590f2e10a8bee876b078c1d9c19103390e7e6a489ab135e26c44878887116e0e7a1d8c65b01a254e43ae851d1342268c49a88890a86530c0fd439f8cee159c3c080f714c10d2e051892486470854601422f801e08ba190c8e1064245ac279914a864313dc59e431189a2459217fd37b0bd218cc2aa869e85b71a144484273801e09ca15cc00f189d0ade0078d1e845b36cc413422b801e3292113cc59108231b2110c00f180d081e42b879e840b16d40cf412f868e548a083c00f1749014e0078c7e804f003c6874023801e3482010cce7001f08b40108053001e009c113820700460812010c227001e2ee4103800f00a6089c0138023020e2f5c0e08021025e35244d58bbf14e22eda083c053020e081c1a58ecc840f003c53f4107801e274a010c021001e2afa029cadd001f041c0298027133a003a083c02705b61b2a082c46f040e082c08281070c6618a451141af87d606ba10bc841199506be0d78957064508163888bd6804300844e9822d0042014e013805315d10086435949b040a00844358eab25910816010802710d652cc00786a682bb0d041f0954329b5047e1fd89648043089c08f815d114e047c0ae802106ca0ae20aeca7f29ee047e08f8027001e08ac59c80230be22f5a08fc027001e29fa013c11f02ba009c10b885d0db5057608f885704420c4448c85730f7a274c0ae83f7040a35b40764221823e0ada10bc22b0642047e42b8311042e047c18b8a92823f088418889f90622215c4a0822106220fc408f82fe84430c4442b839f04420c5c4f64221804e0e7c11089ea873f24bc188c22b023e009c5bb411f84560c4408f802715190c46115831104560e7c013855d042e2d221cfc11f004e08ac4f5411f845608b408f43358192031c621411f823e0c860138b88856f009c1158a32823f009c42b85f1040a047c41983d8823f047c1158310823f009c42b820501da362c9f980ef0efa24c408f94e9084e10fc193822b056d0c4601389de856f2d5c5d38b8116d6203c1a98f4a840b009c365406788ca51da013ca79045a08140338205056e027c01342b7842e279a102c02710ae12a436b4027845a338c42b949b040a009c033c2270e31009e03382050e4e08b401383111925019e1028a2f00ce215c393822d0af618cc31482b719be1eec74c83c91a7a521a15bc067040a1c9c1168cef10221bdc0d381ad067e2a3c081866d0db20c844e7420580ce081403388571236019c2ab8726840b155c53f406794f2274c11680670e061c9a033c0670e4d06f6555820480cf32cc634869300ce19b442b81bd09ae12844ec8cd919de239c66f41bd80421a540338857185e31a42f7878319de1cdc07693f3264a0e1c3e4877d01de06440d38cdf1bda121c45494a519b1019e033822707dd019e0de868d106e19b442b8695042e08b43ca8c3f00ce1a2c39b80ed27e64c944c984731b6e1f243be80ef01f606440d38029056e32cc634835308aa0ebc1e5839e837b1a3441b8857037a085c3ca431186ca1a3422242ed956605c452e42b79202240c44389511bd506f60de802084734f44910807580ea05320dec3650805067e40787ab2809037e3128582812b14744c589331505009e3338c9280470b6c011819f1779008e0118557045a008c239868b103208e42f7802705b62f1c04a8bd30cc637cc458852310d62b2a011c22d047210d440f880f0cda009c16d809501be1bdc0c8810308de2f1c5ef8bd3068a008c5df835308b221043e783b11356098456388988047008c1a2857b0c6a18a437b8a73051a536c0dc81bd08160a44261871523da15aa06fc239045a044421a864d101e009c16d8bc717be2ee43c0845d1a9226ac455899b1582209c3a980df176e1e0c82c8bbf06de0dac1f281fb059a1f5206fc43f0696253406f82ed177e0ac441f423984720b6c53e8bdc84730b6c92d412f842e0ada013c217004e0d341da402785b6089c5d883b508520b6c1138027004212d45de402785b6089c0138557025e112a013c2db004e089c232868d082a15649f9932501de03ec07f8191062208e423281f3087e34bc1d9848c862319a4345881903e614a44f988b1083611b42e1423997ae089c19a866f0622116c228823888b7089c5e6896f17a108e611c8bd488a325bc4ae8bb488530b6c1138429076a2ec48dd82db044e155c225c023179e2f745ef93c50d7a2eda011c557004510a61da86cf082b0b6c20a8abf05b6089c327866f066a1c1a20ac2db09250ed616d89d2856f0adc0108baa85b7085c0078053069610fc1fe848d08260b6c06f82ed0ea6112c369883d076a3b5c6048ac11332269c14284a5181502360f681ef011a04da16dc053001e0d2c41e843f1dae0ed410b8285022210a40528c0b001e014c1a5843f1dae1054327883d0cde0ff4246844b076a0a1416d884488531a3421485a922dd0a165378bea847b))) (q (ReplayFast.packedGroup 6 0x1a946248477044a08a45db8b5700260cf42d383f7244230ec97b84d1062212b44d44479985211b45f38c490572215c434887510de314c6178c510cee210421789ab1156266c56082250452196c5db8b570026186455c8c43188e16d4398853111da183a236c46d042a30ba236c2b92932084c5ab4467844a30ba22dc223044a0ae45ab8437a93230ba200c875062d0f4609c8374820b09cc42b822d08021e9c0c8810486d3196c420822d13561e9c45588ed072905960b2842485a710dc46d82d284fb0d040658052849722ec3b1827d0dea21cc220824b0fd228f21a6c6b71c2d032e1a6834706820da40658c8107a224fc5f543d184262daa065d25716d6305c065821317d5032e21c881f16d6073c3428383032203bc063865b04462ee48d8888d18be1c941e881fb02d2116c49980cb130e31c222dcc830f9e24e44a488650b9e31ba1e8cc5f19061f3c45488af134e24e44a4893515b22194065885718de1f64638436986820d1c1a6846d1906119c436946f17ca1ae4a7d83d10d86320460b8b6b018e1544109845b06d252ac5f5807d0f8e31dc59987ab1fdd11b61a0883b0221116e1a0834708da197c22d446d982e1d74638445baa76320a22ad04920f60744898445395163002228c41d00060e3a225c3cf06a61eac8d241a586a605c40d2425b81b6096a1ecc2210797085401043bd829622921dac50d16a508ae0348139016604dc6d540ed8a160114265400187461e4c2ad87d30002264446992ae80fb08ac03e8ca70cc20f2c4e08bee80fb03b4649822b00fa2ef4a4c822316ed03b603e8225177901f62258b7700fa08a4649407d87b20ed464f83cb17de0ef4649888d194216d4115838308ca112c5bb8653103e203c34286a10d4a197c2c78c9b019211440768ca90cee559421f807d10611146077877d0cea1474a348eec877b112c1de43b587962fbc11583b50241112e11583cb17de1a142258c9f076a527a225c6530896324c217822b07962fbca6c8c8d2942315c22a880f00261264acb8ca901de186433d885b0f02326c6a4851d13563724455899b121e361c2e491b48897526411543cb842a324c11582130795003e0078ee685f3003c17c40e1801e038201ac00f006911160078e368857003c4304429801e345a20dc00f17b110560078d028807003c66443ef801e33d21e5d49916ed0ed61da83ca87b3003c43a8ca48797003c65283bd10ea324a1dec22916ed0ed60078ca50cba0ed45f7864308fa52640098c92876b003c6528875042a324a1c3c00f006a0db6112821117f50d2e67b8cd110b633e219dc0b302723b7a197c34915a9037e33a8847135a26bc442888701be17e2186c68112f10ab6376923e84ff1984437869c84f3206c40e810a83ff21a40ff823d88e251ba0ffc9cd2ae9078e20393ea833f003c771417b8e8216aa0b7c00f19ce004e00780ad01c2347c00780ad0fe2003c0b780ad1a2e003c652800f187e33241e683530026340c0cf86750b6a1ebc445832e8027003c61f8cc906a619d499281a703221a2c2398db705f20a440098cf509a205ec0cfc3871a1d05ee2da87af210a23c20b7c00f015a038468f800f085e05bc05680e102f6345c65288371a42343c32d87ab045a1c0c664416f801e02b40708d1f001e02b417c816e82f7003c05687f082df05bc32d860f030205ec0ce80a3033e06b4199827e833f003c21680e10c1e028c0ce816902f606041998257029a030406a81fb11662694690800f10b638dc560416f801e1fc2056c0952a76197c0b7861b012a05bca9d865d0c8e248410a851d015905be434953b0c62248418c8819294211cc992873701da2b2c0d387a10e9e10940f18448815b30246028c0317de19d42da8177033d025604a80ad0cc221bc44986a50d4216942d386330cd608f419d86a50b4a204410a8c051802300c36c8bee815b0254056842b1a4632a4407821518161c0ca50861926de33346418d0706a60ca415980d10eba4d92056c095015a3464650885b042a301438194a10c32331463c830d19fd02b610a8677102210ac05694a118122fbc42d816f03fe0ef20b7cc090cb60b0c60082792a7a14744d18c03122219742d983b0815b08540568c09194e32043c18703199502b6229881108560b0c42d82ad015a18645f5816f1a9226ac4d9899b20b224748da836b090502b642d834b17d631c438180ad18bd0d2e42d845305860ca4159874b06da0fba156cbef0e06186464680ad193507fe2d281fe812b0254624821503c63012102cf6d24424f4494b81ea83c7528419e87030c1e0d240ce83ff076a069c0c6877f1bde3be204ac0950c3208142d2834a812b078c449833b1022025211ec7bb290e3a6204ac893012a081610a8be6812b21bc35285a70b1e198444989d9088e48043a9821517fe300c60086590129078e15681e318a6341c6918ca90cb219d428e83cb10ae048411e82051a250f2e3818ccd06a60f347388d13076b1a1419e87030c1e0d240ce815b030204b455141e3a9421c0c33b83cb03c6215c42d887d024234146408ccb0c8e239c68841e3a9421c0c9b783ef076a078c1ec8c80876b1c0c1da8c2887df1c0c1da8cbe83c7196c33b881129421c0c9b7868507b2317c56c83cd06a6078c4d589af0a3a39c40c8890f110e31dc9eb85f30ef603bc2c7858487b3) (q (ReplayFast.packedGroup 6 0xe421e6c4eb1f190ebe27b8a30875708441128bf2874f0894668439f8286169c2a5437f87ba33ba1bec62b27ed006ea88801a86b71e4c35a42d5a196436c2fb905a858b101c6af4277918e509400c800d03de07ac1fb818c84d331a45fd827719c5081e5fd867d002a147432c8ce318d233bc13482070be909de67782c9196509a600a8c6917f633bc67186590a3a20441cf420184d20802132c41f04ed08ae316904e83cb1db497f41758cbe3954a8b4137931622e200ac0cb19b2105409b801502db088c01a4137a9320312065c015044a00d200ac415019601f40b681750c360cf400a8d07264a2b449f94015882a032c03e813703ca34140b68cd910b6005432d81750c3652846388cbf085a0d6c67f822d074e1e9c193832901460fcc1328c4303de095c06a8a40802b1054065807d026e0794682880f02da05d430d833d197e3364216847f14be0d6c0ce860f19fa33fc0ad816902fe1dac2da8333002a4c8468384130cee11e442041e5882a032c2a6807c82db032c0b6807c82eb03141148cd88197032c16080cb02ea3004115841529b232fc1e6835303ca116c67e88fd112618ac68288df1ce108ae11580cb058308a4062422b819611dc1b2801282eb032c23b855e8197105466c80cb197e53640ba8c00819710541158c01127e341432d880f086611941a984152a4652641b09565018a33f421f81770f56310c06381fb115222b445988f5134a0dfc82582c51e32032a115c41502eb526410980c482db105421e816d018a084c4bd8c0082db526420a413786ca1054a6c8c010c36084c16a95512a7e10f48cb8f630582341c638832710ae1994621412f81c20ada083c86f1de903160628ba7020e21bc08380c5174e1984097887d1691031608380c5171204dc42d8ba927ce041c09b88570d4a041c0978b49018a2e2409b885b1752215c5cc889f17461a14a4f8b9d0b6a4fcc077847310a61df42c786750a3a1cc449d4137818a2e24083812f16921a140b682251672536409b83ff02ea2ea443484732a764fcc42888530d4a197c3ed82330b561d040548a111b6e48220bac0c51712089459c83ff02da2e8c09b8b9d0b6a041c0978b4929b22e0432d842f103e19dc11688410f5626ac4d6807d13361cc44428ac102ea2e643a38531049e0da20bac107025e2d243428979295e2e4a09bc0c51712089459c812f16920ffc09b81ad29f104de0628b89044a2ce41ff8107025e2d24a6c8b8102da2e8c342846d175221044d5899b15821d4c3bd865d03e605d49eb820b03de07b420b80a9026e16ac11580bb0f2d05d60628b89044a2ce4083812f169253645c0816d17461a142368ba9108226b444288ff0f9e19dc32e81911d8201f42f592ed0b662e4c268860282db05b403e8107025e2d2444f8ba9018a2e241128b3907ee564410d959708222dac077867b1a9205844d58b57133646d43d389be82db04bc5a481c1170203145c483cd06a605b47388b9c82db041c0628b89025e2d24342949f0ef616e41128b3925fa06c423e87ed0d8e13ec9d240cf85b61cb404e89bc818b129403e84a1167204bc5a48107103e1a1443a8361173a03145c094d7038210fc5d18b5702da4f8c30540c5894a01f4083812f16920d845ce87ab10ea128459c81710876196c0e78191103e0f3c225835306fa23c447b88fb126e22240ba921d174612a4a4a8ba90cbe11645cc8747075e0eac3aa87590a72033c06294b30f9617542db8b6a894b04bc5a48401020d12860978b49020e119425089b900f912860978b4908ca041c43a956506c221f421f8b9d0cbe2d5ca9e8b98825f084459c810709420b54252812f174e12cc32f865d17322e74a9e91f916ad04be0978ba304222ce408384a1088212d44bf8b6a896b128408394fb1752084459c9567096912ce252812f1746084459c810709420ff4a9d8ba9096610fc2a78f6316d612d61648b808967084459c8107094254ec5d484b32a460c9c5ab8917019512ce083821116721284a9183fd094a04bc5d187c90f9e20245c084611ec612c62048289078112962508875020d04be08384a10d02557c250810704222ce44dd8ba705aa19745ce865f173254f40978b56894307f494142d580fa07f494184a1020e21d421e83f105aa12442318b6b125e2ea455392cf03de129434094950c561db430987e10a061372252c4a517010b560838875087a1284aad8f632aa2118c5c08ba916d60b54252c2c917450b5608388750942556c208952307e210f416a81f105260e3a16ac10710ea1284aad8463036a15345d3865b08762dac0c881fd02d21dac25281fb05aa22a2252c10710ea5254316955b08c6104c06086aa8943084459c449d8f864e7224dc49b004221c415b449b90ea21bc67642d782824fca06fc7cf01bd02061fa880880bb0174040416fa7e603ec16b849902fe05ba148c1030f4a4a1c14885a88927172c7bb40ad83ca1cd405644879eee43cc277910089070cf49f980ad01f605045704479935622ac4d88655122227dc0fd40598d0a0162236c869293d116e2d386430d4a18ac22b431188da2f9c18882b929b2116c5db4311857211b45f38685189211e4350949f0cc2197c6238c51188616d41888c2f29320c5c5ab807d01921eac90e88ad128a174a188c2b908da2f9c34284790d42197c621949f188e) (ReplayFast.packedGroup 6 0xf943f28195949e20220bcce1d1e2905c6a77800b259e0584a7484650d0a0e7cab4826682df539c005416190ea002a056c0ad19a10576a4c800a826716e49c3412f917e002a065c089001502b623b80ad074e2f2a056d4ef0582002c23b80ad19f2227c241930a815b53bc160800b08ee1a14a8b80ad19e6032c328889319ee10bc19e857b18de20ec0978d491356266ca9c882912ce30ec307875300fa0d240bc84430a4104be23b834a820b0a549d940ff8c564f22066c9070069031e31a86a0818708445fb408990de1eec74c83972952022435240bda5fe002a04dc133018902361be800a80ff1a7c00540678d02002a029d4a10015009e2d3834480470a3c18f4021817a1092007c68901fe35fa005c00b0836003c1088220801f00840118273001e03144fa82b88047008c4358020801f008c010815d0806002c20d800f079e09cc39b80c50f9204bc0138557101e15b402940238042008c42b827329360312011c15d0806008c22c8811001e0084219846506a60d94005841b11d210a4344806700a635244d588f3113229c40d282b10572091421f836f041636dc06281bb025a0be417340678046003c005841b02ba100c47484290e220dbc06240218042002c1ee400f8016106c1f0800b083601f400780c504222b7c11040278016106c0ae8403032206540cc822100ce10a2007c36f00170ffc0058027018a003c046807f044102360b7860e80ff0f2c005c00b004e031417c892f001d009e007827310d6067a005c027033e031403f807d001e057404684730aae1a2c99293f3167603ec46b800a811b009c1ec407f804e00841b2800f002612641ec4027907a003e00780c500fe067c13e8023011a10a4007837b00fe014c237815d080603141398857108226ac4cd88ab08ee4ab4926848d00fa0ae42138353018e126c90e865b104e009c0fd8377020901fe00780c504e601fc15b8871033d01fe011808d0852003c1bd815d080603141398857108226ac40f822f00fe05742018ed71bb210fc0b8407f801e03141398857011a10a432d843b02ba100c01188411356266c41387a7103e08bc242848900fe481c15c407f9156116440882b3018e29c444c81fb149601f2007c023011a10a40ae8403001e01fc42b832d04fa0be418b809a80ff003c09780e1011a10a40ae8403004611644088841135622ac4cd807f00a654fc926807d08760ae41a989670cb62b048da8027113211141e482c7044207ec1bb85b080ff003c046842900460574201807f05721054232809b8592088203fc15d0806008c0468429108226bc47189ab133622ac007812f0cee116440882b30872196c56091b5113229c43ad87570f4e0d441ab835500fa10f41c98169030607ec01380c3059a03342da807f0e620c1c2be8308801f04bc0708023011a10a433b815d08061f3c22c8811004220dc2179525135626bc4d988e3123a026c029816105720acc19486e51132003c1ce41618136038441b887700420d24088800f112e444204dc09b067e0f6204dc0e1106e008c04684290cee057420187cf004254944d5899b025e2b04222821504421bdc04d81ad034e0a42046c16100a6023410d83d8811b008c0b08053035e086c110867f02ba100c22c953f04fa554c926832d081602344cc88b5134e21143be94b101de0c2a046c12f00fa038456091b512ce11143d3802714e60f0c4f7808c835f0584029821b06f505860b080ef2b2e03dc110416185e6058419381af065a003c0f4432d81c2215ca74883683d305840d780e105e6008c0888d49136222dc1968221111a07a2196c02306170ecc24b41e9804221dc44b41af818a0cb4010888d06f505860d78161111a08841bd81e910ae52720f4c0230cfe0bcc0ae84032ab213e44d789b10572238c45b83490616125c08883a121d105860d782f3004600840f4822f10ee20dc06281110cf605848888349057107a607083ec835f0bcc007417180fa29c415c415d835e106c1f081af06de031409781e900fa10d417c880f08360fac24a894d10d6057442b82b90046014c22e81710cb604440078d49135622ac4cd905903f62b048da82cd06d643a21b7c223083507a60d7841b07c2118443341af87d606bc42b8273018a07a417c849508d107a613980c5154e07a41ec41af835e0dbc062835907d60dec0cf8c3f0afe1e148cb802304c21f241938d8304f90dbe0f4822107b205745539197129a21ac02983270572199401141af80fa06bc0978435101e0be41f5865b08d2253441e815d0572008c0298111001e11746a489ab1156266c82c8ac1236a0dbc1b581fb059a43a2234c021002607041ec41af80fa031413983ed08ee21ac24d802306f606bc4ce82b8835f031c4e28053035e158401343ed833e03121f5c3eb08360f941f0c22500410f76112841a879b0f0401a43afa5b60ebc1e68f8487a3527c0c443c18312242a1a2c3dd014a0f440aa415d878205741a243c187c24f6a1a2c3e104de0f044068463068a1234926840b2a8a1fcc153895907d9102633080e087830f942349553081209bc1e044798e1e4e52236c1cd2061116e0b8807c88973f448ae853922710c7626292d906390006389800083af24ac3504103a0d6446c0eb8f84813729cc08186f70136095a20ac34923b50f7605285a702ad0d76221835d0f6e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c3f987f906b10c06659837f19be338c1808cee820f1a140f9866110de041c900883509a61ecc1df91b889070d24005882d0eee0f7c8c1447982ba0db21efc15d069200e6617803900290d661ef8359052a0a249a08eb888e741a40ea911488d31f943b641958c5218ac0ca41e984e607a2160c735075d068642f885515d903ce3c080f3034224f41604459806a002c32f845908d221d443e8a9088d3254c22cc00b29322f1c10a8bb1006a114630c800a888f151c2ef442b9eee0f2487643ada20243b41e190f286ef101c9a94375815234f41ff880903de1384526416b82d610ac4ad897686d30ffc157435d8d024dc2124cf931ece1ba412488c3244a26244b987b10d5e1e4c3978f950fee3e321a9d00d20220f0c80b42f584e625f2167d00d015a0f2480b88c720210aee7ef82539f9a0f0c7e8423183da4e749958abc845b02dc22341bb85760ad40714131a2fe0f0c8a9412180161a140988115064e1144195817b12fa048423993f3264a069c7078b33153e47240dd88bf031906ee08a813108a20cac005832702f625f409088bf0262002c3428451022a0c9c195817b12fa04842398b3329b2264c1ff81bb054e0bac8508984837704c4228800b064e0454195817b12fa04841ff81f1153e1a142398b3323920b3c129829b10d2039a0bdc68503e656440d895971c1e3ccc2038413082e05ec1f981bb031a07ac2ba929a837719742dc94f1037619120bdd591082e104cacb81b10d0a0d9c6ba81ef005210f405480bb2392102423e8064824308a40988451045a0fcc09088570016536424d881f025605ea116c2290016224c090885729b21144098839718d232cc676807d19de0d4c420880f0cb610ec33b87cf046226ac4d6822d1152226447f82f5075a0ddc1ba41218bde04c422881150656002c19394d911260ffc090887d0d4a093c1ae865f08b2398c6c7417b822a0cac1278cb319da33bc21d8368824321f432f86a5024253641ff84690d7605ec073446987fe21f432f86a508b305ec4044451aac2002a098c13100150dd609581fa82630b6c04e872d025604c41ff83751e990d2e114834a888f1524294444587fe00d221ec0b3256a27ec0864439861a002a21ac979001510ce35b84dc8863169c00543a9821e043403881ce80c7018c1d4933a885f4f44245815484b70d24221824f07e6090c01392f704b604d219cc7410671037e13980de8853419c88d85f722591056340865d0d4216e49ce85e50df61fec3f6832909fe1052213ca2d243d106e3419516882b13249e98a5106510b4e0b982d2882303443ae8540881318ac3b6949100650fb634086a50d42140c6a8435184260d445a2421384260fb2201d16122e20ecc8a843ef8cba3c12039c68106fa01cc0f240c78c5a031a00dc01b02e90fb61148bf4826b0d2409a40ad89ea02b21f5c4af01590f962ce80ac87c3164405643dd89e602b21edc4f101590f6627780ac879f13b405643cb89d602b21e4c4e901590f0e27380ac8767139405640858e160212132c42104c905d62d28174819f0fcc06742e182920b8212dc09704b50ebe23b8012865f036c19743a787fe1e221cfc13914b50e760308478848700641214397a6de10c21c9c40f08a103b637880ec800b0d24002438f8a9a002a1bdc0db105d0dbe006849e86d719dc2c6435786921f12136c27904d90d569e8937f058d0be637887e6843b02b4249924b090d02060058aaf155a21a404087dd2a8e525498581d70eda01e49118801105a1ee20cdc58b0c46161a040c081001503fe3e086be81a70be488f4083a63216e452240818d0e1f744348319113e0204506874101061a7407f80d30335020e3ee8869010228343a0808327ca16aa040c86927ca1f74434821d0822101c1fa8081071e0a6c1944083955a21a43ee949503ae020c8df876c86a308545c2434b84262fea19cc5a7014a07bc19c8267068b1464123884e867f1f5c50342d18d4a002a0e1c15b10ea1d040e181e107f639b45508d6283870b440e1851504ce168412341c390ea056c270807910120ff41f283f103860d840c442d190ea202c1fe83e507e20b42196c32d01890b460c482d10cba1a8a0ebc68103ad0cb608e831d84260a12185c21308a50b0639180ac84c7197c0054211a4e208941088b3e81c3098c05180e10582102418b86a10d0a29f42d28386838b01ac6ca935d0389098e22380e1020e098a166ca87063d098e18e80e105821694223830b0d0a0ca4166854d04c60f32194c1f1121600d218ec0e1063a54320afc15f02c60c2218ec0e1088e041c18e42cd869201341668626863b102407082c10b4e111c2d2831d06161a04056854d0ffa4c549108f6d040a0c8672380cc862f21bc070430b81c2102436f430983d6033211fc23f0a5202ec0a6430789020dfa0e9d07303a63e4209ac12d02690be652b8f8885cf0a140cb88ce8227007c00c8112859b0d2406d922d0edd0b261ba8156858f0c8428c80ac858355cc07042b98cc2002a15bc63b0b82294c01442b18006489ca1d85471c250a4604c808f0282051c533427389a202b2133c517075e02b2122c079132d08be98a80ac844312b405641e98c0218842ff41bb817627920b8c5b50a3a19d42fe40ad815a0fbca4c81711796088c06241af8fca128c404828907b5069632f887c833f) (ReplayFast.packedGroup 6 0x190431e862f0d4203742d38679082e05b401880a1072601041789261041621d40fe42f1800610743e1839082f3088c3a340a187ea05b2018cd5900161904211863d0c6e18bc3508679006a05b40bc8df106ca1aa40ef80311d520e2478b86e90ffe3c2c126922512e61fd40508f1a82f307646ac416d801605e432084230c7a18dc31786a10cf205b20bcc00b0c82108c31e86370c5e1a8433c803501ba169c178817912161fec6f885e7060505e60018421084618dc31788170c7a05e40c4938705de1d1c78742f1801618dc31786a110ea1904211863d0cf203742d384170a120e5c6f88e6d0082007c17881fc872f05a46ea830286ef002c00388570de50dd69119356845f14541174285920a0a1203ac72100df487c00d806f00e90d6e11a86e906b6507a1b7c01b02a90d7e7bb83cf21e50d667a4821180360114108434d836253c2142c34d1ec9086610c828484d309a4062431b9ec61254143835e859b0d2c06242b586560eb210ac74106e908460258156826f16d409b41fd842200d2078c1fd01ee08540784103856a27fc18d40d380360b3204ac103012a034c1e7834d83aa3df21a4c3c308e50d0e139915a867b09cc8794339a1da265487943198bb650fa17bd2910e090b4e2a3804f0bbe3d2214fc09d05b5080614f828f053623240a381410036440c043820085830c6400542b38b4a002a14fc8c9086209fa14ac01b02ad09fe8a6917b07864572134c3e50029087e10f8038844f43148a4839d2015085e20394c684034534854915d2032296486a41bd817602cc2b5414f9efa44541e4911a82930f248b24145a2a245841e48f9282770ddc35840638e26018a089d1431f120f248ac4107885643ca06ec8570d361ab2061c2250185035e416800a817f551c00540a586fe3e4204bc53500290256835906f079e3d9200dc01b017e11e2010c37f0222410a00dc4590042025400585a52a2e029452a801b01ae037455c80970292099c3a08f48814b002c2d2841b0d4a2ae404b801b16620b1c37683490ff20a543a9813b0182053c42b865f25fe05741fb838f03de4d045b491eb05120bdc19280a51356266c10a8ac119d902960ae81ef032202fc1a480a5116a159c10a8112814b05741cb81f102d207bc0c880bf069222a446a810701ee159c472800b02ba0d2419380a5042a10da083c113085a041a089d299044e044a052d2ef2af60dfa00dc00b0b4a2ae404b865f25fe02fc1a4801a812f002c2d2822b0cbe051405280970aca5444460414f8016197c2d292ff017e0d240de801b9182053c100876f00361d041c78517069a4e32100c00b0b4a053c539810115c106f600585a50d4a215ca8b866b083603040de842d017e0d0ca9882850e1205a46058ddb020d06f605f815d17f50526a9883f32a321daa089ccb119ca2fdc61683a518cd025600580210cbe16941a4822b012a029497f836f207a1d041339397074d025600585a50836197c97f80bf02ba0ebc04a80a306860a7c0f7819102260bdc134411382ba002c20d837f0b4a1a9442b95170cd602fc1a48327029e03bc0898201116e26c40a1d55919dd044e5f48be309f22ff204ac0a30016197c2d292ff04ce3db40ce4089845e4d8c044405182260632010c021012a002c01a83e706722374a9880a3117a0d0c7b6838f00a1041e0fd82150caa300a04ac00b00420c6401a8021020e028c005815d117a0252083c0a3117a0d0c00580bf02ba081a044d17b22ba0f647c740718ffe0b1a010c445001600d405f83490146008404485a7232607bc0ad8aab0392005c0388ac28113008401a80a3011202fc0f7832900f20d8a044c03501460ca40108343011201461a4877702ba041c088814900a22ae41d7837f2305041e1a48777001602fc45f810700a10086010803480a321fc0a54021801602fc1a4882d020e0d24005882d0eee3c340a185a7017e0d0c0ae808108ea028c0f781ab036a1a04028865d157209acaa385b908921cf409f82ab0f3a000c010864480a30ca443f80510297052c7c7405184ee480c27080510555052e8a683c922b9050e1a4800b105a1ddc05183290d0217bc1a193010d4a0df439e833910fe050c14a87f30ff205248c3916d029606f47b88f6900023e620dec3dd2299052e7bf83dd222d052605f8349020d050e194887f058d04fe91187f30c21022600580bf10de0e3c35285dd029602240f781bd0651041e1ef80d1842a114a05fc451001605741a480150cb204fc08384590146224c30783ff23ee4a540b4831101a207ec45488b3134e269405f86a52616215ca9c8d19042e348a05fc451002a19641a4815d0016041c22c8893252a183c0b480a307fe47dc18880d103f622bc49a88a9134e0cf409f86850b1e169c0a4814314c60d648d183af0582104c3b580bf0a36031c208853d10ae34641108a96820f114400a815d00a6002c342834904fe05240a18a6302224f5c10691a3082e0894617837f01a2120c083835884ff002c342877b077e09fc1128451002a034432c805302ba0c9c6348cdf07be0acc16943bf82ba0d24233413f801611ac99081432af204fa1acc34908a21ddc029811102ba0dfc1ef8fec827f002c342846b2642050c3bd813b027e114400a834903820c4406894d9006a082c1f483591f92077c7a94359806a0fa41e6890b0d1e)) (q (ReplayFast.packedGroup 6 0x41920bdc73f0e760a3c151829b00e202a4049809d04f205ec986911284f301c405480a304570c0413185aa82f709e403385ef024a1fcc1ba8a21005207dc00585bf02160afc4648001a132430c000913e80e301c411f817b0456108400a422782c2202210bc8c520d50216371808483cf32bc1d083a320ed06ae81a9033078640fa0bfd11507b6449a0bdc46b015214ac02d80a300e20f940bd82a1053605fc11081ab042e0bacac88edf016a0ba421f8350835702a403880a30a56016c074853482ff14ac0bf80c91f9505fe875833b0246402a0bdc0a90a56016c049817b274e0f2a0bdc0a90a56016c038817b067614d20bdc0a907ca14ac02d80a302f642940bf81ab242e0f2a0d5c52b22de14d4867901301d20e741618a3682ff45248a391450796485c17b822682f702a41f2852b00b60a04149831f05f631dc110900b21d604842f6413584c607dc8e84133802a1654062409b80ce07ec0994071847e01c405e845701360b1c16881e103ca1fb409a846702af07840f38067014601044fd8209004a3ccc0c64135817a08fc038845701360b1c03381e108d20cfc05182b904c61ddc318862f05260b8c16c8405084a04d4237817a826b02f4038823f08ae026c0fe834b08d60b1a04dc0bd0572098c168877700e21fcc0f281e1026a0b741728157013504d616887f303ca06ac03881e1011a4bf40fe823f026a517414a82cc826b0b443f981e5035601c404680670c2201e405e82b904c64bf43bb81fd02fe110c09a82cc88e70d2c235c0a3018901c603883ff1aea119e051846680e307ac0d88071047e02f4919821108cf07f4166445d8ffe0b42038c1f100e20b4222bc04f24651126051836907fe006c4aa4205840a0634033815f0c290da6051801b045e489c1b443238646337a01cc0d10071111688d911f0766445221dccdf044200521e5c43b228644e41e5914a887710ec8ac83c322d510ee1d983db22b50fbe85283b3213d037621b85b903c20fba005c0dd00150a7e14f800a87db0fb40054415882a002a204c409001510de9e6800a806700cc00543ef87de002a216cffb00150d761ae800a8857557400541a5834a002a0bdc17b0015096e12d800a87530ea400542318462002a0e1c1c3001507160e2800a88471274005407380e6002a210d3f100151076a85800a818f031c005441b8e66002a0ebc1d700150f461e8800a804f009c0054417927e002a0f2c1e500150d861b0800a88031004005417582ea002a208c985001508ae115800a87e7237c0054207840e002a125c24b0015033e067800a83ff07fc00542ff85fe002a1f3d517001508f611e800a85b70b6c00543dfaaea002a1ebc98300150f4e1eb800a877f1bf400543b79386002a1d8c8f900150e9e43e800a874b1b54005439787a6002a1c9c55100150e463ec800a87131cb40054383a74a002a0e7c1cf00150df6a55800a86d752a400543578706002a186d56500150c0e45d800a8603525400542f1a93e002a177d4d900150a36a91800a84b34f5c0054241a62e002a11fd30100150836106800a843f4aec00542198ef6002a0fed2cf001507ee32e800a83d31a0c00541b98d0a002a0ccc873001505ce437800a82e321a4005416d8d42002a092c69b001503ee34c800a81eb0f8400a40dfa1da02b47bb40a789a6038419b409f8e9208fa048c71b242e0e6418f40599272066a018c0a700150086018800b0042016404881252a8e0c5c676409182da00860058cef00a61a1466f837f004211648d88cb30122169c321897906fa1a94323801508ae14741b58ce28123037c010809f08b100860058cdf19de014c634811106fe024467180210b4e0c3497f86a5002a191c330885719da352421d8173135622ac4cd81fb105214dc8b740218042002a048c00b00a617bc180828d08d619cc99081b901f60ccc06f800b0bde169c04880f482db002c671805300b205b422c811106fe05c41398cb3051a48848af417199de1f3c0cc837f048207a20b6c00b00b233bc33b805318d2117434291b12a2e1dec65980150b1e1f3c1bf82730a3a530206fc00b19c6014c6348cef08ba1a140b684592362545c659801506fe0f8406f416d8016338c66f85b519de19dc029801b039605cc0b6828d08d604441bf92210ce64c841398191037203bc2fd90f5206e0ccc4a78d630d1e0dc402688871f0e44ec7e990a313a2066a0b6c0530601008666f817300a6186400a822102220dfc010887f229d0496005805318d233bc22e881f0d0a07cc32e93012a8e16e446f858f0b4a03741bf8015270e146c21d8dc9076203bc1ab8c2e806303fc6768081006103fe490800a81eb0844acd40a1aa76002a018c00b264a06443428ce310d222fc39b83b719be1f240b88014805f0864062400380620ffc00580310c6e108c320863d0c5e1a8406e86790142206c40e8a09000618bc31e80a9074e07bc07a85e3100e12f43f4802e81eb293439482588143002c01886370846190431e862f0d4203742d386790006207440d841d10ea282405081ef03e2056c0b6807909c2201c07a80ff024a0e9a07ac81b0006108420b8817031a479c3e3804705de1adc9049591246e031440b80f5043e114a0b6c1f103de056c1178a4d009e0e440c640a1801618dc21186410c7a18bc35080dd015200c600586370846) (q (ReplayFast.packedGroup 6 0x457c086914e811702240028007028e04f41598431045e022c7b6825902ba0e1a045c431000e051c11792170566057c22c801b0b72181c184804703160a1418483850551022615984310891012e159843100ba05b2004c36d08b10016218801b001600243a984310016001c0a382b3003605b4044822f000a4d64025400582c207cc159800500f206741c3408982da10c400581f503ee001c0a382b300361ffc3fc83290bc6011ca2e80eb049e144a025c08b0a6608ba005c00b02d9001ea1884310566515c00d8173029211644c786b9045a07ec0c0818502da215c025800707b2076476d85df2069012e218898f0df60acca2b9431003605cc0a48459028e012c04486b70d7208b40ab81850b8a489c7c98d591aaa3d9c16585df12163d741bc8248830b05740dc836c8303051c21882b32862006c0b99457131e1ae4116814908b204f47c68f09202e456c78581d9207e177c2c081e923c245f20b9c98f0d7208b435b9347244e515c90f899500ce02fc2dc800b081a107c174935882af44042558f7703f60f647458e8d067243cc0338605084d0526159843106d1045e8aa81491f2d045613980c28227032406240f58442431c17e914e81bf44047bb83d921e5034e195834f075900ce019911a819b037c88040a5814e0e6426c921f037e096204cd06b20d20f0c83840778eee0a6c15089e880bb026403b8173066e137402e8077011a28941e587f30062044a03bc173066e01dc194948501320b1c03287f309b250940f2409980ba16aa03bc05d0ffe16ac13382c702ae4b6202ec1730ea6215c00380f5024a07ac066809900ba01dc3ff83690112026e1f481c680ef05cca4180f50ea6006c00480fb0132027c00580cd03a601742e18857000e04940f581711e821ddc0b083290bb218fc1178077050625ac172824f01a606140a683af0666081a03bc32900360a9403b812d029a290404d8333022e2a1c1d782068137006c08381810f1e00d4029814f03be11ec052405d81ea1d4c00d8009013203340e98857000e05cc09281eb0eee0454161809b25b2087411787ff0ff20ca40a281c5039647dc0da837b04b605340c6876f00560944179814f08f60cc447588ef244a4c3ca0f909f00ba3d9a0e2c3290036061c1e680db04aa28fa04cc7530036002407a80cd03a605cc3bb81470146050403581c5040a026415b420581ea050406680a30ea6006c00481d3038a051c42b800702e604940f580fb0eee002c1ae82650e9236b43b8820d0df1074e07d801f02c6560400540cd81ea03ec06681410412028c01a816106d9033642b800702e603d409281eb02e23d0407d875300360024a41809f0016057c10285c3019a074c2ec86ed045d074e06687e7045e1fcc0e940cd851603320e9c16102e208bc3ff81ef006a074c4828a19119e014c061420590ae001c0b980f5024a07ac3a9801b0012026c30b92d90fe608ba0f5c7530036002419b84dd09b2487c04f809b001a01e4302832103de07ac1fb820481eb05cc00d8337156a084c07a83ca842708449b140f582e61ddc37687f30ffe1fe43b8832f0e861324032844505360a3c07a90a5228600f41094217a2d643e4809938f219d084e8b99171219e1c4c1ad411393ba09a408940b1a496131402d84c70d6e02c4133411384e64562032c11300ca3e041d98f848347006c282850102a9055e11f899506a904361e48f9081ef03dc80d40dd874e0b3205ed3d303e1024e13184c480cb044c1e783dd2271018e00084cf00ce098c21a816d004a215c2dc8a51086e0e5c00380dc804b018c0b080248067024c8934025817a000426780632a6e07b402080250c2e1fcc3f680330c76102442b800700ce028c03282cd04365644acb815708260d9c21e829323920ad205ec0a303620b32049c3c32229018e051822b05a100961ff804500b650ec0d18263017a151c033816d10ae001c049806301ba07b4131806700ca019c05180250599037603389ef0c1204d2031c04500c5024e02d807384c6019c038c16102d90166855912b27ea410a000c0670002098c0b6816100b1000600080a9013a1324263843301b9018e07681a3100d016605182cd012600040a880a9013a019c0d888fd00e616e415881a302ae0ffc6ba40018152024c04e8067014601c40008213111a27ec0d89597067e102408685ab037a01643f094910ece018c15a40598426565c051809d13f6024c08680a90362102403885ab037a1d4c446808101ae0fcc23e83ff0002163c40387a7018a03bc1148cdf06fe016467686531049016602c89988427000423981d787fe02a4049806701460df40b0828d068e09f41808809050e098c3f081d707324e9c0749285018a005406482211f3e3f8c1828fb483af02a403380a3076e22341a3877704fe0c2c3a341b78bda0312031c06704c605b4149829d1aea0d340d881570fda185a000d30d00c60004150828d051e0a8c14d80a9036e028c0bd8383042e07840d8839503ae084c5ba8a0f1709075e1f581d722c1085e30b80330fe618ac18041d78396173484f90352482078410b417b8fde1fe40eb406385464c3488d400180021fbc3fc930d03ad0006000930d227900060bd827905421d4c004828f05460a6c03880a90126019c2f787f306ea002c031930d0001018e2f79113217e4464303879300c6) (ReplayFast.packedGroup 6 0x8c90b90d2804703bc009930d004300141b740198026485c8634013800a0f2c0328013051e431a009c013000a01941e583b3051e432a009c00500ca0f2c14790ce801f403480883b32025001e0c482ed000d0036002801b00fe019c217400b82fe076c003d03f07b640ca002c00b000e0acc2188005008a016c264812f23c10016006800708620acc002801b029a002c91382a9055e0fa4119400d80160acc21888a30de20be430780228017003400984310016006c01080a3044a1162006c0070026006402980770e2e1cfc0ff87870e9a478c107803b001a001400d80fb024a003c14d829105d6288403e400f802600640298077001e002a00cc0130016001c218801b0222006416b8171004100660038111002601dc00c8431000e004c0b8800d00160acc00d80ff004203441004021822e12040834019800e0e4c08881710102003400580050566006c175825d05360a641d783d10651004e01c8006801b001c15984310036017405393352436014c238823d001a4d9c3bb82b90252102c03b946d27f1003621882b3000e029c99a921b08e2014c00d80e1055a01dc90b81028017057401082b3002a001c218800d19c609cc01c800b000a01dc38b80132436112a009c73f0e2e09cc0ff93350895003600380050036004c00c800d011e02040a68a870221004e159801502ba008400580070072004c66f8651086210ec28e8bfb0cfa1df403b80d7010205ec1568ced19de203c22f93b100ce215c09f94bd108900e6002843100e9004e05f83970fe601da005c0070026002c22c4013800a0acc218801b01460534a36814905f2183a005c15d0071001e0058051000e0574159843106d21164009807680a30014218806e8017002c2189217000e014403bc43105660da423c845880a310c40059217000e0acc1b4845902ba004a005c01b00a2002c0a090d68017001c0448459001607cc23c400b85661b04002801b029a284c00380890d6e10c403b872b045e13143f384c900160c2419483b9038d01de15986c1000a006c0a68a1301de001c028808908b21adc0ae80150862163c11c800b098a033423c80f50d9a00840e0844d1a2612044f1400b80ce07ec2dc800a80a30acc003843108921164028805308f101460ae822518d1001e39d80050566006c00381e902e210441df83df10a61fdc3f7873f03ba101c209841d025e031c3a8877700ee4724521814d06520134028407d810e0c42003c0070146012e22c815d08f2004e1128020800f001c218815d000a0acc00d814d2822004c01a860f07fe0be4075812d020d004e0ae8013007300841b6401383961cfc15984310026008e26287e709920c2419484150135004e00d8431000a0534a088107090211ec08b87ff029d001e00d8431000e004c0488053001f057400482b30862183c1ff800f05f2053a009c01b0282008a007c2b30862006c051860f05f211ec083400782ba33bc00d873f000e271c15e818e800f10c44088007002603f4080814100a6006c04882b308f200d4307819d07fe056c007817b0391004e0ae82b3002a10c407080d7071e032c6178ce300fa2b2466f400f82ba0acc2188ced08f200d4307876b04d60be403e83230f560512003c01b000a0c7c147814c800b0acc218801b027a051c003800503d206e403380fb001e4dfc083811709020574103836d006a004c18f860f033a09c41378362802700140dc8431028e001c0f48067001e4dfc00d810701f6045c0098481056605742c7866b002a14745fd820719c609cc677845f027a1df48f191e12982083c55b8ae4802710c40028007028e019c007937f01f6045c00d8107090207a409e87170e3a03ac18f815d06fd003e00280fb00ce06e40f48007028e04f4218801b019a08bc009848127822ac40ae8bfb18d20dfc07b4005800a04940fd8007028e0acc218800f0072022c08b403982ba012c002800f03f6051c15984310072022e463942504ee0c8201cc039001e04940fd82b90c8e001c0a382b30862006c083814b090233b400a843b0646203c410851d028a04dc3fe87ef032a338a025c005001e001c0a3813d0862006c02993f304120d5c0889425009500e600782b9000e051c09e82b30862006c156815d0072014c9f980a50097041c18380ea80730ae4159877701aa036c007843102ba07ec3238007028e03042c7801b00725094083848119da005421d836d06462fec40780350cfa14744c089ef0b6a338a01cc15d033a0022007c125000e051c218800f00273e5c8c080ad22a9003e2188007028e006c06682b309020574010836d0025001600282b3289a006c0a3809f000e10c4063800f045e041c0a587f302ba1ffc18b803908b20db408680208073051c159832907a6001c21880eb0036041c0f7815b0071003e063822d0d820acc05b843101f2136403c9589001e1fcc23c8013889200d2002c1470862022c0b687ff000a50940f7828508b100160a382b3000a012c045816d0ffe058418b80a102be001c218801b020e052c009877d007300e4096c37f021b11ec0a74039828e0acc00d805306da00d40f78ad3025a00e2009c7f90862051c003814505661ffc1948161062e215c0af80eb0222478c029836d006a004c1bd803880270acc1b6803502d203042e18a5f002633b45fd88230dce22a44d3814281d7)))) (q (q (ReplayFast.packedGroup 6 0x12606c85aa8013015c1d683cb0092017402f909f24ce0dcc4619225121225cc03090cb00b207e48b28253131a09fc1e5812501f63b6c1ea870507360e8c8af80090e3e1fb442489290fd61c04364826c80c30eb4143822e80bf08bc14983ac80bb0f2c002801905e9016623f93f480af08bc1d6829d008a00ca024d033078640d200cc22f075a001c22c829d00660064022c1db035500661d683cb045e001c14e803308b20ef40e781d520e20d2400c403184c601c2016c1cf036d009e1f881ae8043008c013858f0042087c13181328043008c01040278152009c03193d10046001c19e897c804f43e401185aa804b0784000402387fe009a000c0a30002008200dc5470c8a111caa74001814606e442580070002018c4be8435264a0bbc0628229000e31a465980f319dd000612c833b0152006c00381b91096082c02e800112fa008c1a782930589008e00d805d07fe07b412c80690372212c10582ef000e078c1958023240609ec02b400180020092011c007065617bc01187f30a0a015a011c3ff000e0a9c9138aeb01a60f1c4034021800e0b3200dc02d000e037401882d0800f001c0fe40138266098c03f40078036105c00980a303320fe4220849108c6043c14680070606263444a8021054202a49e8805e8037004c054806504c60f5c033801b000e004c9e880a3051a01bc0118045036e0d4a022c06707f21bec0b0880a80470d04146401b80ce0fe403b801b0fc6089a00dc077000e004c033806527a2098c0518021051a006c1eb806f00be0d4c01f828700e61c7c0db846303760c9200dc003051a004c02284cb0a8e008c030804903e6006a024c28d00ce01241a0801301460a34037802107f211dc0e5811102c206dc40585e100fa0c7402c407d82220c7480f401b84c606e41ab8465034a191400d848902c901de033806504c6004c051800700920a341fc83d700de0584783816d154e01dc31980e702ce0c6c03581e1089e10b44c793ca80ef104c205830c80e70fe4113406f8682043a033c28d0542004a032c013014616aa02fc35302320aea024c013014610ac018c263015216aa010c46b00270ff40b080210026001c02440238dfe50ec030834704bd00861fe80648037006c05c83130751004e146801300420f8c23084b10619004e01083a507fa004c1468347068201bc1fe81ef03e2056c003801302c2069408881c900be4d341964021851a07f400280210046118417783e303e207bc0ad81b302c21fbc0e1836b0c1a0d0408481b7059e3d52011c021000e07f4002816107fa1fbc1b581f103de056c0398341252e063401881c8804307f400294310de2141c0b083fd00420d0401181a5021e07a41c9832c800f019c0038161045607f2039c1610209019e21c806707620ff40374067911a01cc03183f9000205844058a4703ad000600084cf00ce07ec2dc80bf277610dc0f092f080e70ff403981ef03e2009c0fe81c30b5501be14681fd0b560ed4032c1f1038607ba030d2ed030607ec0038735094e130c030806502c20fdc31c8d6f0f8620542119247236607b403f8293049e106417f817d0b6627743e4819100d6163c01493cb01de01bc0678231138e1df403ac2730cea16640cd406f800e0cac81481f91f7901960fd863902d901861fb91b3053635ba013c01b004e001a02dc77702f23f82029c4612335000e20780028027004c002801b08ba009a028c111062a0e22024c8091016535405e822e8087019416381ef00f2137a01dc3ff01521d042e78267068a07ba01cc00705a2058401c805b03f6087c166403984c6087c168800702c20b32018ce0f06ad008e178809302d9008617c8328801f0b4c17c400b800a16aa004c13122c5001e0028007001202c40fd821f0016028c01a800f27a2057408a83ab07c2456200cc1db03aa40d4491906a8013001400582d108a2028c0b080088027002c00388a308a2003c00989230016028c22c800711461144007800505a205843f987ff0186002c14783c5001e141400d842900ae0b5423d81e71965004e003800b01da228c009863326f600143fc82d08027001c00583e71145003e005800700ce003c1f3805a801f001411f400b800a006c0058154801b0d7c87c400b800e001410882950016003413393df06b20234168801b0ffe1fe4164937b08b20dc404a400b83f6098ca2b4007800a006c00582d1011a001c0328155052a068c006806704c61fcc3ff861506e20ca2003c00505a2001c09c8012800f00140058007261a003a005c005058e001c00580192025002e00282c7000e002c00cc13905a2004e0ba80128017405c1ed900c800f0014168800501de006c003800b02a5004e02e80968017006400280230796028c021829700421164006800b03f6098c0c381890702007c127838b0091001e0098023000a0f2c130801b001a07ec153802100460064051845902c20fd41128006804700649868022805b001416840238042008c2bb91388047001400c829b0042004c03083b307de00f416887f90fe61ffc201916304761112010c021000a006c87c91430032028c22c801305364294011915902b245b4168808d0fe601740b0803108a20452011c021261a0062010c013000a450c002826101de006c10b878d12e200b48b5401981de0082009c0050026286c009801907b6) (q (ReplayFast.packedGroup 5 0x36440744017803200440168161039e005c2a78347021e28ec4508045005e046c0624017807200440b081cf004e009420d801d002e3c1c01e84d30605005e01c8025002200b43e8802702c2106c4058a47002e11dc41d811f002a1ddc0b5914b1fbe14e422a402d807200640b08027044e202c012841b003a001c0e181891c8e138c0e7838d12824b4c1558d63245e00e40e18161083600b40188014805b006401640318032044c7cf402f9fee3fd40e89006804f1d04012c01902de00e4018401d8072058400380250fca089c402873f005e00d400e841b004e067c041879b0f8d00be01c8161004a1f9411391f5010600bc0b080250fca089c150828f00a500be0038161004a009c1e0402580320044012802f058209041a08111021e06dc80d82e71fed011622d8fa6807b00643928777007a3f8422981971f5500f600c803c804b0064008846102c2001c1ab802506c2105c2008491079a10fc1cf804180b600f619a80c4805f00640b08007122a0b0401e8019000e24540088019022206dc017901a807b0d04137813a807306e401c8007259a007a01cc01903720b32000c00103dd00de1c882148067099c01c80048053177c266402582c20692011c3fb07fe00647dd401f8032031200ec007049600d2006c1b903e6041c06f800f00190066011804a802f41e40ea846c8023001c22c4009804a0b1a002c011002e06ac00c845900120f2c1778005024604ac01b835301660aea002c009045e0ffc019847b0796001400382ef000206a40358327167e07e415d803f005202cc05a83530f3203c200cc011002e08bc00483cb000a116400383ff000200cc23d80190f162aac00f8163085a0d4401b801d03f2090c07182ba806f08bc0028123233e0d4a00ec17716dd0066004822f0796001400884590002001c0fc82bb007e0a7c12b80490655004600b822f079600140e58045006606ac0e6809900d602ac008848f008a0fa40194017845e00241e58005004a4d84034835302460312004c3cb000a0eb4117801912fa0a740198009052608bc012800526c201b41de829d006600f400e8017209a0eec1e190ca803b41ac1e19068802f0014117829d00660ef401e802526c2005c020801d04a60b8413f8273045e0094002936100da44e404290ca803b232c91291ff11a208bc012936100d20d4c0368055015e09cc89c90cb213e1b7401b8237049a22041b2819313b6007401a403d845e00949b0806906a601b402a90a722b6452c83890d3046a1bac01e895f119623448ff922500f60934161836513b6171425b852b006a390c0c982bb015e2202004c3cb000a00644be80090685) (ReplayFast.packedGroup 4 0xec3a08171000629341178807009e1aec83f82db04ae00a405b80bb0079003600f8039003207c400081a7035a007409081cb03e6001c008802d001a098c050816d00fe014400a800f008e0dc416d8569069d005601c82630fe6006c002400f803200e4131807f02da00440f88001034e00740f9800700560b6c12b834f026a09d44fe88cd002a080c403800f0e761cfc00b810b05be4a02015c1cb0056013c026822f05121fe40a2802f1efa3dbc7b3875f1f2900be00f81271f863f947db8faf0ebe3f9a014c039005100260118009004b088c00f4009805e001c00480190599002601c801f03e601e42708007006200d400e8025048a068490480a90d821ce40f88aa91012091c31f8009000604943228a13045a0e2401ec11d04520dfa018c039086a3db40d88458805f001c00c80011f7500b601c80350016007410c80b10085004e00c80390b1e004a012c0390049009e01c806b04c60544322854700fd00962458f6d041100760d88000802f098c0de40158f360c62008c00306ed001e1fd803902c20bc40b0830f0032001c0778357036d001e01c8019002e0584012841b00220074003801508ca105c24a8b33068e010200ac01901ca37dc062801501923e7a00bc01702c20094008802d07da1f4200bc01900720584012841b002e))) (q (ReplayFast.packedGroup 2 0x2400682a1006600144048807001604942a385d72371003600f801900721f2400380a900220484010801d12fa00040d381910012004c14f809d05420d3c12b8033000a27f400580272796098c2d980ef014200341bf8074801b08a400f40038072007c011801d00020bbc0f98009000e07c40068435006e) (q (ReplayFast.packedGroup 1 0x1162000c01f0032008c00480070242000400e8003004202a4002803f053e0a8412b834f006603640054005803e00e405480110242008400e800103e6) (ReplayFast.packedGroup 0 0x32001c1668001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37233 : (runProg 6 (evenMask 217) (s37233,get4 s37233 0) p37233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h14 h16 h39 h44 h56 h78 h80 h84 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R Z3099 u108 108) 124),(R (R Z7100 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R Z750 u13 13),Z4075,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1474 29),(R (R Z5281 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2214 u44 44),Z6228,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R Z162 u20 20),Z3325,(R (R Z7494 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z1018 84),Z4404,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u16 Z1626 16),(R (R Z5582 u56 56) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2409 109),Z6456,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z332,Z3577,(R (R Z7667 u44 44) u108 108),Z332⟩,⟨Z1160,Z4654,Z1160,Z1160⟩,⟨Z1850,Z5806,Z1850,Z1850⟩,⟨Z2574,Z6614,Z2574,Z2574⟩⟩,⟨⟨Z500,Z3816,(R (R Z7822 u44 44) u108 108),Z500⟩,⟨Z1341,(R (R Z4845 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z6056,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2807 39),(R (R Z6841 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3169,Z7177,(R u65 Z29 65)⟩,⟨(R u16 Z786 16),Z4119,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1497 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2302 45),Z6276,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3378,Z7533,(R u84 Z183 84)⟩,⟨(R u84 Z1034 84),Z4466,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5639 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6498,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z360,Z3632,Z7707,Z360⟩,⟨Z1198,(R (R Z4715 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2613 113),(R (R Z6652 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z535,Z3877,Z535,Z535⟩,⟨Z1368,Z4888,Z1368,Z1368⟩,⟨Z2067,Z6090,Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z6896,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3233,(R (R Z7273 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4226,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),Z5475,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z247,Z3491,(R (R Z7581 u44 44) u108 108),Z247⟩,⟨Z1091,Z4520,Z1091,Z1091⟩,⟨Z1755,(R (R Z5689 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6546,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z3707,Z7740,Z386⟩,⟨(R u84 Z1232 84),Z4774,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1948,Z5980,Z1948,Z1948⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6694,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,⟨Z1408,Z5002,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6134,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z6981,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3289 u56 56) u60 60),(R (R Z7336 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z936,Z4326,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5531,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6420,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z292,Z3539,Z7631,Z292⟩,⟨Z1137,Z4564,Z1137,Z1137⟩,⟨(R Z1817 u103 103),Z5737,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),Z6580,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R (R Z7779 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z4815,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1970,Z6012,Z1970,Z1970⟩,⟨(R Z2757 u56 56),Z6768,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z593,(R (R Z4034 u56 56) u120 120),Z593,Z593⟩,⟨(R u84 Z1444 84),Z5208,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2182,Z6178,Z2182,Z2182⟩,⟨(R u124 Z3033 124),(R (R Z7017 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 (R Z3103 u108 108) 124),Z7124,(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z4086,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,Z6246,Z2231,Z2231⟩⟩,⟨⟨(R Z166 u20 20),Z3337,Z7503,(R Z166 u20 20)⟩,⟨(R u84 Z1022 84),(R (R Z4408 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1647,Z5588,Z1647,Z1647⟩,⟨(R u109 Z2421 109),Z6464,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z347,Z3585,(R (R Z7671 u44 44) u108 108),Z347⟩,⟨Z1170,Z4667,Z1170,Z1170⟩,⟨Z1857,Z5816,Z1857,Z1857⟩,⟨(R u49 Z2578 49),(R (R Z6630 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3847,(R (R Z7826 u44 44) u108 108),(R Z508 u78 78)⟩,⟨Z1349,(R (R Z4855 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u39 Z2001 39),Z6064,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2835 u120 120),(R (R Z6856 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3182,(R (R Z7231 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4200,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 Z1501 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3451,(R (R Z7547 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1038 84),Z4488,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5649 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z365,Z3641,(R (R Z7713 u44 44) u108 108),Z365⟩,⟨Z1203,(R (R Z4720 u56 56) u120 120),Z1203,Z1203⟩,⟨(R Z1920 u103 103),Z5907,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z541,Z3881,Z541,Z541⟩,⟨Z1380,(R (R Z4900 u56 56) u120 120),Z1380,Z1380⟩,⟨(R (R Z2077 u103 103) u120 120),Z6098,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2956,Z6914,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3242,Z7278,(R u65 Z67 65)⟩,⟨(R Z905 u20 20),Z4234,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1552 u78 78),(R (R Z5495 u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2330 45),Z6388,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3498,Z7596,(R u14 Z262 14)⟩,⟨Z1107,Z4534,Z1107,Z1107⟩,⟨Z1761,(R (R Z5698 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6554,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z395,Z3716,Z7744,Z395⟩,⟨(R u84 Z1239 84),(R (R Z4780 u56 56) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z6719,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,Z3996,Z564,Z564⟩,⟨Z1412,Z5015,Z1412,Z1412⟩,⟨Z2146,(R (R Z6142 u44 44) u108 108),Z2146,Z2146⟩,⟨Z2999,Z6991,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3296 124),(R (R Z7355 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R Z958 u20 20),Z4336,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2381 u78 78),Z6428,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z297 u78 78),Z3545,Z7639,(R Z297 u78 78)⟩,⟨Z1143,(R (R Z4576 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z459,Z3765,Z7793,Z459⟩,⟨Z1310,Z4820,Z1310,Z1310⟩,⟨Z1974,Z6024,Z1974,Z1974⟩,⟨Z2777,Z6801,Z2777,Z2777⟩⟩,⟨⟨(R Z612 u80 80),Z4046,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5224,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2186 u108 108),Z6194,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3038,(R (R Z7021 u44 44) u108 108),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3121 29) 45),(R (R Z7138 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u16 (R u14 Z778 14) 16),Z4099,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1489 93),Z5421,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2236 u108 108),Z6256,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z174,Z3353,Z7513,Z174⟩,⟨(R u84 Z1026 84),Z4428,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1655 u80 80),Z5602,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2450 16),Z6472,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R Z351 u103 103),Z3594,Z7684,(R Z351 u103 103)⟩,⟨Z1174,(R (R Z4680 u56 56) u120 120),Z1174,Z1174⟩,⟨(R Z1866 u108 108),(R (R Z5848 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2589 49),(R (R Z6638 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3857,Z7838,Z512⟩,⟨Z1355,Z4862,Z1355,Z1355⟩,⟨(R u39 Z2031 39),(R (R Z6074 u44 44) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2839 u103 103),(R (R Z6865 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3205,Z7247,(R u1 Z38 1)⟩,⟨(R u16 Z797 16),Z4207,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1505 29),Z5462,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3456,(R (R Z7551 u44 44) u108 108),(R Z218 u13 13)⟩,⟨Z1042,(R (R Z4499 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1734,Z5657,Z1734,Z1734⟩,⟨(R u49 Z2497 49),Z6526,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3653,Z7718,(R u16 Z370 16)⟩,⟨(R Z1222 u20 20),Z4737,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1934,Z5954,Z1934,Z1934⟩,⟨(R (R Z2651 u20 20) u56 56),Z6668,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z545,Z3885,Z545,Z545⟩,⟨Z1386,(R (R Z4933 u56 56) u120 120),Z1386,Z1386⟩,⟨(R Z2082 u120 120),Z6116,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2970 u60 60),Z6954,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3260,Z7311,(R u65 Z71 65)⟩,⟨(R u84 Z921 84),(R (R Z4240 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z6396,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3505,Z7608,(R u14 Z267 14)⟩,⟨Z1116,(R (R Z4540 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u39 Z1770 39),(R (R Z5713 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),Z6562,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z402,Z3722,(R (R Z7751 u44 44) u108 108),Z402⟩,⟨Z1254,Z4803,Z1254,Z1254⟩,⟨Z1961,Z5998,Z1961,Z1961⟩,⟨Z2731,Z6727,Z2731,Z2731⟩⟩,⟨⟨Z568,Z4008,Z568,Z568⟩,⟨Z1425,Z5027,Z1425,Z1425⟩,⟨(R Z2158 u44 44),Z6150,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3021 u60 60),(R (R Z7002 u44 44) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3303 124),(R (R Z7377 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u84 Z968 84),Z4378,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1594 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z6438,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3563,Z7652,(R u39 Z309 39)⟩,⟨Z1147,Z4599,Z1147,Z1147⟩,⟨Z1830,(R (R Z5757 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z6599,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3793,(R (R Z7800 u44 44) u108 108),(R u14 Z471 14)⟩,⟨Z1319,Z4828,Z1319,Z1319⟩,⟨(R u39 Z1981 39),Z6035,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2781 u120 120),Z6813,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4056,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),(R (R Z5254 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2203,(R (R Z6208 u44 44) u108 108),Z2203,Z2203⟩,⟨(R u124 Z3082 124),Z7030,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3147 93) 109),(R (R Z7153 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u16 Z782 16),(R (R Z4107 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1493 93),Z5431,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2240 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u84 Z179 84),Z3368,Z7522,(R u84 Z179 84)⟩,⟨(R u84 Z1030 84),(R (R Z4454 u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1659,(R (R Z5613 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2469,Z6482,Z2469,Z2469⟩⟩,⟨⟨(R u16 Z355 16),Z3614,Z7695,(R u16 Z355 16)⟩,⟨Z1193,(R (R Z4695 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z1870 u108 108),(R (R Z5858 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2603 113),(R (R Z6646 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,Z3873,Z522,Z522⟩,⟨Z1359,(R (R Z4872 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u39 Z2037 39),Z6082,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2921 113),Z6875,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3209,Z7267,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4215,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),Z5467,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,(R (R Z7571 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4515,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1749,(R (R Z5668 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6538,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z380,Z3680,(R (R Z7734 u44 44) u108 108),Z380⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4747 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1943,Z5964,Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z6680,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z550,Z3975,Z550,Z550⟩,⟨Z1396,(R (R Z4975 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z6126,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2983 124),Z6966,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3267,Z7323,(R u1 Z90 1)⟩,⟨(R u84 Z925 84),Z4314,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1566 29),Z5521,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6412,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z283,Z3531,(R (R Z7615 u44 44) u108 108),Z283⟩,⟨Z1128,Z4551,Z1128,Z1128⟩,⟨(R Z1812 u103 103),(R (R Z5721 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),Z6572,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3738,(R (R Z7769 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z4811,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1965,(R (R Z6004 u44 44) u108 108),Z1965,Z1965⟩,⟨Z2751,Z6744,Z2751,Z2751⟩⟩,⟨⟨(R u16 Z576 16),Z4023,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5047 u56 56) u120 120),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2171,Z6158,Z2171,Z2171⟩,⟨(R u124 Z3029 124),Z7011,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R (R Z7382 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z979,Z4384,Z979,Z979⟩,⟨(R u16 Z1620 16),(R (R Z5573 u56 56) u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2395 45),Z6446,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z321,Z3570,(R (R Z7660 u44 44) u108 108),Z321⟩,⟨Z1153,(R (R Z4608 u56 56) u120 120),Z1153,Z1153⟩,⟨(R Z1840 u44 44),(R (R Z5785 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2555 113),Z6606,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z3799,Z7816,Z488⟩,⟨Z1327,Z4838,Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z6048,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,Z6824,Z2785,Z2785⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4067,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u84 Z1456 84),Z5263,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2210 u44 44),Z6218,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3089 124),(R (R Z7088 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3100 124),Z7110,(R u1 Z5 1)⟩,⟨Z767,Z4078,Z767,Z767⟩,⟨(R u29 Z1477 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2215,Z6238,Z2215,Z2215⟩⟩,⟨⟨Z163,Z3328,Z7496,Z163⟩,⟨(R u84 Z1019 84),(R (R Z4405 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1628,(R (R Z5583 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u109 Z2411 109),Z6458,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z334,Z3578,(R (R Z7668 u44 44) u108 108),Z334⟩,⟨Z1165,(R (R Z4658 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1851,(R (R Z5807 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2575,Z6616,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3823,(R (R Z7823 u44 44) u108 108),Z501⟩,⟨Z1343,Z4850,Z1343,Z1343⟩,⟨(R u39 Z1998 39),Z6058,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2828,Z6847,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3175,(R (R Z7181 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u16 (R u14 Z788 14) 16),Z4194,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z6278,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3382,Z7535,(R u84 Z184 84)⟩,⟨(R u84 Z1035 84),Z4471,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5641,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2485 u80 80),Z6500,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 Z361 16),Z3633,Z7708,(R u16 Z361 16)⟩,⟨Z1199,(R (R Z4716 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z1905 109),(R (R Z5871 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6654,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z536,Z3878,Z536,Z536⟩,⟨Z1369,(R (R Z4890 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2069,Z6092,Z2069,Z2069⟩,⟨(R u113 Z2939 113),Z6897,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3234,(R (R Z7274 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4227,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3493,Z7588,(R u14 Z255 14)⟩,⟨Z1095,Z4527,Z1095,Z1095⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z389,Z3708,(R (R Z7741 u44 44) u108 108),Z389⟩,⟨(R u84 Z1233 84),Z4775,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1949,Z5982,Z1949,Z1949⟩,⟨Z2681,Z6696,Z2681,Z2681⟩⟩,⟨⟨Z559,Z3991,Z559,Z559⟩,⟨Z1409,Z5005,Z1409,Z1409⟩,⟨Z2133,Z6136,Z2133,Z2133⟩,⟨(R u124 Z2988 124),(R (R Z6985 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3291 124),Z7342,(R u1 Z102 1)⟩,⟨Z953,Z4330,Z953,Z953⟩,⟨(R u93 Z1581 93),Z5533,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3540,Z7635,(R Z294 u78 78)⟩,⟨Z1139,Z4568,Z1139,Z1139⟩,⟨Z1818,(R (R Z5739 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6582,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R (R Z7780 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1304,Z4816,Z1304,Z1304⟩,⟨Z1971,Z6014,Z1971,Z1971⟩,⟨Z2768,Z6770,Z2768,Z2768⟩⟩,⟨⟨Z594,(R (R Z4035 u56 56) u120 120),Z594,Z594⟩,⟨Z1445,Z5211,Z1445,Z1445⟩,⟨(R Z2183 u108 108),Z6182,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3034 124),(R (R Z7018 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R Z3104 u108 108) 124),Z7129,(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z4087,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2232,Z6248,Z2232,Z2232⟩⟩,⟨⟨(R Z167 u20 20),Z3339,(R (R Z7505 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R u84 Z1023 84),Z4418,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1650,Z5589,Z1650,Z1650⟩,⟨(R u109 Z2424 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3586,(R (R Z7672 u44 44) u108 108),(R Z348 u103 103)⟩,⟨Z1171,Z4670,Z1171,Z1171⟩,⟨Z1860,(R (R Z5839 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R (R Z6632 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,Z3850,(R (R Z7828 u44 44) u108 108),Z509⟩,⟨Z1350,Z4857,Z1350,Z1350⟩,⟨(R u39 Z2002 39),Z6066,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6862,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3183,Z7240,Z35⟩,⟨(R u16 (R u14 Z792 14) 16),Z4202,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3452,(R (R Z7548 u44 44) u108 108),Z189⟩,⟨(R u84 Z1039 84),Z4492,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z6518,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3642,(R (R Z7714 u44 44) u108 108),(R u16 Z367 16)⟩,⟨Z1204,Z4731,Z1204,Z1204⟩,⟨Z1924,Z5915,Z1924,Z1924⟩,⟨Z2626,Z6662,Z2626,Z2626⟩⟩,⟨⟨Z542,Z3882,Z542,Z542⟩,⟨Z1381,Z4924,Z1381,Z1381⟩,⟨(R (R Z2079 u103 103) u120 120),Z6102,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2965,(R (R Z6925 u44 44) u108 108),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3254,Z7307,(R u65 Z68 65)⟩,⟨(R Z906 u20 20),Z4236,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6390,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3500,(R (R Z7598 u44 44) u108 108),Z263⟩,⟨Z1108,Z4536,Z1108,Z1108⟩,⟨Z1762,(R (R Z5703 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,Z3718,(R (R Z7748 u44 44) u108 108),Z398⟩,⟨Z1241,Z4799,Z1241,Z1241⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6723,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,⟨Z1413,(R (R Z5017 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2153,(R (R Z6144 u44 44) u108 108),Z2153,Z2153⟩,⟨Z3012,Z6993,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3297 124),(R (R Z7363 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),Z4350,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1591 93),Z5540,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6430,Z2382,Z2382⟩⟩,⟨⟨(R Z298 u78 78),Z3546,Z7644,(R Z298 u78 78)⟩,⟨Z1144,Z4584,Z1144,Z1144⟩,⟨Z1824,Z5746,Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z6590,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z460 14),Z3767,(R (R Z7797 u44 44) u108 108),(R u14 Z460 14)⟩,⟨Z1311,(R (R Z4822 u56 56) u120 120),Z1311,Z1311⟩,⟨Z1975,Z6028,Z1975,Z1975⟩,⟨Z2778,Z6805,Z2778,Z2778⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4047,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),(R (R Z5231 u56 56) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2187,Z6198,Z2187,Z2187⟩,⟨Z3051,Z7022,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3124 29) 45),(R (R Z7145 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u16 (R u14 Z779 14) 16),Z4100,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1490 93),Z5422,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2237 u108 108),Z6258,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3355,(R (R Z7515 u44 44) u108 108),(R u84 Z175 84)⟩,⟨(R u84 Z1027 84),Z4432,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1656 u80 80),(R (R Z5604 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2451 16),Z6474,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R Z352 u103 103),Z3595,Z7688,(R Z352 u103 103)⟩,⟨Z1177,Z4687,Z1177,Z1177⟩,⟨Z1867,(R (R Z5849 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u49 Z2590 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z516,Z3861,Z516,Z516⟩,⟨Z1356,(R (R Z4864 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u39 Z2032 39),(R (R Z6076 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3206,(R (R Z7250 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u16 Z802 16),Z4210,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5463,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,Z7553,(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z4500 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R (R Z5659 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2499 49),Z6528,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3671,Z7724,(R u16 Z371 16)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4738,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1936,Z5958,Z1936,Z1936⟩,⟨(R (R Z2652 u20 20) u60 60),Z6674,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z546,Z3886,Z546,Z546⟩,⟨Z1389,Z4957,Z1389,Z1389⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u124 Z2973 124),Z6958,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨Z87,Z3261,(R (R Z7313 u44 44) u108 108),Z87⟩,⟨(R u84 Z922 84),Z4247,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z6400,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z270,Z3506,(R (R Z7612 u44 44) u108 108),Z270⟩,⟨Z1119,Z4546,Z1119,Z1119⟩,⟨Z1789,Z5716,Z1789,Z1789⟩,⟨(R u113 Z2520 113),Z6564,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3733,(R (R Z7752 u44 44) u108 108),(R Z403 u80 80)⟩,⟨(R u29 Z1255 29),Z4804,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6000,Z1962,Z1962⟩,⟨Z2734,Z6730,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z570 16),Z4013,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5038 u56 56) u120 120),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2159 u44 44),Z6152,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3023 u60 60),Z7005,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3306,(R (R Z7379 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z4379,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1595 93),Z5557,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),Z6440,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3564,(R (R Z7653 u44 44) u108 108),(R u39 Z310 39)⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨Z1831,(R (R Z5770 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z6600,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3794,(R (R Z7801 u44 44) u108 108),(R u14 Z472 14)⟩,⟨Z1321,Z4829,Z1321,Z1321⟩,⟨(R u39 Z1982 39),Z6036,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2782 u120 120),Z6817,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4062,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1453 84),Z5259,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨(R u124 Z3083 124),Z7035,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3150 93) 109),(R (R Z7154 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u16 Z783 16),(R (R Z4108 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1494 93),Z5433,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2241,(R (R Z6268 u44 44) u108 108),Z2241,Z2241⟩⟩,⟨⟨Z180,Z3370,(R (R Z7524 u44 44) u108 108),Z180⟩,⟨(R u84 Z1031 84),(R (R Z4455 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5621 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,Z6486,Z2475,Z2475⟩⟩,⟨⟨Z356,Z3615,(R (R Z7698 u44 44) u108 108),Z356⟩,⟨Z1195,(R (R Z4696 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1871,(R (R Z5859 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z524,Z3874,Z524,Z524⟩,⟨Z1360,Z4874,Z1360,Z1360⟩,⟨(R u39 Z2039 39),Z6084,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2927 113),Z6877,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,Z7269,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4218,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5469 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2322 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3471,Z7573,(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1751,Z5670,Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6540,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z382,Z3682,Z7737,Z382⟩,⟨(R u84 Z1228 84),Z4769,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1945,Z5968,Z1945,Z1945⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6688,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z551,Z3976,Z551,Z551⟩,⟨Z1402,Z4980,Z1402,Z1402⟩,⟨(R u109 Z2115 109),Z6128,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2984 124),Z6974,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3268,(R (R Z7325 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z926,Z4315,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5522,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6414,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z285,Z3533,(R (R Z7616 u44 44) u108 108),Z285⟩,⟨Z1133,Z4553,Z1133,Z1133⟩,⟨(R Z1813 u103 103),Z5723,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2524 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R (R Z7776 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z4812,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨Z2752,Z6753,Z2752,Z2752⟩⟩,⟨⟨(R u16 Z577 16),Z4024,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1440,Z5050,Z1440,Z1440⟩,⟨Z2172,Z6162,Z2172,Z2172⟩,⟨(R u124 Z3030 124),Z7013,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,Z7383,(R u65 Z130 65)⟩,⟨Z988,Z4386,Z988,Z988⟩,⟨(R u16 Z1623 16),Z5575,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6448,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z328,Z3572,Z7662,Z328⟩,⟨Z1154,Z4615,Z1154,Z1154⟩,⟨Z1845,Z5788,Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z6608,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z489,Z3800,(R (R Z7818 u44 44) u108 108),Z489⟩,⟨Z1328,Z4839,Z1328,Z1328⟩,⟨(R u39 Z1989 39),Z6050,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2786 u120 120),Z6828,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4070,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5264 u56 56) u120 120),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2211 u44 44),Z6220,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3091 124),Z7089,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R Z3101 u108 108) 124),(R (R Z7111 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z768,Z4079,Z768,Z768⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5299 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2229,Z6242,Z2229,Z2229⟩⟩,⟨⟨(R Z164 u20 20),Z3333,Z7497,(R Z164 u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z4406 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1641,Z5586,Z1641,Z1641⟩,⟨(R u109 Z2412 109),Z6460,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z340,Z3581,(R (R Z7669 u44 44) u108 108),Z340⟩,⟨Z1167,(R (R Z4659 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1854,(R (R Z5812 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6618,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3830,(R (R Z7824 u44 44) u108 108),(R Z506 u78 78)⟩,⟨Z1347,Z4852,Z1347,Z1347⟩,⟨(R u39 Z1999 39),Z6060,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2831,(R (R Z6849 u44 44) u108 108),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3179,Z7206,(R u65 Z31 65)⟩,⟨(R u16 (R u14 Z789 14) 16),Z4196,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1499 93),Z5443,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z6280,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3385,(R (R Z7539 u44 44) u108 108),Z185⟩,⟨(R u84 Z1036 84),Z4476,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5643 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6502,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z363,Z3635,Z7711,Z363⟩,⟨Z1200,(R (R Z4718 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z5883,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6656,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z537,Z3879,Z537,Z537⟩,⟨Z1374,(R (R Z4894 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2071,Z6094,Z2071,Z2071⟩,⟨Z2942,Z6909,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3235,(R (R Z7275 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z883,Z4231,Z883,Z883⟩,⟨(R u93 Z1533 93),Z5479,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u14 Z256 14),Z3495,Z7589,(R u14 Z256 14)⟩,⟨Z1102,Z4531,Z1102,Z1102⟩,⟨Z1759,(R (R Z5694 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z6550,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z391,Z3710,Z7742,Z391⟩,⟨Z1235,Z4777,Z1235,Z1235⟩,⟨Z1950,Z5984,Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z6700,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z560,Z3992,Z560,Z560⟩,⟨Z1410,Z5007,Z1410,Z1410⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z2991,Z6987,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3293,Z7343,(R u1 Z103 1)⟩,⟨Z954,Z4332,Z954,Z954⟩,⟨(R u93 Z1582 93),Z5535,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2361 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3542,(R (R Z7636 u44 44) u108 108),(R Z295 u78 78)⟩,⟨Z1140,(R (R Z4574 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1819,Z5742,Z1819,Z1819⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R (R Z7781 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1307,Z4817,Z1307,Z1307⟩,⟨Z1972,Z6016,Z1972,Z1972⟩,⟨Z2769,(R (R Z6772 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z599,(R (R Z4036 u56 56) u120 120),Z599,Z599⟩,⟨(R u124 Z1446 124),Z5213,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2184 u108 108),Z6184,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z7019 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3105,(R (R Z7130 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z4088,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z5418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2234,Z6252,Z2234,Z2234⟩⟩,⟨⟨Z172,Z3351,Z7507,Z172⟩,⟨(R u84 Z1024 84),Z4419,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1653 u80 80),(R (R Z5594 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,(R (R Z6468 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R Z349 u103 103),Z3589,Z7679,(R Z349 u103 103)⟩,⟨Z1172,(R (R Z4678 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1863,Z5842,Z1863,Z1863⟩,⟨(R u49 Z2587 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3854,(R (R Z7829 u44 44) u108 108),(R Z510 u78 78)⟩,⟨Z1353,Z4858,Z1353,Z1353⟩,⟨(R u39 Z2003 39),Z6068,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6863 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3195,(R (R Z7241 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4203,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5458,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2315 109),Z6354,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3454,(R (R Z7549 u44 44) u108 108),Z194⟩,⟨(R u84 Z1040 84),Z4494,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1723,Z5654,Z1723,Z1723⟩,⟨(R u49 Z2494 49),Z6520,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3649,(R (R Z7716 u44 44) u108 108),(R u16 Z368 16)⟩,⟨Z1209,Z4734,Z1209,Z1209⟩,⟨Z1930,Z5935,Z1930,Z1930⟩,⟨Z2628,Z6664,Z2628,Z2628⟩⟩,⟨⟨Z543,Z3883,Z543,Z543⟩,⟨Z1382,Z4926,Z1382,Z1382⟩,⟨(R (R Z2080 u103 103) u120 120),Z6106,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2966,Z6950,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3258,Z7309,(R u65 Z69 65)⟩,⟨(R Z907 u20 20),(R (R Z4238 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),Z5498,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z6392,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3501,Z7604,(R u14 Z264 14)⟩,⟨Z1111,(R (R Z4538 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1763,(R (R Z5704 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z6558,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3719,(R (R Z7749 u44 44) u108 108),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z4800,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4002,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1414,Z5022,Z1414,Z1414⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z3016,(R (R Z6994 u44 44) u108 108),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3300,Z7369,(R u65 Z117 65)⟩,⟨(R Z960 u20 20),(R (R Z4354 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1592 93),Z5541,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6434,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3547,(R (R Z7645 u44 44) u108 108),(R Z299 u78 78)⟩,⟨Z1145,Z4588,Z1145,Z1145⟩,⟨Z1825,(R (R Z5748 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3773,(R (R Z7798 u44 44) u108 108),(R u14 Z465 14)⟩,⟨Z1315,Z4826,Z1315,Z1315⟩,⟨Z1976,Z6030,Z1976,Z1976⟩,⟨Z2779,Z6809,Z2779,Z2779⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4054,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u84 Z1450 84),Z5234,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2188 u108 108),Z6202,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3079 124),Z7027,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3125 29) 45),Z7148,(R u65 Z23 65)⟩,⟨(R u16 (R u14 Z780 14) 16),Z4102,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1491 93),Z5425,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2238 u108 108),Z6260,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3357,Z7517,(R u84 Z177 84)⟩,⟨(R u84 Z1028 84),Z4450,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1657 u80 80),Z5607,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2455 16),Z6476,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z353,Z3596,(R (R Z7690 u44 44) u108 108),Z353⟩,⟨Z1184,Z4691,Z1184,Z1184⟩,⟨(R Z1868 u108 108),Z5852,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2591 49),(R (R Z6642 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z518,Z3866,Z518,Z518⟩,⟨Z1357,Z4867,Z1357,Z1357⟩,⟨(R u39 Z2034 39),Z6078,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2902 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3207,(R (R Z7258 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z5464,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z7558,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4510,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5661,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6534,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z372,Z3675,Z7728,Z372⟩,⟨(R (R Z1224 u20 20) u56 56),Z4741,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6676,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z547,Z3890,Z547,Z547⟩,⟨Z1390,Z4959,Z1390,Z1390⟩,⟨(R u45 Z2084 45),Z6120,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),Z6961,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z88,Z3263,Z7314,Z88⟩,⟨(R u84 Z923 84),Z4250,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6402,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z276,Z3527,(R (R Z7613 u44 44) u108 108),Z276⟩,⟨Z1120,Z4548,Z1120,Z1120⟩,⟨Z1799,Z5718,Z1799,Z1799⟩,⟨(R u113 Z2521 113),Z6568,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3735,(R (R Z7753 u44 44) u108 108),(R Z404 u80 80)⟩,⟨(R u29 Z1266 29),Z4806,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1963,(R (R Z6002 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2742,(R (R Z6741 u44 44) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z571 16),Z4015,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5040,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2161,Z6154,Z2161,Z2161⟩,⟨(R u124 Z3026 124),Z7008,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3309 124),(R (R Z7380 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),Z4380,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1604,Z5566,Z1604,Z1604⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6442,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z314,Z3566,Z7656,Z314⟩,⟨Z1149,(R (R Z4606 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1834,(R (R Z5779 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,Z3795,(R (R Z7802 u44 44) u108 108),Z475⟩,⟨Z1322,Z4831,Z1322,Z1322⟩,⟨(R u39 Z1983 39),Z6038,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2783 u120 120),Z6821,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4064,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5261,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨(R u124 Z3085 124),(R (R Z7046 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3151 93) 109),(R (R Z7157 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u16 Z784 16),Z4115,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1495 93),Z5434,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z6270,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3373,Z7530,(R u84 Z181 84)⟩,⟨(R u84 Z1032 84),(R (R Z4456 u56 56) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5624,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u108 108),Z6494,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u16 Z358 16),Z3619,Z7701,(R u16 Z358 16)⟩,⟨Z1196,Z4706,Z1196,Z1196⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5862,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2605 113),(R (R Z6650 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,⟨Z1362,(R (R Z4885 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2043,Z6086,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z6882,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3216,Z7271,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4219,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5472,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,Z7577,(R u65 Z239 65)⟩,⟨(R u93 Z1083 93),Z4518,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1752,Z5671,Z1752,Z1752⟩,⟨(R u113 Z2509 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z3684,Z7738,Z383⟩,⟨Z1229,Z4770,Z1229,Z1229⟩,⟨Z1946,Z5974,Z1946,Z1946⟩,⟨(R u124 Z2668 124),Z6690,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z555,Z3982,Z555,Z555⟩,⟨Z1406,(R (R Z4987 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2116 109),Z6130,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2985 124),(R (R Z6975 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3274,Z7331,(R u1 Z92 1)⟩,⟨Z927,Z4316,Z927,Z927⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),Z6416,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z286,Z3536,(R (R Z7617 u44 44) u108 108),Z286⟩,⟨Z1134,Z4554,Z1134,Z1134⟩,⟨(R Z1814 u103 103),Z5732,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R (R Z7777 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z4813,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z6008,Z1967,Z1967⟩,⟨Z2754,(R (R Z6757 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,⟨Z1442,(R (R Z5052 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2179,Z6164,Z2179,Z2179⟩,⟨(R u124 Z3031 124),Z7015,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z139,Z3319,Z7391,Z139⟩,⟨(R u84 Z1016 84),Z4388,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1624,Z5576,Z1624,Z1624⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6452,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z329,Z3574,Z7663,Z329⟩,⟨Z1155,Z4618,Z1155,Z1155⟩,⟨Z1847,(R (R Z5798 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6610,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z495,Z3811,(R (R Z7819 u44 44) u108 108),Z495⟩,⟨Z1330,Z4840,Z1330,Z1330⟩,⟨(R u39 Z1993 39),Z6052,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2787,(R (R Z6832 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z724,Z4071,Z724,Z724⟩,⟨(R u124 Z1458 124),Z5267,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2212 u44 44),Z6222,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3093 124),Z7091,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R Z3102 u108 108) 124),(R (R Z7121 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),Z4080,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z6244,Z2230,Z2230⟩⟩,⟨⟨(R Z165 u20 20),Z3335,Z7500,(R Z165 u20 20)⟩,⟨(R u84 Z1021 84),(R (R Z4407 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1645,Z5587,Z1645,Z1645⟩,⟨(R u109 Z2420 109),Z6462,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z343,Z3582,(R (R Z7670 u44 44) u108 108),Z343⟩,⟨Z1169,(R (R Z4660 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1856,(R (R Z5813 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z6622,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3843,(R (R Z7825 u44 44) u108 108),(R Z507 u78 78)⟩,⟨Z1348,Z4854,Z1348,Z1348⟩,⟨(R u39 Z2000 39),Z6062,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6852,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3181,Z7230,(R u65 Z32 65)⟩,⟨(R u16 (R u14 Z790 14) 16),Z4198,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1500,Z5444,Z1500,Z1500⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6288,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3427,(R (R Z7546 u44 44) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1037 84),Z4479,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5648 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6506 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z364 16),Z3639,(R (R Z7712 u44 44) u108 108),(R u16 Z364 16)⟩,⟨Z1201,(R (R Z4719 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 Z1917 109),Z5899,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z6658,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z539,Z3880,Z539,Z539⟩,⟨Z1375,(R (R Z4899 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2074,Z6096,Z2074,Z2074⟩,⟨Z2946,(R (R Z6910 u44 44) u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3237,(R (R Z7277 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z904 u20 20),Z4232,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩⟩,⟨⟨(R u14 Z261 14),Z3496,(R (R Z7590 u44 44) u108 108),(R u14 Z261 14)⟩,⟨Z1105,Z4532,Z1105,Z1105⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z392,Z3713,Z7743,Z392⟩,⟨(R u84 Z1238 84),Z4779,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1951,Z5988,Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z6704,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z562,Z3994,Z562,Z562⟩,⟨Z1411,(R (R Z5008 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2144,Z6140,Z2144,Z2144⟩,⟨Z2997,Z6988,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3294,(R (R Z7346 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R Z957 u20 20),Z4334,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),Z5536,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z6426,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z296,Z3543,Z7638,Z296⟩,⟨Z1142,(R (R Z4575 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1821,(R (R Z5743 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6586,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z455,Z3763,Z7792,Z455⟩,⟨Z1309,Z4819,Z1309,Z1309⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨Z2770,(R (R Z6799 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z605,Z4042,Z605,Z605⟩,⟨(R u84 Z1447 84),(R (R Z5218 u56 56) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2185 u108 108),Z6186,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3037,(R (R Z7020 u44 44) u108 108),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3115 29) 45),Z7136,(R u65 Z20 65)⟩,⟨Z776,Z4095,Z776,Z776⟩,⟨(R u93 Z1488 93),Z5420,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6254,Z2235,Z2235⟩⟩,⟨⟨(R u84 Z173 84),Z3352,Z7512,(R u84 Z173 84)⟩,⟨(R u84 Z1025 84),Z4422,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1654,Z5601,Z1654,Z1654⟩,⟨(R u16 Z2445 16),Z6470,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R Z350 u103 103),Z3591,Z7681,(R Z350 u103 103)⟩,⟨Z1173,(R (R Z4679 u56 56) u120 120),Z1173,Z1173⟩,⟨(R Z1865 u108 108),(R (R Z5843 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2588 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3855,(R (R Z7831 u44 44) u108 108),(R Z511 u78 78)⟩,⟨Z1354,Z4859,Z1354,Z1354⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6864 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3201,Z7243,(R u1 Z37 1)⟩,⟨(R u16 Z794 16),Z4206,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1504 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6356,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3455,(R (R Z7550 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u84 Z1041 84),(R (R Z4498 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1727,Z5656,Z1727,Z1727⟩,⟨(R u49 Z2496 49),Z6524,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z369,Z3652,(R (R Z7717 u44 44) u108 108),Z369⟩,⟨Z1215,Z4736,Z1215,Z1215⟩,⟨Z1931,Z5939,Z1931,Z1931⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6666,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z544,Z3884,Z544,Z544⟩,⟨Z1383,Z4932,Z1383,Z1383⟩,⟨(R (R Z2081 u103 103) u120 120),Z6114,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2968 u60 60),(R (R Z6952 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3259,Z7310,(R u65 Z70 65)⟩,⟨(R u84 Z920 84),(R (R Z4239 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6394,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u14 Z265 14),Z3503,(R (R Z7605 u44 44) u108 108),(R u14 Z265 14)⟩,⟨Z1114,(R (R Z4539 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6560,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3721,(R (R Z7750 u44 44) u108 108),(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),Z4802,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1960,Z5996,Z1960,Z1960⟩,⟨(R u113 Z2720 113),Z6726,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,Z4006,Z567,Z567⟩,⟨Z1416,(R (R Z5025 u56 56) u120 120),Z1416,Z1416⟩,⟨(R Z2157 u44 44),Z6148,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,Z6996,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3302 124),(R (R Z7370 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u84 Z967 84),(R (R Z4356 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1593 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6436,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z300,Z3550,Z7651,Z300⟩,⟨Z1146,Z4595,Z1146,Z1146⟩,⟨Z1828,(R (R Z5749 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3774,(R (R Z7799 u44 44) u108 108),(R u14 Z466 14)⟩,⟨Z1317,Z4827,Z1317,Z1317⟩,⟨(R u39 Z1978 39),Z6034,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2780,(R (R Z6811 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4055,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1451,(R (R Z5243 u56 56) u120 120),Z1451,Z1451⟩,⟨Z2189,(R (R Z6206 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u124 Z3080 124),Z7028,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3141 93) 109),(R (R Z7152 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u16 (R u14 Z781 14) 16),(R (R Z4106 u56 56) u120 120),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1492 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2239 u108 108),Z6262,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z178,Z3359,Z7520,Z178⟩,⟨(R u84 Z1029 84),(R (R Z4453 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1658 u80 80),Z5608,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2456 u44 44),Z6478,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z354,Z3613,Z7692,Z354⟩,⟨Z1190,(R (R Z4694 u56 56) u120 120),Z1190,Z1190⟩,⟨(R Z1869 u108 108),(R (R Z5853 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2602 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z519,Z3868,Z519,Z519⟩,⟨Z1358,Z4869,Z1358,Z1358⟩,⟨(R u39 Z2035 39),Z6080,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2908 49),(R (R Z6868 u44 44) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3208,Z7261,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4212,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5466,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3465,Z7570,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4511,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,Z5662,Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6536,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3677,Z7729,(R u16 Z373 16)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4744,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1940,Z5962,Z1940,Z1940⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6678,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z548,Z3974,Z548,Z548⟩,⟨Z1394,(R (R Z4962 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2090 45),Z6122,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2976 124),(R (R Z6964 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3264,Z7318,(R u1 Z89 1)⟩,⟨(R u84 Z924 84),Z4251,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1565 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z6410,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z277,Z3528,(R (R Z7614 u44 44) u108 108),Z277⟩,⟨Z1125,Z4550,Z1125,Z1125⟩,⟨Z1800,Z5719,Z1800,Z1800⟩,⟨Z2522,Z6570,Z2522,Z2522⟩⟩,⟨⟨(R Z405 u80 80),Z3737,Z7767,(R Z405 u80 80)⟩,⟨(R u29 Z1267 29),(R (R Z4809 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1964,(R (R Z6003 u44 44) u108 108),Z1964,Z1964⟩,⟨Z2743,Z6743,Z2743,Z2743⟩⟩,⟨⟨Z573,Z4016,Z573,Z573⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5043 u56 56) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2170,Z6156,Z2170,Z2170⟩,⟨(R u124 Z3028 124),(R (R Z7009 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3314 u120 120),(R (R Z7381 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u84 Z972 84),Z4382,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1606,(R (R Z5568 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u45 Z2394 45),Z6444,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3569,Z7659,(R u39 Z320 39)⟩,⟨Z1152,(R (R Z4607 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1837,(R (R Z5784 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3797,Z7811,(R u14 Z478 14)⟩,⟨Z1323,(R (R Z4834 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u39 Z1984 39),Z6046,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2784 u120 120),(R (R Z6822 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4066,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),Z5262,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2209,Z6214,Z2209,Z2209⟩,⟨(R u124 Z3087 124),(R (R Z7061 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3158,Z7159,(R u65 Z28 65)⟩,⟨(R u16 Z785 16),Z4118,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1496 93),Z5436,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),Z6272,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z182,Z3375,(R (R Z7532 u44 44) u108 108),Z182⟩,⟨(R u84 Z1033 84),Z4463,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5634 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6496,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z359,Z3620,(R (R Z7705 u44 44) u108 108),Z359⟩,⟨Z1197,(R (R Z4714 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5864 u56 56) u120 120),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2612 113),(R (R Z6651 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,Z3876,Z531,Z531⟩,⟨Z1363,Z4887,Z1363,Z1363⟩,⟨Z2048,Z6088,Z2048,Z2048⟩,⟨(R u113 Z2933 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3232,(R (R Z7272 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4220,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5474,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z244,Z3489,Z7578,Z244⟩,⟨(R u93 Z1088 93),Z4519,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1753,(R (R Z5676 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z3688,Z7739,Z385⟩,⟨Z1230,Z4773,Z1230,Z1230⟩,⟨Z1947,Z5976,Z1947,Z1947⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6692,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z556,Z3984,Z556,Z556⟩,⟨Z1407,(R (R Z4998 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z6132,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),Z6977,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3280,Z7335,(R u1 Z99 1)⟩,⟨Z934,Z4318,Z934,Z934⟩,⟨(R u29 Z1569 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),Z6418,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z289,Z3538,Z7626,Z289⟩,⟨Z1136,Z4556,Z1136,Z1136⟩,⟨Z1815,(R (R Z5734 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2526 49),Z6578,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R (R Z7778 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z4814,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6010,Z1969,Z1969⟩,⟨(R Z2756 u56 56),Z6766,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4030,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1443 124),(R (R Z5053 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2180,Z6168,Z2180,Z2180⟩,⟨(R u124 Z3032 124),(R (R Z7016 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z7492,Z141⟩,⟨(R u84 Z1017 84),Z4402,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u16 Z1625 16),(R (R Z5577 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2398 45),Z6454,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z331,Z3575,Z7665,Z331⟩,⟨Z1158,Z4651,Z1158,Z1158⟩,⟨Z1848,(R (R Z5803 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3813,(R (R Z7821 u44 44) u108 108),Z499⟩,⟨Z1332,Z4842,Z1332,Z1332⟩,⟨(R u39 Z1994 39),Z6054,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u39 Z2801 39),Z6834,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z729 16),Z4074,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5273 u56 56) u120 120),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R Z2213 u44 44),Z6226,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 Z3096 124),Z7099,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37233 ok37233)
