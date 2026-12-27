import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 7231952429390097743908) (lf 57349)) (node (lf 1351717) (lf 123156241842240) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9298122870339612098590) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 16846225512) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3539285) (lf 134153707094086) (lf 110510650499205)) (node (lf 96218744414351) (lf 1135039060579942512) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 117659421818926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960523) (lf 7231862342004387381256) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973581) (lf 107212047908880) (lf 8707908145663846449220) (lf 1140973581)) (node (lf 135802102669463) (lf 8265096187314162008080) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1008922871206674496) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 6051171644292049518604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782145171) (lf 1008895937332641822) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 8265105201110486532124) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 139653010145376) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 7305649324896429572116) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3506477) (lf 8781623046772594769956) (lf 1597579)) (node (lf 1035927981061849222) (lf 963880282359513160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 98967589650476) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 891820488761327684) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3375457) (lf 134155988795496) (lf 42334217805837)) (node (lf 16308920467) (lf 85771570872336) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 8265042163909842763828) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 107761266884616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 1134986279256612880) (lf 9003056051943247773766) (lf 1204243)) (node (lf 12416639157) (lf 7822131141761518780444) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 1144046255204073536) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 129751768203276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165137297544) (lf 94568939257900) (lf 101165137297544) (lf 101165137297544)) (node (lf 8657575993) (lf 8855211861385427648542) (lf 8657575993) (lf 8657575993)) (node (lf 16980386013) (lf 1044920334828765192) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 6789140491931134230550) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 140748629475366) (lf 11074117765)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 7896125292435443646508) (lf 1679563) (lf 1679563)) (node (lf 7449944167) (lf 1130522267014070342) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 3408241) (lf 9445615772429915291704) (lf 112711552966797)) (node (lf 134702322573477) (lf 9371720687753653223440) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 918834384642506806) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 954848888547205148) (lf 1153056753127964752) (lf 14295408787)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 138551887888456) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386390102) (lf 6051207674188580175886) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 846763051944411276) (lf 95668450885678) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 8264961087021922041886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 882786895388696596) (lf 15101321431) (lf 15101321431)) (node (lf 1157564759124345056) (lf 127553416003606) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 118759604551736) (lf 10134560903)) (node (lf 130303739125901) (lf 1144031966183538774) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 7896017207143898185774) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 3359103) (lf 8560181070686570725444) (lf 87420906365063)) (node (lf 31339772796967) (lf 918813493921579024) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 9298167919530025418806) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 1044909887320621064) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832446984211) (lf 774706001822973982) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074925) (lf 963856087936139292) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 117661971955796) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 134149948997646) (lf 2089211) (lf 2089211))) (node (node (lf 6509813789) (lf 12080144436) (lf 6509813789) (lf 6509813789)) (node (lf 98531217821732469624815622) (lf 109961766567966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471084095537232) (lf 1130522264866586662) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178761) (lf 7969741127546529169444) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 131954482479168) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 9298167906335885885470) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 16846274670) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3490135) (lf 15570108496) (lf 1138699)) (node (lf 1071961176664260774) (lf 16913031292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13624729743) (lf 9298167915131978907694) (lf 13624729743) (lf 13624729743)) (node (lf 9224444023324234301610) (lf 9002749773083725561864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957263) (lf 918841536031588368) (lf 9076897070334237114436) (lf 5435957263)) (node (lf 135801968320663) (lf 123154966773776) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 1144030862041055296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753663525096) (lf 90169349013516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118209782145159) (lf 1080971123556745246) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 9298167905236374257692) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 9372081028500401651824) (lf 6510321749) (lf 6510321749)) (node (lf 70927023792239) (lf 9932767252) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 9076843009546522525732) (lf 1409359877)) (node (lf 7046750245) (lf 13423370312) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147913) (lf 100067101294636) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 138001863278660) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 3490145) (lf 134156257230956) (lf 112709673787531)) (node (lf 31339638579221) (lf 7526983229984559317008) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 112162266251316) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091597) (lf 127552476479496) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161191059) (lf 1144021517400522768) (lf 1044953867785797712) (lf 14161191059)) (node (lf 499739) (lf 9297870667660967264284) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 7822338331533634011208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 7231952416195958210572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118759605059720) (lf 918828892922937388) (lf 118759605059720) (lf 118759605059720)) (node (lf 614467) (lf 8264925058224903012382) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 16845471756) (lf 14832803997) (lf 14832803997)) (node (lf 70927023841345) (lf 8560027923010472411158) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 9002839861568947552294) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1008922875703066708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663115) (lf 8265096202707324796972) (lf 1663115) (lf 1663115)) (node (lf 7986864231) (lf 1130534361642156102) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582794) (lf 3211639) (lf 1062950674377605176) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 95667175669776) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 12214337590) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194347) (lf 8707745983091911983112) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 1008895937198424092) (lf 9445795934007196483672) (lf 10537312389)) (node (lf 1466539) (lf 7822230220953321111580) (lf 1466539) (lf 1466539)) (node (lf 15101272279) (lf 8855392030659290234956) (lf 15101272279) (lf 15101272279)) (node (lf 140204310323415) (lf 7231862345302922264590) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8117414155484147122316) (lf 11677491246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 918821190502973470) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827031) (lf 16845553686) (lf 1827031) (lf 1827031)) (node (lf 141304291786976) (lf 8560172038198548529174) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 140749837434936) (lf 11208351879)) (node (lf 846771849111306380) (lf 15033172035) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 8264961095818015064110) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 1153055653616320539) (lf 7584161865) (lf 7584161865))) (node (node (lf 10671497359) (lf 3473791) (lf 9445624786226239815748) (lf 10671497359)) (node (lf 65424767508503) (lf 9664200720) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 139650191573046) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913489) (lf 1152996279988125704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777044238822162438) (lf 810734798842003486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 1144000075715313692) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 139652204838996) (lf 1827037) (lf 1827037)) (node (lf 70926889558125) (lf 891790796914212878) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362313745) (lf 1008906378532118582) (lf 4362313745) (lf 4362313745)) (node (lf 127008023060679) (lf 8265060166213724373022) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958095064) (lf 12349300792) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195149) (lf 9445480653445977653284) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 7305793448880598712356) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1597504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 138549069316126) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 16510050422) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3277145) (lf 16509747280) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1144052852273938499) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122059348295822) (lf 139649654702126) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722466349) (lf 7231871349203642138632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435957257) (lf 963877532305375248) (lf 1062958370958999622) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 9298239956233342550032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 1135024762163740736) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 7969732107153134878732) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563860629) (lf 1134996726899245086) (lf 14563860629) (lf 14563860629)) (node (lf 12819292335) (lf 9372026939125384740892) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 10402988040) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 882786896194338836) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 107763280150566) (lf 4630618117)) (node (lf 3825508361) (lf 1008918473160097827) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906121) (lf 1008900880973955116) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3178857) (lf 140753461313646) (lf 95117487743109)) (node (lf 31339638464533) (lf 86871082516496) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226405969936) (lf 9298122882434240004148) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104127590573) (lf 135249057988616) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 1062977062656868432) (lf 7748434236364146507923)) (node (lf 516123) (lf 7822194192156302082076) (lf 516123) (lf 516123)) (node (lf 1777753) (lf 8265096218100487585864) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 8707754992490189996044) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286299) (lf 1008900885470511148) (lf 1286299) (lf 1286299)) (node (lf 1663171) (lf 7379508364282998194206) (lf 1663171) (lf 1663171)) (node (lf 9298167940976408625308) (lf 1130531059214909452) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889525345) (lf 9076536757075279380502) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 1107976775717748774) (lf 2617319431)) (node (lf 59926403915789) (lf 14227767363) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 9298122878036193493036) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040927463) (lf 138003205521488) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3219847) (lf 9002983986652628320312) (lf 25840603766799)) (node (lf 134702322458773) (lf 98965710602256) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 109963377180726) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 891787498379329544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408773) (lf 10940022812) (lf 9076897090125446414440) (lf 14295408773)) (node (lf 2056363) (lf 7527091322972686172188) (lf 2056363) (lf 2056363)) (node (lf 14564368585) (lf 8855446073854818779212) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280365782) (lf 9002749776382260445198) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 105014031999119) (lf 98966985769012) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172896167502018) (lf 1080950779504230430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 11006861348) (lf 1826975) (lf 1826975)) (node (lf 3219847) (lf 8707754997987748134934) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 127556503011396) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 1135030264486920288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1008901980485582894) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 8559928836122088685576) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222795) (lf 878287698908119056) (lf 1098986069003206724) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 7896107262643771342864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 1144024264971190336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084153425) (lf 9445705818034183798792) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14429642899) (lf 900806791724818462) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 7896125283639350624284) (lf 16980091061) (lf 16980091061)) (node (lf 1810587) (lf 131955757547606) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672121417788) (lf 1062927584633421838) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1297089471254331408) (lf 109955995164736) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 8486466154191170060422) (lf 9371864810638310735902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140752589652184) (lf 13288824902) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244303) (lf 11006509092) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 8560181053094384680996) (lf 1335431)) (node (lf 127005875364007) (lf 139646432993344) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 7527082324569524437036) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 17181925504) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3440987) (lf 134154915053656) (lf 1155085)) (node (lf 12148170899) (lf 7379400270195359711248) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 954862082686713908) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091627) (lf 8707610875103090622472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79724123619464) (lf 9663963152) (lf 8560262136579375169606) (lf 79724123619464)) (node (lf 35737953558581) (lf 6346391615862070296604) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1135030259721961536) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 107761535320076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416360585) (lf 1144021518340046878) (lf 12416360585) (lf 12416360585)) (node (lf 17114325167) (lf 774706001621647390) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 1130512367248523272) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 1098959680724140052) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 127554489745446) (lf 10000343173)) (node (lf 1333122668064718884) (lf 1080976073842098252) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 8560262138234951729288) (lf 1144008871808335916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1107993268392067099) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3211631) (lf 882806687403638840) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 8264916043329066860560) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 131953475846196) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 7969822176946659196936) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981046450943836164) (lf 85766403784732) (lf 1099008059235991632) (lf 10182981046450943836164)) (node (lf 1548467) (lf 94568469331996) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 123158724870216) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 1152998479011381260) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 98966650126366) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338079) (lf 1130533258372415502) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002353) (lf 107762206408726) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 9445777892120896274470) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 14362632278) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710733) (lf 9371954890327439704108) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 1044953871208480856) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448981879765196806) (lf 3441021) (lf 9445831945212029468728) (lf 9961448981879765196806)) (node (lf 9002839869819446395028) (lf 100065222246416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 8265105215404137693238) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718443) (lf 9002902895471056437256) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136348821) (lf 1144003926019784732) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575925) (lf 100066027552796) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 131955086458956) (lf 761939) (lf 761939)) (node (lf 1144050110474928310) (lf 107761669537806) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 999903581552459918) (lf 963869282075697204) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 7527172388865490616350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 70925010280529) (lf 11141341222) (lf 70925010280529) (lf 70925010280529)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9731907719) (lf 3375445) (lf 140750642741316) (lf 9731907719)) (node (lf 61026049777679) (lf 16107462768) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 8265042160611307880494) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957033582792) (lf 8707538817509052563464) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11745353871) (lf 774698305241579536) (lf 8707836088069808390212) (lf 11745353871)) (node (lf 101717107957927) (lf 8855355968876922372112) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 13690830912) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 9445777875628221857800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 918821190502998046) (lf 12282159239) (lf 12282159239)) (node (lf 1135011022027194524) (lf 9298077833243826683932) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1826971) (lf 131956428636256) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 6051207677487115059220) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351843) (lf 116553870237760) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 9298113863140357341214) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 2056272) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 130852890460196) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 7305739405685070168100) (lf 90119)) (node (lf 3557138469) (lf 123151745310784) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745223) (lf 9371909846634584522782) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 15838961772) (lf 1925351) (lf 1925351))) (node (node (lf 13490004101) (lf 3359063) (lf 135253218738246) (lf 13490004101)) (node (lf 131403384971407) (lf 1144046259834699888) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 9371909855430677545006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 7969732104954111623176) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 900799095143686160) (lf 9003056050843736145988) (lf 44531361898509)) (node (lf 135801968418983) (lf 116557896908816) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 1080980466318344256) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 78074720927756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615985488007) (lf 1008893184392585246) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523358271) (lf 117658213859356) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 9372081019704308629600) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 7969732111551181389844) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 9076770951952484466724) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 9297969755648862617644) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 891820486613844036) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 135255500439656) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 9371648630159615164432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 109963242962996) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 108860778528776) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 1135014318145765392) (lf 9076843028238220197958) (lf 1543675923)) (node (lf 12416630964) (lf 8264852999531353325596) (lf 12416630964) (lf 12416630964)) (node (lf 135804116066455) (lf 16912449600) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 134149814779916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118757323341960) (lf 94562496806956) (lf 118757323341960) (lf 118757323341960)) (node (lf 11806492703664705601592) (lf 94568603549726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101304989) (lf 1130531058946473992) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 7231862349700968775702) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 7305739406784581795878) (lf 13221601413)) (node (lf 15772000427) (lf 1144026466477916236) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 8265060173910305767468) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 1044943975603830854) (lf 7986815079) (lf 7986815079))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 9076689898154307928120) (lf 6346382602072256233604)) (node (lf 134702322573461) (lf 6715398548333900709904) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 954863182198341686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 882780299124572168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626131) (lf 954870333855924252) (lf 8707908156658962727000) (lf 99516339626131)) (node (lf 1564843) (lf 95667980976156) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 139651399532616) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421719) (lf 6125057700878335901710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 990878240020267148) (lf 107214061174830) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 100066161770526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 81369229385748) (lf 1843423) (lf 1843423)) (node (lf 141304291885296) (lf 140747555733526) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 127555697705016) (lf 11208302727)) (node (lf 130304812884133) (lf 1080987066810892384) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 8264952088618760306734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3383707) (lf 8707755023276515573828) (lf 96216999387271)) (node (lf 65424767508531) (lf 954842291477413904) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771141) (lf 9371954895824997842998) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 1062924286098538504) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 1008892084880932892) (lf 4094074909) (lf 4094074909)) (node (lf 778267) (lf 123159530176596) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 135249460641806) (lf 2056435) (lf 2056435))) (node (node (lf 4362330129) (lf 1144013269854871604) (lf 4362330129) (lf 4362330129)) (node (lf 14430052551) (lf 9371846796239801221150) (lf 14430052551) (lf 14430052551)) (node (lf 141302345490649) (lf 1044926383417786406) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 9002839860469435924516) (lf 1106053)) (node (lf 1026919682631049378) (lf 524323) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 9371954882630858309662) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 16375832692) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3539287) (lf 15838576720) (lf 1006739467)) (node (lf 1071952929991475342) (lf 17046986878) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907023) (lf 9371954891426951331886) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 9445471630853560107016) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 954842291477438480) (lf 9445831951809099235396) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 9298167898639304491024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1008923970718318656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 6789140486433576091660) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 9371954881531346681884) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 139654889193596) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634747966) (lf 118757188632596) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 9445777891021384646692) (lf 4630585349)) (node (lf 3825524745) (lf 954875276826345539) (lf 3825524745) (lf 3825524745)) (node (lf 128107668906181) (lf 918828887084367916) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 972885277557686299) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3514795) (lf 135255768875116) (lf 95118293049483)) (node (lf 64325255864371) (lf 7822131135164449013776) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192721) (lf 9298077846437966217268) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 1062968266563715152) (lf 12013723795)) (node (lf 1007677) (lf 6715389547731715719196) (lf 1007677) (lf 1007677)) (node (lf 9076770979996205891734) (lf 8855355999663247949896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664330421) (lf 8707691942095406694412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118759605043336) (lf 918841537910636588) (lf 118759605043336) (lf 118759605043336)) (node (lf 680003) (lf 95668115193886) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 1130512367516958732) (lf 16980353229) (lf 16980353229)) (node (lf 70927023743073) (lf 8707601875600417259542) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 9445561719338782097446) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1008922871206674499) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 116559775957036) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 1098979471933440056) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 9371729694952907980816) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 1135007169977516086) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 9002893888271801679880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147990677) (lf 1008913529384468508) (lf 9445831962804215513176) (lf 12147990677)) (node (lf 1466523) (lf 8264952078723155656732) (lf 1466523) (lf 1466523)) (node (lf 14564384969) (lf 116561923440716) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323383) (lf 7305649321597894688782) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 1144009973803499566) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 954849988058808350) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587351) (lf 747687708499165220) (lf 17114587351) (lf 17114587351)) (node (lf 141304157569248) (lf 8707745990788493377558) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 108864805060676) (lf 13355835527)) (node (lf 1062952877763674276) (lf 15033983072) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 100067235512366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960349040712) (lf 76974940848136) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745239183) (lf 3506559) (lf 972885277557784644) (lf 11745239183)) (node (lf 30239992635415) (lf 1134986279256588304) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 1008916274136809536) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084186217) (lf 8560262102494514708488) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10256777044239291965446) (lf 89620801388574) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 7527172387765978988572) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 8855446079352376918102) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658419804) (lf 8707754993589701623822) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509797393) (lf 12215148598) (lf 6509797393) (lf 6509797393)) (node (lf 118210990497927) (lf 8855355976573503766558) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564942040) (lf 16845832248) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244301) (lf 101166076067876) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 7969876235535350530084) (lf 1597573)) (node (lf 1368103) (lf 138546787147840) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 139648580960286) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 16846340214) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3342681) (lf 17180917840) (lf 11476787339)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 130855441318030) (lf 8264961099116549947444) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792233005) (lf 747672310303211528) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 1098987168514834502) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 138548129792016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 1144031961552699456) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 8560027917512914272268) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376969) (lf 1134993975838007326) (lf 12416376969) (lf 12416376969)) (node (lf 12819292319) (lf 138548935098396) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 16845438984) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953199) (lf 8560172037099036901396) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 108862791794726) (lf 4630683653)) (node (lf 7046897701) (lf 1008918477656555596) (lf 7046897701) (lf 7046897701)) (node (lf 1044953874296258756) (lf 1080958476085624876) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3211625) (lf 135256305746036) (lf 112709673787525)) (node (lf 64325255864357) (lf 774698305040252944) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078722576) (lf 8855446060660679245876) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104127393965) (lf 140746616209416) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1099005860212703312) (lf 1220629)) (node (lf 417835) (lf 7895981168451274506268) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 116561655005256) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 972854491232206860) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302683) (lf 1008900880973979692) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 7527082316872943042590) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 1130533258238197772) (lf 1826911) (lf 1826911)) (node (lf 70926889525313) (lf 9445471638550141501462) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8560262118987189125158) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 1135023662652096579) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388921869) (lf 8855446056262632734764) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 127553751547984) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 8707908139066776682552) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 819734301314039824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 8265060179407863906358) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114734831) (lf 7969885227341442498568) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295670933) (lf 10469531676) (lf 9445831971600308535400) (lf 14295670933)) (node (lf 2056347) (lf 7822239228152575868956) (lf 2056347) (lf 2056347)) (node (lf 15101272265) (lf 123158993305676) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365750) (lf 9076536752677232869390) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 855771350710796430) (lf 98960543318068) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 10603724830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 16845668388) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 1044917583902015510) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3178833) (lf 129755526299716) (lf 1122313)) (node (lf 1062952877763625100) (lf 1144037461594194016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 11677466670) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957033582820) (lf 8707502788712033533960) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96217938911367) (lf 734173610343907344) (lf 1107993268392165444) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 8265042144118633463824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 954875276826345536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577380161132323242064) (lf 8707908112678497615880) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10671546503) (lf 900806791725080606) (lf 10671546503) (lf 10671546503)) (node (lf 12684992669) (lf 8265060165114212745244) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 9372026971011221946454) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 1107963581578215438) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297089473536049168) (lf 112161125400640) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1646665) (lf 8265096195010743402526) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 16845946950) (lf 843877) (lf 843877)) (node (lf 3260687) (lf 118758262374436) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 9076689887159191650340) (lf 1597575)) (node (lf 819750800901554310) (lf 139651063988288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 7896017206044386557996) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3473755) (lf 140751984918616) (lf 24740957921293)) (node (lf 16308936883) (lf 7526974222785304559632) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 963869282075672628) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 9002758780282980319240) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731948684) (lf 10939924496) (lf 8707836089169320017990) (lf 9731948684)) (node (lf 3825655861) (lf 6641539521041959993372) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1144037459110920256) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157))) (node (node (lf 14563844233) (lf 810742501865848876) (lf 14563844233) (lf 14563844233)) (node (lf 17114325151) (lf 7527046288075924013086) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 85221278613512) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106302) (lf 1107966880113098772) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 129753513033766) (lf 11074084997)) (node (lf 1400875) (lf 13690830915) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 8265042159511796252716) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15369543845) (lf 1153029265336860699) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3285391) (lf 7969876246530466807864) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 8855211853688846254096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 9298239976024551850036) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 8560117987306438590472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645083369476) (lf 107212853215260) (lf 1153051255569743952) (lf 10182981059645083369476)) (node (lf 1548459) (lf 6715398554930970476572) (lf 1548459) (lf 1548459)) (node (lf 1549287205854937160) (lf 9298167929425630068808) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975260759) (lf 8707836057283482812428) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1946329101) (lf 1135014320024813612) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115943860034904130) (lf 819741997895434270) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002337) (lf 108861718052886) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 107764488110136) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 14362001475) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162629) (lf 131952938975276) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 1130531064315183192) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 3473789) (lf 9445840952411284226104) (lf 87420906365067)) (node (lf 9002857884217955877012) (lf 9297978747454954586128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 117659958689846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718439) (lf 9076689871766028861448) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 1144000075715338268) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575917) (lf 900805692213428252) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 138552156323916) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 9530114062) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 1008905279020490804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 7896107270340352737310) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 16845684774) (lf 6510288977) (lf 6510288977)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 13288210502) (lf 110510650499207)) (node (lf 11142112669538808283150) (lf 16107044931) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062970472097464516) (lf 109962840309806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957033566408) (lf 6125057697579801018376) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 6420178585566483398790) (lf 810727102260609040) (lf 9002983993249698086980) (lf 6420178585566483398790)) (node (lf 105015777091751) (lf 112159850332176) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1135019264605519936) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 9445795890026731372552) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642887) (lf 918841536971112478) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 7896161312436369653788) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9298240000213807661152) (lf 1728715) (lf 1728715)) (node (lf 139104664527069) (lf 6125057704176870785044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368227) (lf 116561319460928) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 8265105202209998159902) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 14496784472) (lf 1925349) (lf 1925349)) (node (lf 3162391) (lf 134151425392676) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 7969822192339821985828) (lf 155655)) (node (lf 99517413499013) (lf 123158389325888) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 8855446048566051340318) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 16846258284) (lf 1990887) (lf 1990887))) (node (node (lf 13490069641) (lf 3408215) (lf 140750776959046) (lf 13490069641)) (node (lf 131403384938639) (lf 16912769148) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097415308) (lf 8855446057362144362542) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 900827137522073616) (lf 9076843027138708570180) (lf 1140973577)) (node (lf 135801968418967) (lf 8265105194513416765456) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 14227767360) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663541484) (lf 6051207673089068548108) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118208171532423) (lf 1008913529518686238) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 8855446047466539712540) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 138554572243056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 8560027921910960783380) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3457327) (lf 8707908128071660404772) (lf 1089541)) (node (lf 3825524773) (lf 13423108168) (lf 3825524773) (lf 3825524773)) (node (lf 128107668906183) (lf 819749694476828716) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 3440993) (lf 140753058660456) (lf 86321394720907)) (node (lf 1482805) (lf 711647910256951312) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 7896125296833490157620) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 9127460872) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 1144003925214478352) (lf 9445777909713082318918) (lf 10134659219)) (node (lf 516157) (lf 8855148809891132719132) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 17046683712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706483601589) (lf 135249326424076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118759605059732) (lf 107213926957100) (lf 118759605059732) (lf 118759605059732)) (node (lf 565315) (lf 9297933719155262193694) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1130533257969762312) (lf 14832804045) (lf 14832804045)) (node (lf 70927023841393) (lf 7305649325995941199894) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8560118003799113007142) (lf 11074183301)) (node (lf 11745452171) (lf 1144026463994478659) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 112161729380396) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 9445624779629170049080) (lf 7526974222789667537028)) (node (lf 103916265447589) (lf 783705504295010320) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 963870381587300406) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 7969876220142187741192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670547) (lf 963856087936163868) (lf 9003056061838852423768) (lf 117108525670547)) (node (lf 1564827) (lf 810733699129049116) (lf 1564827) (lf 1564827)) (node (lf 14564384981) (lf 7896161338824648720460) (lf 14564384981) (lf 14564384981)) (node (lf 140204310421687) (lf 90169483231246) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282651873428) (lf 1008901984982138926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747322053) (lf 9297978755151535980574) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114603743) (lf 1130533258775068692) (lf 17114603743) (lf 17114603743)) (node (lf 141304291885280) (lf 7305793441184017317910) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 130854232637496) (lf 13355786375)) (node (lf 130303739076749) (lf 1080987068958376032) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 98967723868206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 1130537662458789992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956871) (lf 3408255) (lf 9002902928456405270596) (lf 9731956871)) (node (lf 31339772698647) (lf 1008885487811166224) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 131953610063926) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 1098953083654373384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256632915856606773254) (lf 783715955963707422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107765) (lf 10469507100) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 131955623329876) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 140747018862606) (lf 2056427) (lf 2056427))) (node (node (lf 6509813777) (lf 100066497396790) (lf 6509813777) (lf 6509813777)) (node (lf 15503794375) (lf 7822338308443889827870) (lf 15503794375) (lf 15503794375)) (node (lf 141302345474265) (lf 1130533259983028262) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 8707610890496253411364) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 9076626836764408348708) (lf 1138821)) (node (lf 1026915284114751620) (lf 1335360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 131951999451166) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 16846323828) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3178841) (lf 15972810832) (lf 9597722763)) (node (lf 1071961176664260750) (lf 17046683715) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 131953073193006) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930637) (lf 91268592222216) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 972886377069412422) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 9371954874934276915216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 1080981565829988416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896691) (lf 7231862344203410636812) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659209) (lf 10603749406) (lf 10134659209) (lf 10134659209)) (node (lf 8523341871) (lf 131951865233436) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 738675560167014408) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634616894) (lf 140747421515796) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 9445831934216913190948) (lf 1409392645)) (node (lf 7046897703) (lf 954875284275494988) (lf 7046897703) (lf 7046897703)) (node (lf 119310502109321) (lf 954857684640202796) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 972885279906660420) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3195235) (lf 140753327095916) (lf 112710479093899)) (node (lf 29140480991253) (lf 7895918111459421437968) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755400) (lf 116560312827956) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057627309) (lf 130851011411976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 1098997064119550032) (lf 14161207443)) (node (lf 516147) (lf 774704902110019612) (lf 516147) (lf 516147)) (node (lf 9076798002144061472918) (lf 112163608428616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134705544077493) (lf 7969876222341210996748) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 237595) (lf 954857684640227372) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 9371729702649489375262) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 972862741059141644) (lf 14832738461) (lf 14832738461)) (node (lf 70927023743041) (lf 8781388851895389683734) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 882796791798988838) (lf 1006706695)) (node (lf 24741897609229) (lf 1080980466318344259) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8265105209906579554348) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 1153059506604736582) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 1107986671322398776) (lf 7527046286980976582788)) (node (lf 134702591025301) (lf 810727102059282448) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 1144014369366474806) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735783) (lf 9076680864566774104072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295474325) (lf 1080949679992627228) (lf 9445840970003470270552) (lf 14295474325)) (node (lf 2056371) (lf 98966515908636) (lf 2056371) (lf 2056371)) (node (lf 123709622493385) (lf 9298113888429124780108) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310192311) (lf 7969732108252646506510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080563215) (lf 1144021519413788718) (lf 2080563215) (lf 2080563215)) (node (lf 125908377247941) (lf 963857187447767070) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 11006148635) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 891795194960723990) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3440973) (lf 13153992772) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1135030262339436640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 954858784151830574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 8707493781512778776584) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911371) (lf 3539327) (lf 1044942872669454404) (lf 96217938911371)) (node (lf 65424633258023) (lf 1143993478645547024) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 13422362688) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695761) (lf 8707836055084459556872) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 86865915412510) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 109961632350236) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 123159664394326) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658419772) (lf 9002902898769591320590) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092317) (lf 12214362166) (lf 6510092317) (lf 6510092317)) (node (lf 15503909063) (lf 112160789856286) (lf 15503909063) (lf 15503909063)) (node (lf 140752589668572) (lf 13154607172) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162383) (lf 107763145932836) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 8560172045895129923620) (lf 1138823)) (node (lf 3691372583) (lf 138551552344128) (lf 3691372583) (lf 3691372583)) (node (lf 57730333810761) (lf 9372080983420424912926) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 17180917787) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3359067) (lf 127557845188696) (lf 13624270987)) (node (lf 3691421747) (lf 5829873768000938803216) (lf 3691421747) (lf 3691421747)) (node (lf 130856783528078) (lf 100067638165556) (lf 130856783528078) (lf 130856783528078)) (node (lf 110016824881924623630434348) (lf 7969741112153366380552) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 79724123619464) (lf 1008885487811190800) (lf 1107994367903793222) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 139647641436176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1080987063388209216) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 91268860657676) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563860617) (lf 1135014319085289502) (lf 14563860617) (lf 14563860617)) (node (lf 17114325175) (lf 139648446742556) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 828747552714588168) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953151) (lf 9076689878363098628116) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 11140726822) (lf 4630814725)) (node (lf 7046733833) (lf 1008918473160097859) (lf 7046733833) (lf 7046733833)) (node (lf 972888033719779464) (lf 11543248940) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676901) (lf 1130533261996294212) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3228009) (lf 140753863966836) (lf 95118293082253)) (node (lf 64325255864341) (lf 7527046280379342618640) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 7231952413996934955016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 1108013059601662032) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 8264916049926136627228) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603593) (lf 8265105225299742343240) (lf 48934106603593) (lf 48934106603593)) (node (lf 1103514964915290292) (lf 1044912086343876620) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 1080971124496269356) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 8264952079822667284510) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 10403037198) (lf 6510338135) (lf 6510338135)) (node (lf 70926889394241) (lf 91269531746326) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 8707908129171172032550) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 1144030862041055299) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551710789) (lf 123156845821996) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 138004279394384) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961376916589078724614) (lf 3391869) (lf 9003056044246666379320) (lf 9961376916589078724614)) (node (lf 9002857885867424759972) (lf 7822239221555506102288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 112162400469046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 8560181037701221892104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626117) (lf 13087506460) (lf 9445831973799331790956) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 7896026204447548293148) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905638600) (lf 9298167931624653324364) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280234678) (lf 91268994875406) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999886538786652302) (lf 107214463828020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 1134993975837982750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1062931982679932950) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4899086345) (lf 3211601) (lf 134153572876356) (lf 4899086345)) (node (lf 1433647) (lf 1144037459110920259) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1135002771931004974) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461640) (lf 9076437670186895654920) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480967) (lf 711647910458277904) (lf 1153029265336959044) (lf 10671480967)) (node (lf 93696104703966975552176150) (lf 109960827043856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 963882476215304256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577380161132323209296) (lf 9003056017858387312648) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 8855355975473992138780) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 138552827412566) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 9445777878926756741134) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 112155286855744) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 8855392005370522796062) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 655387) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 127554355527716) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3440941) (lf 8560262117887677497380) (lf 1204363)) (node (lf 1035927981531652258) (lf 918844288233209928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99135754527527676485861384) (lf 8264952087519248678956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 138001057972280) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3490139) (lf 129757942218856) (lf 42333143965709)) (node (lf 12282388627) (lf 7822122127965194256400) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 1008905279020466228) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 9445480638052814864392) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731948680) (lf 9664225296) (lf 9002983994349209714758) (lf 9731948680)) (node (lf 4362543159) (lf 711654507326717980) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 16107044928) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 9395896332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14564139157) (lf 810742495423397932) (lf 14564139157) (lf 14564139157)) (node (lf 1144019320927797406) (lf 7822194193255813709854) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305045) (lf 137997836746760) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 6125057705276382412822) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 134151559610406) (lf 13221568645)) (node (lf 3154485291) (lf 13691805772) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 109962706092076) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9003074085041038983332) (lf 108862053679174) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093893) (lf 3342703) (lf 8707746009480191049784) (lf 112710479093893)) (node (lf 93091568025198314593222676) (lf 94567664025616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 138550545711156) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 9002839845076273135624) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312403) (lf 900805692213452828) (lf 1108019656671526992) (lf 10537312403)) (node (lf 1548443) (lf 783712101364776988) (lf 1548443) (lf 1548443)) (node (lf 1549291054346977352) (lf 9371954905720602493000) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826975162455) (lf 8707908114877520871436) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 85837127663780156267462668) (lf 1144008871808360492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926090784102505085681668) (lf 7379517371482252951582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054815) (lf 10403086356) (lf 6376054815) (lf 6376054815)) (node (lf 141304358904033) (lf 10066984982) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 108863999754296) (lf 4765048839)) (node (lf 95119232770189) (lf 1135024762163740739) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 138550008840236) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 1130533263338471512) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 3506557) (lf 891820483728162884) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 9371765723749927010320) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 8855446061760190873654) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911023) (lf 9445624753240890982408) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 1144021518205829148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 918820090991345692) (lf 4362575901) (lf 4362575901)) (node (lf 761883) (lf 139651667968076) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 118756785979406) (lf 1040507) (lf 1040507))) (node (node (lf 2080612369) (lf 1080962874132160564) (lf 2080612369) (lf 2080612369)) (node (lf 12027736550504451858498) (lf 8265042151815214858270) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8657838169) (lf 1130511269750145062) (lf 8657838169) (lf 8657838169)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004103) (lf 3424597) (lf 127556637229126) (lf 13490004103)) (node (lf 11142328850567594852390) (lf 16107724912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 990904631520952460) (lf 8265060175009817395246) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1925227) (lf 90169080578056) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 89619861864464) (lf 9076770969544670511172) (lf 1187857)) (node (lf 101717107859607) (lf 9298077826646756917264) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 1144026463994478656) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419363561) (lf 9445831918823750402056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429905047) (lf 954849988058832926) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 116558702215196) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 9372026976508780085344) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 90169885884436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400995) (lf 117653516083264) (lf 1400995) (lf 1400995)) (node (lf 48933703852103) (lf 8855401012569777553438) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 16846094424) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 135250937036836) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155659) (lf 3473693) (lf 8560118002699601379364) (lf 155659)) (node (lf 125906229436549) (lf 131948912074816) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 123155906297886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 15973179502) (lf 1892547) (lf 1892547))) (node (node (lf 900799099506311300) (lf 3424599) (lf 14496235600) (lf 900799099506311300)) (node (lf 855780147877691534) (lf 16912449603) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681671) (lf 123156980039726) (lf 16040681671) (lf 16040681671)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 918813493921603600) (lf 9445777908613570691140) (lf 44531361898505)) (node (lf 135802505322663) (lf 117657408552976) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 1135023662652096576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663541480) (lf 6125057699778824273932) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782210711) (lf 1080950779504255006) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 123155772080156) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 139654083887216) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 101165002326036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3375413) (lf 9003056033251550101540) (lf 872488965)) (node (lf 2617548809) (lf 13422362691) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125705) (lf 8264961094718503436332) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 107762542051396) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3473761) (lf 130857722298476) (lf 95117487743115)) (node (lf 31339638579237) (lf 7379409277394614468624) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 8855355988668131672116) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 118756383326216) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 1143993478645571600) (lf 9076897071433748742214) (lf 12013707411)) (node (lf 499755) (lf 86871887822876) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 1144052852273938496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461525) (lf 140746884644876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878684649324680) (lf 900814488306475052) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 581699) (lf 7895990176750040891422) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 10403020812) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841377) (lf 7969732112650693017622) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 8707691956389057855526) (lf 13221666949)) (node (lf 15771984011) (lf 963886881576763476) (lf 15771984011) (lf 15771984011)) (node (lf 1925323) (lf 7896161321232462676012) (lf 1925323) (lf 1925323)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046280383705464964) (lf 3195253) (lf 972878680488017976) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 8264925050528321617936) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 1008906378532094006) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735787) (lf 8560172030501967134728) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283283) (lf 963877533110681628) (lf 9003074076237361938520) (lf 117110136283283)) (node (lf 2056383) (lf 7379508363183486566428) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 8265096220299510841420) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805995245751) (lf 6789140487533087719438) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282651873420) (lf 1008901980485607470) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112713432342661) (lf 900806791725056030) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321375) (lf 10403102742) (lf 15101321375) (lf 15101321375)) (node (lf 1157564759124345056) (lf 882787995705966614) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 134152767569976) (lf 10134610055)) (node (lf 130304812884109) (lf 15033720928) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 819750793988456494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 1108013062084804712) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3441023) (lf 9076689904751377694788) (lf 96217938927759)) (node (lf 65424767508519) (lf 1080943082922835984) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 138550679928886) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1107960283043332104) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777031044682629126) (lf 878297595452440606) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 1134992876326354972) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 138552693194836) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072701) (lf 8707745986390446866446) (lf 2072701) (lf 2072701))) (node (node (lf 6510092319) (lf 954863182198366262) (lf 6510092319) (lf 6510092319)) (node (lf 13490512007) (lf 7896125284738862252062) (lf 13490512007) (lf 13490512007)) (node (lf 1153045214564942040) (lf 1130537658029604902) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178765) (lf 9002758795676143108132) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 9445561718239270469668) (lf 1204357)) (node (lf 1026919682161262724) (lf 548928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745221) (lf 9298239963929923944478) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 16509747227) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3211609) (lf 16375513168) (lf 11476770955)) (node (lf 1071961176664227982) (lf 17047249022) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528134) (lf 138550143057966) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930605) (lf 6789149491433807593480) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957261) (lf 963849490866397200) (lf 1044943972181082182) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 131951059927056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 14362001472) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 7305649320498383061004) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416376981) (lf 13087522846) (lf 12416376981) (lf 12416376981)) (node (lf 8523341855) (lf 9298239962830412316700) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 747682759421771784) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186097745982) (lf 828743700665794580) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 101166210285606) (lf 2483134469)) (node (lf 7046750217) (lf 963882476215304259) (lf 7046750217) (lf 7046750217)) (node (lf 128106595131529) (lf 963864884029161516) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1130522266879852612) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 3309923) (lf 134156391448686) (lf 86321394720901)) (node (lf 64324987412517) (lf 8264852992934283558928) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644407632368042000) (lf 117659824472116) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127590605) (lf 134149546344456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161436819) (lf 878296495806578716) (lf 1153040260453302352) (lf 14161436819)) (node (lf 516139) (lf 7527046286976412385308) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 9371864833728054919240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 8560172032700990390284) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 253979) (lf 963864884029186092) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 810734798640676894) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 1130522263121756172) (lf 16980353181) (lf 16980353181)) (node (lf 70927023611969) (lf 9002749780780306956310) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9076689888258703278118) (lf 1543577607)) (node (lf 59926403964965) (lf 14228414548) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921925) (lf 117659287601196) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 118757658394704) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3187075) (lf 1153022668267192376) (lf 1171471)) (node (lf 134702859460757) (lf 8264952072126085890064) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194343) (lf 9445615746041636225032) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925125) (lf 1080971123422527516) (lf 9445795942803289505896) (lf 12147925125)) (node (lf 1400987) (lf 819740898383806492) (lf 1400987) (lf 1400987)) (node (lf 15101272277) (lf 117661435084876) (lf 15101272277) (lf 15101272277)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572064459407374) (lf 819754099167117364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 1008893184392560670) (lf 117111747289221) (lf 117111747289221)) (node (lf 2089183) (lf 11007123492) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 8560181045397803286550) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 118760409858116) (lf 13355901063)) (node (lf 1062952877763674252) (lf 1135030259721961539) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 963865983540789294) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 78074452492296) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671480971) (lf 734172510832263184) (lf 1062957271447371844) (lf 10671480971)) (node (lf 65424633159703) (lf 7822320286348798918672) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 1135017065582231616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084186193) (lf 9002983960264349253640) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12282159251) (lf 107212987432990) (lf 12282159251) (lf 12282159251)) (node (lf 12685058205) (lf 7822338307344378200092) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 9298167937122211463254) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658288700) (lf 1044913185855504398) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092305) (lf 1135007169977540662) (lf 6510092305) (lf 6510092305)) (node (lf 14430036103) (lf 9298077834343338311710) (lf 14430036103) (lf 14430036103)) (node (lf 140752589668568) (lf 16845930564) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211535) (lf 108862657576996) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 7969885242734605287460) (lf 1204359)) (node (lf 100617059360903) (lf 139648916504640) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 8264925065921484406828) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876069) (lf 17181139072) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 129756868477016) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 702640711002193936) (lf 12282405043) (lf 12282405043)) (node (lf 130856783495310) (lf 918833285130879028) (lf 130856783495310) (lf 130856783495310)) (node (lf 110016824881924623227781164) (lf 8560036922513145774088) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 79724123619464) (lf 1080971122617221136) (lf 1153030364848586822) (lf 79724123619464)) (node (lf 1515577) (lf 9372080975723843518480) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 15033172032) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 7231871351402665394188) (lf 16309182643) (lf 16309182643))) (node (node (lf 14564139159) (lf 1144003926154002462) (lf 14564139159) (lf 14564139159)) (node (lf 12819226783) (lf 9372080982320913285148) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 1130511267736879112) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 1044916484390387732) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 118758396592166) (lf 9463472261)) (node (lf 7046897673) (lf 1008918479804039244) (lf 7046897673) (lf 7046897673)) (node (lf 1044945627757707400) (lf 1135001672419377196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 1098986069003108379) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 3195245) (lf 140753998184566) (lf 112710479126669)) (node (lf 64324987297813) (lf 7822194185559232315408) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 9371954894725486215220) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 828737103596027912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182836931262867980292) (lf 89620667170844) (lf 1153049056546455632) (lf 10182836931262867980292)) (node (lf 1564861) (lf 8855211860285916020764) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 117661166649416) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041811574325428) (lf 1098955282677628940) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269899) (lf 11543273516) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 8855247890182446678046) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523620447) (lf 882783600545136654) (lf 8523620447) (lf 8523620447)) (node (lf 70926084087873) (lf 101165136543766) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 9003056034351061729318) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 1008923970718318659) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 9298167914032467279916) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 138004547862608) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9445777902016500924472) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 8264961079325340647440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 116560447045686) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194287) (lf 8707754990291166740488) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 1135014318951071772) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 8264961085922410414108) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 9371954907919625748556) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 101164599672846) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459926) (lf 918833285130903604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 1144001175226941470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338137) (lf 1044925283906158628) (lf 6510338137) (lf 6510338137)) (node (lf 3350935) (lf 9445777883324803252246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 135253084520516) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 1144037463741677664) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1144009971319963694) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542600) (lf 8707529810309797806088) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222791) (lf 878288798419763216) (lf 8560262135479863541828) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 7822338300747308433424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1008918473160097856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577380161132188991568) (lf 9076842994153359736840) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14429708439) (lf 918823944785068062) (lf 14429708439) (lf 14429708439)) (node (lf 16980091037) (lf 112160655638556) (lf 16980091037) (lf 16980091037)) (node (lf 2056415) (lf 139652339056726) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 9445840929321540042766) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 319523) (lf 112163272884288) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 116558836432926) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 1269840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 129753378816036) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 8707836070477622345764) (lf 1335435)) (node (lf 1035923583015338118) (lf 954873077803057219) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 8855247897879028072492) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 1044936279022436408) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3318163) (lf 130857453863016) (lf 42334217707533)) (node (lf 16308953267) (lf 8264843985735028801552) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 12080119860) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639757) (lf 101164197019656) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731932296) (lf 13087408144) (lf 8707908146763358076998) (lf 9731932296)) (node (lf 4362543157) (lf 7526983236581629083676) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 1135039055815114816) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724904574675183108148) (lf 118756651761676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14564139145) (lf 878300894926897196) (lf 14564139145) (lf 14564139145)) (node (lf 4362575929) (lf 8264916051025648255006) (lf 4362575929) (lf 4362575929)) (node (lf 15101305037) (lf 972862740790706184) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 90170020102166) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 135251071254566) (lf 10000375941)) (node (lf 11745468587) (lf 1135019264605519939) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9298059827641410191404) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 138001997496390) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3375473) (lf 9002893914660080746552) (lf 112711552835717)) (node (lf 101716973740197) (lf 9297933711458680799248) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 139650057355316) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 9445561702846107680776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147925139) (lf 918841536836894748) (lf 1153055653616320592) (lf 12147925139)) (node (lf 2056381) (lf 7895990175650529263644) (lf 2056381) (lf 2056381)) (node (lf 1549291054346960968) (lf 131954818023496) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 69826975031351) (lf 6051198666989325418510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572181645) (lf 1144021519279570988) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 7527091324072197799966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523603999) (lf 16845537300) (lf 8523603999) (lf 8523603999)) (node (lf 141304224686305) (lf 118757322850326) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 12348686392) (lf 9597689991)) (node (lf 130303739125925) (lf 1144031961552699459) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 139649520484396) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 1130534362850115672) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3539325) (lf 7969885260326791331908) (lf 9731956875)) (node (lf 1499191) (lf 900799095143661584) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 123157516910646) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718383) (lf 972852292208951304) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 954848888547180572) (lf 8389140541) (lf 8389140541)) (node (lf 778323) (lf 8265105231896812109908) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 129751902421006) (lf 2072827) (lf 2072827))) (node (node (lf 4362330141) (lf 12080930868) (lf 4362330141) (lf 4362330141)) (node (lf 12027736542807803314182) (lf 8855337962174994251806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8657838161) (lf 137999850012710) (lf 8657838161) (lf 8657838161)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3473749) (lf 129755660517446) (lf 9731907717)) (node (lf 11142328850567594852366) (lf 1135039055815114819) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 116559910174766) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449976939) (lf 6789140484234552836104) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 79169334018064) (lf 9445705851019532632132) (lf 9346855575561)) (node (lf 135802102669479) (lf 9371864802941729341456) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 963886874261880896) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419347177) (lf 9445840926023005159432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 9371900838335818137628) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 138553498501216) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 7231862348601457147924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1466531) (lf 117660831105088) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 117658348077086) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 15570526312) (lf 1876163) (lf 1876163)) (node (lf 3326231) (lf 140748495257636) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p34467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfc11052ab875a4aaa958d21b0d694abe38687750e5d14862908584a55b123408e522ba456214a955c047255547a632b91e8a55710ac1eb52a9874e193427f83e0a54f0e6c952c5d308d94a8e8dc885ca54315d423d529f8c161b8294ec6b72437182c397452d875e108c90d452b8a5615cc296529b8a8a12dc29452998e1a18dc30a5297800e035294ac4cb07814a4e31b84e3243945e61d6917882cf0e9c1f0816705ba2182189c65f00ca0fc2188c31106820c4a948c03702264952947c055039a059a946c62b0ced4a2e397829b0d7d1fc646587f0a513145c1f842dd91761ff216cc2dd06720b62943c5c907c61492942c59d0b8217a28dbc071236d4a0e0a685a909e523262e185ec8e8317dc3a088ad11a22322940c5cf0da61e628e2c399238949fe1af835906b6308a93ec1f90082082293dc44109211cde38e8b7c8e6716742a685e88d7f1cdc2fe87328d771afc2fd86baa4f3168493bc7bf0bd949d63ad8597013e47d4349825924e7236c40fc8c5103d49c624b848f012a03ea937c23d04fd49b631d8210a4d713842c252698d061b82933c08d018549963868730a4c71c3431b8730a4c303bc011422387260e5c111525f87220c2a92ec5f90bf61b8292dc577092145d613f875d22e9496604680faa4af17242c25255811a031a3acc7610ebe1f123aac7550c0a1d62372d08b211a1b948445195836646542c252538cc2088a928c59f23f949362b4924ca49f170c2f4924d8ada123a2f8c3ad0b3a167c1ec41d78ba2075a2f7c5f10ad217ba925c5a323f949264768843866a213c42142f385e6239c41bc8cd106d491e1d6863707b216a42769158a48b1b4c3e2524384d609cc12080c483b30e5c0ec41c78362071a920c5c70bd148fe0f7923d83d62d9291dc08d018948e60db81b10189231e42e88d1118d48de0fe8241004548d6072811c8f9b1f3442d83dea467193c1efc3a707bd48c614b83549ce30424738522f83f6197430a4511825a1444261522d8b8612428fdc05f23f548ae46887e2a4534844439522790b6233c3f0522588320ffc6cc522389a2488646c887d919a21f290fc6df01f6124290ec3ad085a486e01e83d6a43318543b187130b09485e3288672a42b0dfc1d1521386be1db21dfc3a5077d0f761d383dca423233c42d520f8ae2160c23e520d821e42423b6c75b0ed9482e08581111e39482602f920780ca12423b5c75b0ed548163ad83650ed9480e3288670a40301c4248470f8ec61c3a8ffc3a50c3a102c1df51fd8b8617a2387c70f0b0947ee11f809301f547e63958780819b174c1cd879e8193032400680cca2f70e4c8bd51f78ec2172c3a6879c8e431c9c3908614a3eb0da4349877088db06cc0eb446788ce156c23651f38b1214e42f0516d8b2e1a348b64d7d9afa346c68a87a51a3135f68f98d7d0f5235ea8f9c7ad0f66360a3c1c5ab0f0547c63af87810f061c343188614a3df07e401d86390596083a3e8c04707a51f3e00487d10f9d47b61cc87a0a3d718b41e851e983f60bf411051e78a2a0fc28f2c4df09d2161209bc7d1026d478e3158672a3c31c341808756a3bf0a7c1aa51dd8b4a12028edd15f16ee027c59c47a18ec21e828ecc3ad03f20124011489f896e1612449c63308ea0f4242bc63308ea0f6209dc5a50b090016002800102751fd631d804907a904de3fa81369063227c42b413b827620c429d47f98e1a1d5a3ebc89302721f5c3fc4097836e025a448c8bb1121475e2cf91d5888211f28e9c01d031547463b082230cba19843d051cf8cc208828e6c1fb044545862d1916082af0dcc0e2414582ae051401141518282054401151cb847e0a320e2c5a9038947262d284f0a38f1b7c24a41d98ba206cc07c81d8a38b1d842e786df0f3d470e0fd86630445470642a87eb91961faa8dfc5a9029a13e23fbc8bb0fed46f6386872ea363167c23e4831a3621fd23efc7df106146ee3af8782a373234442951b78cc60882441c8e31105206e46b881aa36b220c47188d2911322ac44448878f72348a3ecc7d9110d46b60d891aca367214c8d8c8d1111d458e2d69162a35b16bc8d6479b8ec21e6a8d7c85311a222ca8d6c377038d46ae34186b69187230c37951a99056233446c51a7847e0a22470c6530ce119ee2fc87528cf319e42fc867a9187238447188be8fb71f6c461518b86ce462a8d2d16911a5468e18a829186920a428d0c0bd038d467e0fe81ff06a9467611f826ea3371d7c1ba86b30f0945f63ad917ca2ff0df48bf480391ae200a8ccd1850745465e1af835b187d465609681d6a3272124414c8d7105146461d883b30b09463e14a82baa2d712d428546f7a2d61bda8c6c68f04b1462e2cd868f0ee1462614b9187847e0db41aa518591aa21228c1c36f2303052c8ac517f852a0bca8bec59b0edd45ee0d9817503ad45e631b83d6a2ef23b41d1884d8fbe21328bac78f11d220964628824a2e709fc45f882391c6208a092c125004545c60d981d8a2df12dc279516d8de61dc48b5c8c111ab235c46a480d91c620328b4c8e311c1459e04c826ea2cb0db41355163836203048b0c373038d1f763ee8808a2bf457c622809d1579457e04d80a115f5457630585fb06ee16bc8ac81c50f0a052c39a41c5836205340e2515b8c16180c0d981d702ee05d43ab5159836207128abc447091d) (ReplayFast.packedGroup 6 0x3e82986c45d077d2bc62f983be95df4cec0308af122da4c3401c8037007a2bbc7f8533b80c22bc48b6930d007a3fc40ca9294a6533d2c1fa8f48a00b09cc06a4af1a00a3fc4986803d006e4cec01c8aef832a01fc9878af126024c748ae81c309e22bcc54c8aef0a663c440dd8f82a00b0184999918d1fe24c3401e80372676065403f900525864c3c994533b80c24cdc990918d200b064c0ca900524eb49d480e5321a64240642059010a6733c4c2058f0ca66f10542049014a66b112424a53338cb60fc2801d00707fe400a998cf4f07fe3d2a997cfef07fe3fd2996cf4f08163d22995cfe308163f72994c5db15e54c3698681931fd54c9e7a684151e9d4c967f084151fc54c8e22e91fea6430ffc1fa9014a63f18cc1ea531d8ae615ec248531b8892008a98cc0a500454c5e2e39170a627168c0e1530f8212043c78051a1a342405c1ff901ca61b01847f88087032a03f40c6811b261a07ec8e7918d0926457432e822102de4c3c94a8ff30bb634d47f784ff1ff94c3e98083ad004602a422483d507a6124431b857309e54c367f8930d261e3fcc2ed92f526263f6298ac6fd0cf14c4e7f7923310be21dc25993118dc619e2987cff307fa3fba986d16d25eb3fd41168fd8a58747f42e187fca533197410f5295a52a405c1fa9012a52b10241fe9010a4eb08b47f0526b8b3a23228fcc5c324f547d62e8839b22e11fde3fb8008a3a317448b851a1882a0ff480c518d8cc60fc28c5d15d161145fe0848f44a2db19541f8515da3fa170c961412da32204b2274c42309d1059e02d816691c71d6c8b648d783664bd2468c65924d523361b49274919707ec8e848c58eca457245dc369231922be1d6929891571d6c8fa48a98ebe47e244ec5ad23411dce3ad8772837b06b40de43bb874a0eea1dec3a507790f0e1d283c291370c648bf41cf835e073a1f0c3a707c11e2e3ae878a8f231d743c8478d8eba1e3244cc75b23151dbe3ad876e8ee31d6c3b8478f8eba1e3a427c40f252920e642788389023213c408480b909e202a41fc8ab107d21c645588a8908b22ac43847e5908a1f92437c8c510dd219e4628866902f231440b482b919a20aa41ec8d710791f5646b87d490d7235c435489591c62252419c8e31065205645d881490ef232c43b47e991a21fa22fbc8af0bed159e44c8566912f226c2b34895912a159a41fc89d0acd20f644b8566866b20fc19a47d5907a0cd2004c7d500111f4e3e98008a53b1dd4318929ca59f06c4967530b8b464902942c54125090c4e1d78312a577101495d422383f6088a936c1f924d914461d98510a5031d84940523380ba48ca3c1c75f0f051f461d687d091270eb44494857875a215a8f5c3ad23d545860d89160826306d409847198ec61c62124c1fd04911e663b087988f3b1d843ce479f8ec21e7a10fc1fb043d08760fd821c838306c40e041c38362070a0e4c1b1039108460fc8210841f07e4107420b83f2082a106c1f90419086e0fd821a87a70eb41e943d9875a0f62344c7650d111e063af87808eff1d7c3bf477d8ebe1df21f8c3af07e10a8e0ff82a289870ecc261420983f208220eac1b303a9076e0d981da83a706cc0e947858ebe1e128bec36b22f90f561d683d487a30eb41e851cf80da473a960c5cf25814b7632f92dca3d301b48f451f7872a47da066c7610199470e03891c28feb0eb43fa519b8b56466a984c1bb15414c1e0b6802284e71fb4428426d84da0cec13947fd8ada1252274c03d075e18dc29683d509d2137c24b416b82d61ff445d87f301a94a560199294a60b03ac08d5303884e0ebc28a8312a60315a4961c56d0921462631992c290830e448c4480990120cd44558840a5ff018c95952fd839a022c06a42f985f20d5297dc1bb01454be62208480a5cf196497352f78d06455a8e7c1fb0612473a97ac1fb0446074a979c57b0a5d4bc62e48528a5df07ec17f866104394bb62e892eb8882123a959c1fb256521ee46b887aa52b0e9430e9294a5c30e9c970412d8e1e161409684c2a5d304a42c2526ba53e1d42275c4eb24d54b7e31892de87830e941e052e78f261d42929c06d03f60c2492952af8c624aba972c64507bd46de0fd91b6a5c703c401152e18a020f828dbc2fd236d4ace33092b2a5bf1dd435a52c18dbe47b228fc51f25814a2603792888917122c2c252dd875e01bc29183f0919f169427948b791a222da24bc4410b09124e2498575092d1fb646787eca55718b495552db8f7a17142f640d9839a0362003c00702c94aae27292aa9077238c41d8334a5b30db416d52d78b86179a96ac70d0ea11ffe42287fea5a718a434186f90d7117ce2f983dea52f4a5c0b2485b90b6233c446853a89f307ec8db44f589ea15ac27c52d18c561bf490b41398062048c26581bb02710f5e1d683d6a59f16a40e152b58ca619ca429c85311a2017495a52cd8cae4ade21792b68ff7233c3fd52cb8af61492961c3ad00864b0a964c44109294b1e42984cb11a2223c29f41d783ae49620b4c12302d14a2632a83af084a4a22962c6070c12008a961c47907a911de23b84710b094b0628d8584a3cf0ebc329842523cd4afe2d091fca57b05f40d452bb80a64aa2183c71106a90c0e181830706a922b646888ad0bed08860fd8220a573195421092b78c5a19da915d22b00ed4ad642e9232a567)) (q (ReplayFast.packedGroup 6 0x14f4259845b0ffe1b8c7d586531e1f18a43394f0789422c3a782c59f0bcd07c60e6810903e21fb43fd92969e030e541aa4bdd811640145b54b47a6024b5a30cc33b038d13f60048085032606647f8810907e63fc45ef85311f4a3de491985db10be218443b8891096614f429f86e90de21ffc2668fad1f662d1c7d744c78c321bb433541f18bb6204c439888d03e607c4257853f0a7a0d742cc81bd089e131c27e8bdc9a6b176c4274be380123fc40428193033234d45f18fa89a6b3fc408483f31fe2176c5ef884f1ef11f5e3eb853e97f700242118ff1010a064c7d18be382122f7e0e6934115612f7644a8800909f4b1c4274bdb8e264b9a5ecc59d09e12f1e2ed84b2977b174c8b84bb18b3e11ea5b5c03126452d1e38692e695df13941eb4aa79fe6140c7fe4975866e0c523f4c03d02c318b41ea40d58aea17b2016c6530ced00267a287e9033e066c0b0802d00122bbc06a8f9f1fd6073424993410ca24a3416c8bb1063e2f1a06ac19b006e03540318aa71f3e3fc40e68493263a4d0432e8975043e11c436b80a908922f7c5ec84910942170c5ee4aa79fe23e7c08481cd26a51fa60b087e91e962bbc7a08f4d0a0200b469a47ff9f4e13fc7d847e982c200b45778ff122ba1ffa0b0c02d15de0194189916d231a1fa40cf934102c20c449a28bbd25ea3e8480682ef1fb525c624a8441117b02440624815853204c23f4caef005a1fa403293331fe24b0c3ffd3411f3e3d447f947e99ea63d32016cff1005a2d1c0cd819f0fd24c842498651263a4c0494684f70aaa19e42e186fd0bd91fce37e86708fd301948b6918d0fd2102c7fa402d9fe200b43f9934926611fce032916d231a4c9c7a78f43033e08b47a347e78ca64b52016c7e7005a4d223f3c02d265e3fc2238c1fb0cba08840118273853a04c2016c009231200dc5778ff100ca0c4c8b6918d26660fc49a0863f0bf20f5423884950b8600b40b2c199014500b601680d5833e028e97a8fea805b3e0c99f932502460734016901d2052176c2818bfa805b015420a901f20464084376867f05de09e436281650ffe22f2004caef1fe20024139819b033e4c3c01680d501463c047a48f3f08ba06ec3f347ef8b5a070a3f3d301038647545b540a395de0024139819b033e3fc4987802d01aa3fc40cd930f014607349a0811b154d1f4e2678d2881473c147d28fa326ae022c018845d00b2028c3f387eb2422215457840d580ca0c4c8b6918d268203540b0cf471e9e08b47a140d586222f8c02a87e9268a2f6c5de816101aa3c1c78940d5874a022c01880d512e21f4a3f4d0011fb900b6987802d265a4684994402da026405402a8f0f07ea3c347bf808b005a06ec0e680d50fde1fcc3f488150146126c0f84f0f80aa4044787935b0062117404581cd01461f9c3f680d4a02b3e941fa8fa2a02701948b6918d26724cac04581f700ae404c80083a5081600c47c29343024603543e9c7f10fa5400680a822d2001404e7d4840b1f4509ce0048aef1fe22d1c1398f011e923d047a68f531e96016c28090131e9e3fc45a3935ea02700c4322932325460f82785c4f10af611f23fbc5750bd109ce7f8827300122d1c9ac42739fe24c3c1398009168e4d5209cc05520223c3c7c08fdf074a00c40458123027207dc3fb42739fe200245a38aef00ca0c4c8c6933304e53c1e785822d1e0d2f8e7d48fa1045a3e72139cff1261e4b0c9a0827303320c447f58be31ea249d25f1cfa71f623e742ed82e7199d09ce5f180551ea2404c80e8f1125fa00c413993229ea307342ed8bdc97c73c147d38fa91ef24d5c7d1808b109e00b422e91c101452d1e94a806522da4cdc809840b2039002601e800917c63c049a5819b033e4a4c79f8f471ea20b640dd82b5168e4b3c0e185ad07a54d2e5778be300123fc47a6934b1e9e4d7e7a68aef1e8246847a585011a6b3fc42ed915d1a694d2e7a08f531e96016c280864507c2218444885db0a793d4e7a083131ea6140c69b4be3801200f45778be30c5a0f5c9af819b0a9e4b3c7f8930f26824d2a9afcbe300124d667f8930f23424d56577915d26a92f8e0048aef17c64d6401e819b2602070c9a0935f0a9e170c93d83d2a6bf3fc4987934b82362a649a58af2a6b32f8c8ae9358a6bb171c0ea535b9e1e06ec7c053599fe24c3c0048aef26ab046c9aa53579e0a06ec7bc52fd9e224bf47d3535595e64d449a9d341154d4d460e685db1f4d4d3e31992f8a69b176c80b534b83c22a9a9a3c4ed22f12f8e004803d15de0194189918d26660fc42fc83d5088212542e785d12696066c0cf929305b20c449a28bbd17c62f6c9a3873f20194d2e7f88aef00120194189918d26660fc42fc803d07aa11041eb84950ba2170c987934b02362a9c5798199259e078454c534b834a0c447f58153268a4d1a8d0c06522d900268d0806500124d262498651256d4686004916d007a18b41eb83d50b4a124c32886710df24be280cc5d303b500265778ff12032019403180092661406601e811b010d400e2228096801346840cf9003033640641d383ff00b23ea47898fe31f0a0b9409181cd011600b40fb816505ba00228d1c39123454d1e5e1831b17714d1699d933d045a4d0e0e68fa8a68317440ea5019a032400c1168fdea67f3e9c20a8fa89f073e1420a8f82a67b07347ce533b839a) (q (ReplayFast.packedGroup 6 0x4d162d083750b8a1eec1ca91bb0f3a1e7c3509344a6fb1b4c382532f86ea4cba9bdc59f0bd14dc60589370a6f308fc07586df07320a329bbc31f07454dd62768310a6e71b0c3c75371814e008a9b7c0df012d4db62ba8480a6d717bc2f485c50f854da622784d0a6cf11f49b2c63307ad4d8e41f88dca6c346643b7535f833a47f29adc3a3230a1dc29accfdd08c53d262d18f48a6af1ef42f753558b8a1eec2f54f49a2c2456401f80ab1e9146861b291a10edd4cbe2d0932ea6a718dc1ea5351843a470c36d8492a69b197410e534b8b4645629a4c6d507320a249a3c06905194cde676933703c62bd2995c37326554d1632c91f0a68745a43c75337a66e33b41b99330a67f4cc46765337a6524cdc676533d897604c299cc22720714cde995933183be2db2997c7bf25454cb63df85eea657168c7d853299a72079c6765327816a07041378269029218d41075325816a46b2991c5a111914c862e085490bd54c3e3fb8480a61b15248fe52fd8b3a4bd62a791fca5c301a401152df8d86230a963c4a511c54a8e35591baa52f237443885e0a52b1ab405c826e9187230c3c7528f90d611a293ac5c722f5489e9398254a3ff209413e50218eba1cfc14a9020a0230e5c80851cd8e1e1cd28e0c73f1ae146868d482baa3170b6c1a4826a82b305648ac4b8f8d262e3a3c8cfdf0f2140a68d2876ea04721f4268500181424002810d2490f21407e39f878ca02f0a5441d5001876e40548008466a02b0d842c880a1202704d40de501181ce4c5a806c54f0b3a17aa802d1a50f19400643788069fbf22244754fdd908a23727d9c63904153ec605a81c69f5f13cc2778047263d3eb602282089f5718bc1054fa98b46071a7d3d22707c13e963178fa3807608327d0c42923413e7601f815d036206fc2c2412580ce049227ec06909f9214e252885289db01a42764f858c161cd27c1c83b10320962290c029082214827c0c0410419214e42983be9e9f18ec7a747118e220a8a003c1cd000d3dfe10f884104410b46022863905a2083a7bdc8850a0d3de602183d295df107c5774f538c7601241ec46878d0e09227a8c60b0bf61cd27a7c04907ad144e289850f0b093d3627287d09e97011c9a3448b8912122a7a4c13d00450b26164820e9e8718ac3384f418c4e0efa79fc6272619110e22186889e230a5c1874dd18c5a373621586769a6b1954212867697f71b8c3394be38cae19da5efc663043d2f763258053004e04341ef922700ed2f1e43e8566960b18e41074af18cae4a32556c5690a51235e0b881308ff718bc10647ed896e495a003c0550fda1fec00348b18ae617a2290c4cb0781147628e852080c3018404347f38ca21fca448c03b04d9223e31d820e90e70d0c137485fa4921e2a42ec63b04191ffe0848bc68fe300ec10447d78b924b223e7c0650852021a326c03d085e021a31fc14b06de12162d6915888ff11fc2b684848be7198c075821e8a7f2c1c5848533160513f6142865d239913b61429298895f130438a8130866b016c970405780ae3d120fbc35502730984342808e806300c422e813882cb207c19a4139896221d443991b924222bc206cc6e91ff1035e14b82d28117198410f40598ae615ec24a40579fe2042409c800902ca10c402b808507b6462a02bc05702ca07dc004843102723fc41f9808500c6195c110821f04ea01640fd84af10be1fc406c80d71f4e02240458f11006e05bc48f8022895f195c02c83df0c9a408c8e788d726a22ac20b2c16503ee407409c805900ae018c00483f3095e0f7c31f864d044240a4184934311ae021455844af90be1fc41ed805700c6124c32e821f04ea03640ca8fa882cb07dc09c80591fe20f6c00483f30c8a0f7c42e9211237222c426384af076a1874219866b0dc61ba43788ff71ffe3fe4341816503363df2257cfed085a3fca1dec4ed07b107de0fb81091fe107de004813907b63fc429885db010a462a0f8c3db0925034e30186b4800f001c069408f811e092206cc05501b104e609c8fef0012109c7f941399fe204247f8800900ae0fcc7f78429084613e416f8fed1fea176c6e68dd10272213c0c68f9f00aa07345ee81f082cf46bc335405780ae3d120b2c033077e0f0422684cf25be3fea09ccfed1fea34d47be41238ca218a437c867280af3fc40848009010a015c09181390146064c5ef8f9c827310c42178fe11fba176c3ff412380ae3fc40848009010a0fcc919885f10c221dc16e88910246067c0c98199027210bc7f98ff107e63cfc5ef84ae827306640c9819f0c9e0f6c00483f31fe613f40b341238012028c2188ff31fe2002402b80a3085e3fb4218805902120f6c004808507e63fc42ed8b050be614047be818d1f3d015e0048ff10246015c2138fee82470fcc7ef8aad0852108c2ed8fe31fba213c0b28f7a80af0024041808507e63fc40fb80571e82064c0cc8be3085210bc9a690171f4a3e0480881390246132c01983a50fae0ef429f81b9089a223c06280890f9d2f8e7f98fef17c62fea7a0c0a308523fba582d15d16093cfe7d18f7f0a02048c9474f1388b647fa556cfdf084e3f820b3cfa926863e14280812302cd14ee265853a877b14fc8d983bc8fff01641f980850be63dec0c68f9d267a14049a08aac8be700cc265853f111e22348dc92110be60f02257c5db095e) (ReplayFast.packedGroup 6 0xd3c19e826f1352380c6d380031bda012401e8dcf1b22013411a82271bfe3764316842b17c5013601e8d91008e36f46fd80491b9e09440d885790afe08d41188227009a37fc6f48dd9256647a432b8e110a52371c11085031666311c09a83211835013601e8d910092373c02385710afe0f242798235044e37fc5788dd88007369c70189a9004a0cf41a7826f0b0606c42b8857f076a188c2308483286209446e7803b008a36446de80031bf613c42088521099621645b787e5013601dc57b805300a201346f88dd90be636d2001c0451b7a00ec6c883b5004a06c42b8857f040e4bec1df885510b21fac3f2820b0c72382c27b84cf16de026c00152fb881a37da103c03b1b22081c97d841307f637fc69a8df0a5f701146de803b1b2200941df885510b21fac3f2810b000701dc00192faa86315c42c183b50906369c7018461067a0d3c1378c44a85f06c45978039037636f2a16c1b3001150ae32b821ea853145418749a9867a0d3c13785830ae2380c6d394290902373c12889a908be37daa14c33d069e09bca13c1b5036e509a3e6c3f30f99509e10681f90bfe008a4d4c1b5036e26a44d580229153169c1b888a890b713fc42d92a8963b07bc58e54258d361a9430a542387660ebc2935421a35a00fc9f6418582fe0614011541f896e150c278541d848a0a32a0dc3ad076211ea394c6a30d321852391c7230e5218520c3c3930b9a061c23654198c0a17e439a5417872605d40e954158b9a05dc0ea54138b9a05dc23641838726060c0e954118c6e3d2c1eb80bd0391096e2bd85750a51095e12d832704ad503e2a28f46a81b17249798498954b2c7454bca9703c22a9258ec1eb03ca2c72a05c93703d623f2a04d0ed1dc20fec8875407881a102c77c5405a1ea3b3c20c9106a80703941f78492a80317e430193fb8d7a1c0a9e2c75b0f664f12994c3770f0100265f0800926514e7e2d7939ea7db16bc9f653f18ad215b49cb535f86b64e8a743ce87204a08bc7f251a9a3520af2227c5af26bd0a3e2b2844f09a50a2e147834305154fbe0a692cea77f0dbc9df53e981d61b5c146533f80d60fc2455c58b252e22aa99bc6a908f500260048ceca32f1ef41cfc6d527f500265f081e315ea2f8499f80091a864cdc5f08009073e168c1c085c527e64b6c2f4854f1a82465c9f48d3e873f168c98693f907420e7c6a185c527e64b6c2f485310a9e328c61e8d371a8234fc699868f0b2612d438e877111b2236c43e881f09aa04cc15893ef03854f169b18770a6631d349e250058d7e42d27a3c14d09e100260048d37061b1524925400997c2078c57a93f919464cc499b84fb061a34cc0e2814d0a9e0ddc18f8008861b13ec9fc8ca30b7e0e040d784b5200a1ce439f8cd1061a34b405b91ad1f524c4c6a08339066e1ea42c99383061e234c0af818d101a073c0678116861b28945148c3d27f2328c2d1924b0a620c346a091ad27da0294057813d0322008c188806904120c7c7a3430d8b2216fc3ae85a3035e1ea438e938311a623648b4889510fa4f0c21f84d50d8204cc2e1848f22b2125419c833700d60c32802ca2514524fe465185a3200a35048d693ed249602dc05280af027a34b401185310b2212d43ae93f10f1a4ffe3d188c8a7e32394473883d0fb210fc28383db27fd40163d48593200a4e0a9f3c17b03514cee31782109e8f080c61fd33b1e8d00261ac8be107024fe42d19331266e06ac0e18037022608249f3800927e2080c61f53ff8b86039424853fd872a1d5a9fdc3990f3d4cc65f09331267e4fe62d19182a7ef239c3c6535f82964fb2998cbe126be4cc29fac0b723594d7e2d0933f26be4fb29f9c5a10b8a1eec2f653ed86ee45629c8c5a127214cc66768317266e49fc9f693311a824fc699b8c3d0b462f840f18381194634fc57a820325b6350c3d483a31092206c41493ef262604cc0a682bd0e3a34ca9f7c099016e096c3498d2ca6634cc45f053eda66e2f841c081df062e2db49f3cd41187a168c371927f27ce4fae2a7936aa7d330f49f3c7b30d1e0e8c42488d50ee2164c69953e582664c4a9f1c0b703854f862e085eaa7bf198410e53dd81320702466c23d11994f6e38e82baa7b304f49ebc4bf02614f561f7927aa7a700e404353d18b821524294856b0bd14f3e034821aa79b08f434880a104b14f2e27c8492a7934b74186d18d06194e369c688d8a78f1b0c9e153c582fa0c3a9e1c38f0b7e1e3a9e0c5c50bd54efe0a581c0a77b18d4106480b86ce405438e880b11be4e827c2c6311f0a1ae294fc605253d4eee2cb8770a77308f47c153b78e26130a9dac83b103209529d9c06d04354ec67ff90ad275f18d410553ad842a09ea9d5c5a311914ea62cf92da88d311a42b085e0a74f04cc0e053a58c7218d43c253a3847a09629d0c6930b2e1dca9cfc37723754e762cb88aaa737110423d539986ee07129c9c35b272621241d1832f065a096415d882b10394e4e40d88292725468638e91a0a72f1b5c0758494a72b04cc269539384b20ccc15d53918f7e23229c7c6c10f1d4e3643e84d4a6df11249b7525f842e497a353c6a70d3a18529c5c07f023d4e261c1878ca70f0c7c90a538586160c340be88d0a7070d9438e876ea66f4cdc5f0528f91861bcc2b0928f11814e0636188e2a6ff0dcc05a81c1027a052403c9237264d)))) (q (q (ReplayFast.packedGroup 6 0x365479f8da09b1b363c6c68da09b97387c11a8dd4928f08dc4a34d8f9b1e378c1138dd69b1f08bc11a8dca9b1b363c1148d8c9e7f08cc11b8d8c928f36841188dd68c3f187c729490d82fa0692018cf3f006119d631a8265041900c60018037128601344868583036a15e40db915f004607ec01886750862251a8afc5830af20ebc8d7915f135146ce8d981df03ce252a8d9c93b03c228128d7c1b1036648028afce43092119d604386751c861be424a4ded92de24ac0f68984928f06d40d885790ae206dc0d980850bd2251c8d7915f004646cc4c24dbd9b7a132c6f65201a36625bc0f4892aa36707740f1893aa35f06c40d98b1d128d457e0d881b3122625240ee89809f4f299c4a881e11315390e0898002921b0994486461f8c3e390a4a1c1b5036e250a79fc5830af24822018c0311bfd38c627187349c4306d40db81fb00e2008a6e6c26b0b0606c42b881b70192030c021847a9b6b067c16b4d2f8caa19ca623c55108752f260f08bc897c710640044a478cd646bc5b54947836206cc52381b10366251a521cb150f5e2ba2510ca2114862f8a5fdc59b06d61dc25f1c00300d600ba5efcdff080e37c257bc07117bd2bc640f884a954b457c5504a219442290e52186f90006160c2bc8aa51b2248045114aa58b0615e49034a47948e2a540f38a9e948f07b40ef8aae94871be4001806900be3644511cdd9045e37fa510c5830af2125250ec1df1541042e0018da7021604046c8805f1b6926a60d881b311e223dc0ef8900928f2a9457249438bfe1804011493587fe102c7104911875e123a486c03b284d218637f867290b306d40db83ad007a008a30fc3f51c6114ee21886768a4324fc4bd81df13ed10e631486f924050f866188b2d03c22e62168c6290d72180c3384081922214cc486405b8c161af2017c5830af2123a012c683245d000e0018dff005e37a401282371b2100960018dff005e37a401281f90466373a012c0031bfe00940178da70102016c6f44081800637fc01288592859016e29881b5036215c42bf81b70106008c1d685ff1bda08cc6e7820f00b636f427881bb0996250a02dc3af1be20eb46f685310af2063416881531b8e508c70585010992291a017c025000637fc6d381b5036206dc017885900b638440408dc70a420f8497f81991bb236f40dd843900460ebc4a385011be110e60fc82291b9d0f860018dff004a00bc42c81b30012369c02d8e11010214c40da81b71b22068c21c80230c020f8221cc3ad075e10e2290cda7000637fc012802f10b2016c70880810a6215e42bf852703660f8c0044081836a06cc0c983011b22062c013810b09f6148c6f8864500a63e9c03b405b8a6237fc0da85790afe06dc0d9873900b614840c58525075e0202290c1931b220bf41178dd880b71ce42988dff036a15e42bf81b71b8e14a42818521010214c41d683af1bda37c421c805b10b606642658dbc8a4306d40db8a211446008a017c0250a62000c6ff85790afe00bc6ec92b31c2221846e385290a420fcc201918d1be1148628181b30a42364404180088a43187c0da81b7046a373c8ec80451bda36f429091b30a75218629881b50af215fc0d982fd031646dc2924859882a37da017c229045e373c01d8d90804b00bc01280031bfe369c42c88611b2121660178dfb000637fc01d8dcf04662162430c1b5036e08d411b8dcf1bd247640278ded082637dc5b5810d245521660cf8de88c3f187430f8ded0092373a027c05300a2013c6f88dd9236e371a1f0c237046a37a41648dce805f000c6ff81b5036e00bc040c02303f207ec018cdcf04523762017cdf71b4e160c2b883ad1bda11f422e8a3c8007369c0018583036a15c40db8031005e008c1d683af1bda37c46fb847d08ba0fd450e80811bf610c46c8810d023e2422040c3ad1bda183431485710afe14c404086ff0d6a1dd470584ef099228b2040c5311bee15e42b88e170bce176451b402f805e37ec19e834f03f209a43078031000618a46d385830af20d142b88df7010237b423e845d0d721bfc37c8e171c0e1e7c52187891c22479c247408183f2373c19e81b106964aac2158dbd07ae138c70582db056e06ec49a402f8a6200c402680030c5206c42bc8571036602046c8802f1be210a433a86ff1c2e179c6fb85d9129226040ef8a00805f00bc1fe8df6805f02046c88da703f2373c017803107c2214442c8ded1e7e37da42cc04d256d0f860fd8dd900ba193c0fc8dcf036a06cc908833525520f846e38e1109f6062c18082251bd102060fc8dcf03f6089c6ec404d836a06dc9624031809a37b401880031b4e37dc907845d0c4618a43398df71bf615e42b886ff1c2e179c2ec8d52806302046c8804d1bda369c00185830af237dc086840d10b210946f880530062194424740318c522fec0184859800618a431186768fd71e2469746238b0615e43288655091d0206001804d010237ec2188ded0c5206cc6fb8d351be20fd400442dd8c061af2040cded007600e46de833d069e09a46d381b10ae215fc29884cb09e237dc907845d081250bc5b78d290136020457b404d800618a4024803d008e373c6c8804d1b79081e65e81698f5232fa026c5790afe08c41138de91bb24acc8f48657044238446e382df009e37346fd85290a0605a416e8861257637c4210916c8007) (ReplayFast.packedGroup 6 0x217aa53c297294b05d4a528a20a637174493081db092a05cc98d54798ba211b4a3c9170a94b0c3c330821f00d2074aa51c83705e9528601b8268a93f4d349ef879aa93b0a34143865d2937018c11048538c4e00d44294c7d98fa085466954999d66482482054978b7636f2a4ac6d30e0d524e4d48c06a92317241ca874d28f9521e9a69486a91f165c22f8770a81b01b4a06548d8b5a4be2a45d31d0a4d52269ef91c3043601b42955487a3864f3c2494e8b9d1608a477c427b84f60ccc1785201a40235faa42c5d30736232aa35d46b19c1520e1a482daa9030d7c3b7547f8e9a1e82a3ec6d30f411a5e1ae835b16691a5693091708beb1a5c2fa8694a8f71eb46bc469b82ee0692221c69b088551e60b69260a8ef1a2c12c54758d5a09b29b9d3730a4d51ce1f18434a8e346448f8546fa57211faa24c6d3289151b62e792c88f071aa43c1546b842a3222a34c5cf0da61f92a33c04309e1519602f80670345518e0cb846ca8c30f8c249545f893e0edc233545d8daa50caa2cc5d10dae5162a2dc1530532512aa2cc0f92591515e0ff93a0a8ab1b5406654538432469a388c1770e214db62b4936c85db0bb413e530782e64c1aa28c05f010d513e347823d04a9513602080c6a89705b499e526181ea4982a24c5cf0f3d01860d58061034913a627484f0a88f151425b9282a5c723543b8518781ee4b8a079c1b50532461a076c0f301d95116102814f05b1510e7ab93cf205d4d469e79350a883207c403543f863a337aa1ed25900164952a1dc6a728621852a1cc5d322f550de39782d6a86b050c0aa8022a86706c42e784410b5a4d1c24752078b4a481aa18c66f0e0550be1bf83811751232e4658069177903b60768022a85b04fc01154278b261dcaa11c29b0e3150465318a650c29503e3478c42a777111c34453a18532008a9c1c4410fc94dfe2ec82daa31b1d2c8c653738af6123a9aac28925f60a329a7c65f0ead4d1e3b091ed0b0a197c389851b0ead4cc6021843ca5c3456497081c6a6530e041be8bc08ff701043fd52bb86fe4aea97dc06904414b8601f80c6a58b071c8ac803f24a94aee1be8c68a5670a6c1aa52b1990e0344603526d8bfa17e43ab491187622442915c04307b1483e3898614a413018c10d5207878a11ea902c0930491480e1e2855109e90afe15f8354a4031ecc6bc51af8ba60e6c3d0518d8e8a18528b5c24308850c06180846c9e8f15447a3515f903e4d7a37bc68d094a1bdc80c501f8af611ea80cc68d27753ec642e820d007610f27aac68f21593d2642288209e831b2436786149e7f0dbc8ac46d18b921252365c6cb0da21852429c4a910a5156e6d6937e851f156c147484f881e213a6eac6371ba936f61c6937294c311046de461f8b6a2982085c10b0c3d3c161ca933097bb12dca0745f388022f72038c0710be537662df8dd89baf0e246eb4e438b864b2271ec5c31e09389e2cf92f89c4300d47a04e1f8b264e0a70bc369274138461b98fb082b316a40ac4e0b8b424d52577c04715dd372e8cc9204913b06c444e47118ba2372a23ac63508e90b0e1618710877b18dc1de485d80922172703c5af26511fa621787e89bf701c48c64df1809249b234fc75f03620ddc3c286af0d3e161425e86149bd3171c2a785ea9bc7071ca1080c69bb30e3c3c64dd78b76407a6eac3d10b5a50426e5c39701f2076a6e3c65f0a360fc26ded34f08f936be1b98f489b5b02d49df4da78f9647123c5c0b727dd158e6d78dad0b090bb68b4878f0f16158c176883a9b2312542b685e69b1f0dbc0e24d5f81d2045a69ac4410b561acc2404bdf8ba203a48b84a618a6645aa511c5d307361e72510c17507260c2a4d4c6d3019924d68b88008912f0a24146808d25c11f963f2849489d7011c275936490c716b40e348618d661e0a3f2d25900d6123a3c4c39b203111d6020826504210bde23784750b090bd617b832d05e9088e111846c86570cac19488968e23049c38842638c6a098c10643bd808e0ef23a0cfa10b9210a4316852d0fd2169425b84968d3b00d431383c08cfb169422087ec8ceb3d147aa82271cdd013e0da81b7009d189631892b0806346e4018462383be33da2bcc05f1c850efe8d789a8821724d471e83f91c4d013e0fc8041004500c630e83be805f380c013c02f0062288c02785d9000601c4013404f9bfe08d46e74027804e00c60188d90804f00bc2bc8bdf1be237fc02782350c8a373c1ef85d910c6042c6d387e5004e01da2bccdff046e37a2017c5790c5200bc2ec8a21256915e63118579069615fc01785d90006002c3fd8629041e006c01881f90ce619dc34e86ad0c2a1c643928f5307ce10d22bcc6290b0615e40918677084a123a2ecc0410ce900be0188d91006236540178dce8a0718a4430402f8cae18a41188de90246140c430802e8a070d3c1a292ef268e4aca017c3450af2048c3cf8e171c0e47a46e381f50cae07ec314834b0afe3844281802f0c921e246f8852f1c161c641d385050e1618943a08a610cfa1852281ce17068a15e43ce802f1c2247a46e386290ae215fc1d780711a6a38840018dfb0a52010c01f8df71b7a140c2ec85e709de357a017ce1123d2371c32b86290af215fc339928d0df2381c01784251bf614a42818d8e9b2b37646e782271b21363e3c48d76928f363c4a38dca9b1f)) (q (ReplayFast.packedGroup 6 0xe0c1d1884911aa406442383331eaa310a199c5d122f606ccab6863f041231347ff8c170406318a10ec3331a32078c60481d9066655ec6be8c890d8634640f18c090ba245ec670946b043a0c74825433386663546ac08d1686670764199957b29ae35440f4835f2a06503c8b1831d2701503e18e8b569aa335f4a6b8c712af61b0c6638c71042a08748204333866656046be957b066630c4347940f18621a3c591863f1aa23272ac0c1e3180d55b62d681492ad9503e35d8cf7094a44ea6a8c20327612c8e6a881e903c62c8a6a8cb6303ba2f3a199c1d90665309e8bb8dd6866755ec6be940f03d20d7ca8185d122f60ccc61390ad0d7646ac31f90b10d8655a2613c68f1aa2309c31f8c1c86672cd45ab8333168155eeabd8cdd1a2a0c74a81557f86be0c6470f957da30a4852abdcd1503c6535c60253818f4a31a49c08cd2900f08f440348bf82c60bca199c6c30eba1a3c11e82ed103222fc9d1810f0de505960d6833302ca06f2abcc31f1a2d55de10a8c70aaeb08bc820476d827a4fb2126c361049a0acc153876caae702648d6557183b2301a15dc359057555be8b18d52aadb02f40e1556ba84203b2ab4cc63063231a2aa1c35f258d49feaa18cb2989b35f436190b122d2386493f91ab215a55a46a8868f189a3072ab4c75d19c2315c11e82ec989b1a3c70f8c4d1891559e1af8770aacb46b4a108de324aa5072a63d261298e008a90cc65f243155261db84d0a9cf08f41b087d48ee70d943b942af90361f541578254a35746ac3419548a81f30c468c8d151afa346ca738c709aab35446aa8c570d2235ea6a8cd510d1a503a6a8cd5118a522762e881b1233e16b444e8441232a1a52430c37510c1558e8cf837514d955861ba8354aabf0654236484390863382aaec6350d69556e00f801901f5463635086b1231945ae3c9916b231955668e4926309e5405e1c29016a5371d3494d5557852a0ae23fec5690ff955562608718aaa71304098555187c610eaaa7c3652031553601b80c4aa971a3494755498bf21b82aa3c29d061d55161be838319c5550e18c8cdcaa831c343a9547f872a51faa9fc6550c29080638d8200a9b716ac354844129b554f63dc89a88553174419b917082cb0ac4154816504a50cce1b08332a0431c34a0c8752855b0ab41294c27984e0c646184843998e1ecc66e428398e21ecc64240938506024a403c3850d8616ec81043339002201c41d881f06660a9c12942f387121cfc1798dd68edb210c46f876caa7709a4a9cc6352a5d54de10b8286aa6b0a741aa553384d654c6020862f041d54be01d820e8403080415c552d8c5e09b2a95c17d0b924a6a9edc13527b54d5611f93550dbe469a447c049111d54a63158730aa4f549c649831f198d549e18d831d19394e062529380aa4b09bc135952380822c12a90c041007e0b4aa8fccdf2a3b360439f8d6ca68f1b7c9a3551b8d82230aa8cc35b04a9545e1ad8258aa2b005400580c6a1b71d5486d55138b564be2a88c3710e56169c3c2550f86de542aa7dd4fb2a1b00ec169550b82963e049df4fdd88ce3f749ce54338dbe50ca6a8c6931aa1471e22091c6a00709140569002849f093c3b655098c5e18ac16c548b8b92522a7aac6bb1eaa35429e5d3cb0515541e30586030ead54161e291c8aa0735f43e39068aa0319843ab54ff83fa07ec14454fda4e61db2a7dc2d329d60832a7bd4f724cd53e630186b6a99b53340368286a68f4d1c24c52b38ec64acaa7bc03f00820b62a66d4cd051953d632e8220a9e7480468b489f8b4a227aa74c5cf29d21f942b6868788924b82086c5ab0d524be2049c0930d0d040ea798d7e81ff040c08680ff020e3c72a65c5af03624e7ca658683019953ce6c087a91a2d53c6386867b0e5d53be25f85848d2b17448c88694a9db16449474a37836246442d68a369f0353ac7c082d2a9d70b4c31c82d6a9d3173c3699382a9cf1b0ca73925d2161535622480c68d93110424a86c929a9539e34786c3215a46ac85854e586d209649398772a9c716ac3548784a9c31e8c4d442ed871a208c17654df828e4982a6ec23d04a53136a4b867d1899536e97c847b0086499aa69d4d31a2d388622d8e2084ff0e34361827ea9b3169423d54d78ba245ea74bc23320713a3e318862b0e0139ee7478e7b04663a5aa6ac4950d9e1854a12863708f5110e3638442a9a751ec6c054d18ba64642a57c651295d4a3e252838d0d864a3aa67c5af27da0b343c254c782e64d0299cd4c71fea4ce475454c7a98e08bc11a8fd8a99b1b741108286a4bf05e492f42c186920b0413554cb8ebe288c06685d30cb251c2a64ceb32082089c7ff54c79cfa08a474654a186da0814a505065a05e09e48324ead8b9e1e7c3ce86d92319087610e934d2412195c7569065046e427aa62c5750156025aa61d2612681530635393bb0c294d5636f92c10cc24d52a5fc3f91da152f614b830aa977085474654b988da019c8b854b786da055405d81c0a96b234c781d1691bad39be2b9846c83af06cc0eb81d2821b39bc781810d1eb552ce2b4856d093152c66c98deb046e3802081ce6f1cd6040c75254af8ca61e8213bc2e104ed52b61f194ab8b92123aa54c34904d13a7639782da9d173a2c74e53738b924dca42fc8e51bad1e6e33992170ca61e6a173c4c30b0909de1c282e704ee) (q (ReplayFast.packedGroup 6 0x5392a76c63f01e20e6444e94ecaa0723549ce54e99e3e09447f940f1a86e0dbc0d886d30b9e1d848cf87a129d203c2a75c14b277e4a440d154e986de03ac07280df122253aca1a8f3f038215ac2b680af28e2123c01192dd102951760f3944d83de2ac2078c6d30b9e1e841b787610362467ca1b94e928ba03dc07895030c225132a81c5cf0da650dc1b787610362467c3d094e928ba03dc078950306de4b842b68911091e50d432f92dd03821d5c06380370a2a068aa81c36f25c215b4a388911289b0a6c386943505b651340e054e9913a53a2a76d43d277d53a61b786d329d24efaa75c36f0362182c90292b2a997341429c8ceca9770c745e1549f92f6258c9ce8994a8e352b49a7848e9a9b16342c585891a9951ae2998d04a86f0dbc0ac83950f721b4c2e794370f41510e2b58130a86f0a5c1b7814b06424e4a24cc57b09314ec603a94baa7270b5c3869381a9d650da977c5b50a0d221e3d18887186a2ba463988cd19f12276a1c91f501de0dbc3b0839b113a173c23681d90da646bc0d8919f177a4bbca5b817728f218443038756a5df0e6c23691af06de1d840d8919f25c205dc9df915b24da031c12480132566185432f924ca56316a4708527f81d2505290bc01700160572907c5bd02c6073a8d2c6110bfe1cd28c6c37f0b7e1eb43ae8359047a36f447288ed1036539c4269519054e0e8a756c39317bd31f61c1838118152ef607491f4940b08f413e498590ba4ebc421d27d08fd11d61018ffe860b080c55c42839b7a469480c421d82462c220edd1a50ee1048e23a812306de0c148c0856902964efc31f844f1b1e210c4c281b1043a4714502828329e6076c1a08bbd208251ac63e868d215a18949bf4bbda5de4d343cc41db8f3e527c360904103b651ac63e8215258e0d7c6384283843a048c0d8847506de0c14421814b140a47142278333050653cca1f90412aee331a502c761072a0a5c190919f29d63ab223ac21d08ea0e54a938399066e048c2e78323231a41a406794f32886381c9cf8631177a418c90b86730ca61e6236cc29529cd11d65029527024611d41b9821d0ec206c48cf91c50b9e527c3cf879d0db21b6c5ee920e940b048c23a8373060a458c421821d0ec206c48cf85cf1d5a1e7c3ce85f90bf61b045ee8a0488eb0c14091847506ee49fc958820329e6048c7ff93b1041255b46aa52b19862078c5cf527f993a491e0f18bb4a31f05e410b831088eb048c8c7821d0ec206c48cf85cf0f3e1e7436c86db17ba53cc23a8ffea41f0c8c141d02f050641a223ac4751969463e93e8fad03812f760d88bdca31b0c149588f56a027071439a4bdd8b5e51c2524c5a917b92816a798d791a2e35fcaa18d52930b34540f18c04825704ac1aa4843930a078c5024305824608743b08a23019a174c1cd86c10cb229948fa846d060a53cc8bd941302da1d5c38a8a4906de549c19190688507210ca358215050529260d8919f06aa29240494f65a33e4982669c6ed212529961cd81b10ec20ddc8cf94ca9493498451bc0bb0f3705240e04305946e29c45328a052a8629c453287b31409076e6638ce12a86334a095c3050255048e10e8a491646288c06685d3073647d4236865922f6504c27e816d03b625243ab92610bfa1e6c0918f550646081499c4123843a2c8c1cd80fd1492076c4a485d322f6288c066865928261d5c2fe879b0e1a47d4236816d24c25114a93812329e641a24a5d20b1d4925264a481e91401076e4a581e91409048e3b0839b03661d9cab18375144603340ed81232a4e40bc8318bbd845208bc7f58e9f00762ef2091c86106ea0334511817514421e241a48f6504d6048c1844f6586ea2ef40098041231a09ba5decb05041e18d43bf4309a67209a401b923a83b719641cd85d3177a13b418481da9eab064c2364e158b961e7a631d191241e1612531c48d0865292610e876114922c8c53191f50366288c06685d30736024c32c917b28261d5c2fe871506aa0dc4191820b18c6549c6a8c2031fd5318e5a581e91939313619b8780977b0e6c97d8bbc88eb080c62a412b825611d2524cb23182e087451180cd0ba645ec1cd941314c6292432c868f29e6456c3ab90ad0bfa1ada60bcb8903d23462531cc3103d22cd2524cd1503d22e1223ac715054508766c0821d0ebe345c0f18c8906ee16bc703939f28424fb48d681c50d1604f404c847510c202ac9238a630f5a41e45248981130a2fcc5f48023076e1644004928f00fa2ea47599187020a3d92524c1b103b217448c894c7138a28cca768a4894c746b405593ed027a50845318a65298e301223ac21d191246b49f6813d02664e7c3458e070c621c6c22794210b5e06c468b81e30ebe3134ab887ad013211d434583830eba38547ff8c17173e2ea45da835b047a4e4c1538f82982f1eb404c868b0ba245ec8c88d5121621b0c60b8c632ad24e4a6a8c5d10d061ae437086090cb6498493d4c4da35a02649f6813d02661c6c227942106ee06c43af8a6314ca30146298d51190a31341cb956b0586074c1aa8245260d3546659835926be207441585d122f6337493f918e9913345c0f48b8698870d8c6214c4da7da04f4ab594169887165480943338436482403681a0843b35fc6a881d91afa08746bc83171a2e07a41c1835f0746212446a9019170e55bc1af8d7d062e) (ReplayFast.packedGroup 6 0xf5a905c73f1a1d3f860f78b6f83da2a8256fc35d06b62ce254cc58f0b1616245b742c186da0b02516c58b0b1228b24a5c36f02aa010c0e045839296482c0878e6a89d316ac23d42e785320b9a02dc5fd00b50b9e1a6829b05cd0b3e2d6847a8233541c93686bc80a35484065404b8da6173c0288adf092a15b42bd84930096046416784e90e06047408d93030bb2066c54c87a089d3195495c928d02a613da167c4270239046636985cf00a22b7c24a85830ada15ec249804b0ec23f84167870302a613a4278918902310b3e32a82cf0ced3f860288adf1ecb021408e4c478166008a5e4c44129b24ae42474b5b8c6a3e8a46bc29911ad0b762fc82dc95bf3f84028414783c2079c5b2405180a2051c0ac4a9986820cdc0cf82d289d313a427944e380d22f22167c56d0af61cb431684ee82b707bc58341478736173c8b885cf0da624441cd804b0ec2311c0ad9451007a0b3c247955f028d0b3e623931a82b71b4c028804b188e490c07a80f9179246bc1cd87b90b9e1d8498d848f0882056c3fa82cf09ca138ca3182d8859f504c18082cf0a6e1c965c18b0703d2343a167c2cf15be07ac5ad42cf83de07b454c415b88da123c220856d0af6455c48881470a32054c8bd819709ee49b439293fb0eae1824a3c82050d49051e2b6857b036613c4277815b028e0b3c7b2531b8da647862e791af07364782921c5cf122246bc1cd94af0cee1804396862d23c2123c2bd856d09ee056ca6f51e1a5ba11b2623c6d30b9e24448d7839b0096311ca2d941322f6020c98d86130c121d5a623c04b23c2490c62352cb86da0b5a921d1e10096173c3698911235e0e6c244855122f610f4a3883c90c2651e28f0c39b0b9e012c23686d3235e19b4921848f249a15eca0981530aa206ac8f084f2a487173c36991af09124ae4212943928e21c940a984f4a45705bcaa9518b866e1e82025c04b00a22ef47ed516b807e50b2829c0cb023d41167808bd2a03b443489484071dbd2f262e7935101160e543d04b1f963e2f245ae4b1f83ce07b458f500786da462a7f1d2cb091d3f8602880e91fb73d547d8cbd31f1307845b24f5583ce3c060f68b269d7704a42454e958c660f42742c63324553a0e14c82da9cff0d741af8b929cf752ec5e94a9780ca232e01d80868097012c02891f502b10b1601d9450857f0b1415f48878ec20a5c7804713a4da46f2352c6a5110e1c4c11482351cf5221e3528237045a39ea389ce7f045e3f6a352c6a50e2608941188e7a8e2741141138eba8d4b401c7f1822b1d090c260a7813f24c10c061808309045208d474a43099d0608bc7f04301a03a3bac1139052809701440ac86d30b9e012c220848f073646bc180852308d90c0636985cf0096110424791af0cbe0e6c0d9806b12221d841f886a506020db4356919f061245ac05f87571f12498414d870d04ba04fc16d43018da6012c2e78441091e01ac8d7865f07e21a9407c839b0366244402887b90ec20c0446587570e26221c37f82f70cbe1d5c386806b07e22a5c98194631d1b3d548179039046e3a327aacf551d5208b474f4f55845e08ac8314a97887a3ec4236818d03260b62443c703061210947d092670082146c29f81ef0e8b51ac687451ba06e3a9c1138ff286031a948d7865f07361d14180851a8d4b1a94a18451b852e1cbca7b8309284a07ec5104309a8de1c0a025c05100960562130c3f10c0a130a025c5d500a21ee42d885cf0da624443b081b3073646bc9d0836d233e012c3a487430a361a9c8ab87030c2a18bc315924304da09ac01f948280970e6c3b081b327420db48cf88870b9e2a5c07c88cb0da646bc02887b9122249b4a3c8205029e50d493683d11eaa00b4025870304c20c229aac29926a94e8644385cf07362a5c36987b928264e8228dc51b09154e861cd91af2a0e49b435e8703295e19da9aac13f0261221e36991af073606cc54b85cf122201443b085d5110e0db48cf935507c61d243a1915728754d561cd876103660db48cf86d3235e1ee42d885cf1222541c93693552742518ca3c9435a37a51129d0c39b0ec206cc1b6919f0b9e1b4c4889479040a020c21d84350dfe010c136535589124862443c6d30b9e221c1f194ad0af64d3e0bb854b0a4d221e02880c90b9e0e6c54b80f90da646bc3dc89112a0e49b435e87030cda1d5c309947901064d3c55081ed110d4d3e0f581ef1296128c5ae4a9780a250e40ac4a9580ce01a4a5e4159963a2a5c0f681e7152901461b7815900a126e61ad835f1371460624d88aa9f1716342c58cfa80a31b4c2e78051092a15b48c14f898f424acc9a7489d86de06c43f1d19f27420d5229fc5d50a7d04de30285f90e5d01460289437026e0dbc44e80510fc646042b69469277d218e0f28ae88fc752dc1b786d30b9e02d407280df122207040a19435246e07e4134413787324d52078cbff0a662fda028d437113a0dbc3dc86d30b9e03c41a0839929da0144090c0b710c5014648880df01ca03f41b781b9054a052c9df9181252202bc2b5856d091e470ca8587e3004604c40cb81370bb63e24752903500a204841e98009082241b23f1c1f90c26180474e413786de46042b693bf2522052c0dc82a529d63e2c81b8ea700a204841e995630011048601483f3295a01dc0c587e3024204daab1d0871d4e103483755438d26))))) (q (q (q (ReplayFast.packedGroup 6 0x2f243b287630ec207e42ec8e1b10aa36ac37f8e4908ba393451e86150ca619b43f58e4a87770eec263c4b11be50eee1dd8e011b26131c70283af0eca1d8c0fc86350c2a196c70444c79bde19046fc86e917921874263866b116646e45b586470b0215dc2b7857d0ac5191e5e486411bf21ba430e866b116646e45b588b510ee019401d83af1c5e07e432385d91b51191e19f856f1b6634ac3ff8db8898f2f242bb8347084e0654ad343bb875e37e47178bc90eca1d8c2b7857d03f2291c6c983bb1c66398c22d865b0c2a18e473284c71cb613bc2648e5b0aee15bc2f485db1a8d131e2bb83471bb90eee6f78347069a0eec27c84c709ff4c0c0ca819f061d131e0fc83bb297a18e470681f9077652f431c857d0ade13bc6fc845b0dda1a2c71784c70e0613fc72f44c7898e13246fe44c795ee1b5c6a443bb9bf2116c1d78e2f17921d943b1856f0afa07e4704865b0c2a18e41dd8de7098e36c46f044c79bce15bc2be8427033636ec27b87d28777191c1168e0d1bd656f426383ba9bbb109c2468934948f291c6c94d2b8226023491d8023027a4562523cdf91c5e2f246ee8639148d131e8dc84c6948f1b9c360868b0ade15f46f787031c1a116c6958427148e37f26eecdf90dce1b0434583af1c5e2f243b2876303f218546f7870308b60f9469544c79166131a6d8c4ef0992352a523c4ef09ff13246a444b19bf237bc71787650ec607e427f84b10c5e194430a88551c0a116c51e48558eca1d7c37c86b4896337bc258845b08ba215473085d91b61215627f8def0962117471444b19c0238bc5238e1b09fe37bc1ed8bc91bbe13b46ee8b6b10a221549088877021e48cc25886ed1bc9291e70084ff148e38a61ed85810aee12446eec4ed1b52376c02083db045e08b46c98deb00be044c6ee4a479bde1b8c5e48e010c8a18745234e1b8eca1d7caae4ddf8b02496a6eec087033e10ca6cec65128b5366637e945a8ac739742ec856290b748bca2d47e78ec239843f390aa89ff0f6ca2d400589fe001442d4d978ec61d8433082ff0ea50b2602282c897930fcc6ef8bc90fea36646cb840107f638a26cbcd9d07ea365a6cccddf07e62f243fa8ddd1b3238942068e3e9793386c1f985771c5e21743108f4f0ca219e43568bc89c5f16042b7847d0bb211ea70dce1b1bbe3774ad88da29c37377c6ee8e1a9c3b56bc6cc83f91b2d386e9128d9d080e38fa6efcddf00be15dc6ee85810921377e19f834d1c36377cadd888e9c3737746fc8def07ea37ca6efc3f30076021c6ee8351067e377c42e87f5252a19e470d8e1d1c7e100c72a4e1d882a0ff47224e1b9c8256ac72d4ddf9bbe386c72083f51ca1386e20483f71c7d377e7128e2907fa38ba6eec3f31c3a377c6c995b9068e0d34adf95ad032a067ca148e1b045a3772adfcddf1b2656e419f834d03f218ec44794bd2b7637e420a95bf1bc156ee94995baab7f08b46fc8deb082a56f60cf8dfc9bbf56e470e8419045e38a40fc863b297a377aaddc19b1b693876adc840b08260ed41f98347069a3674ad68195033e50a470e822d1bbd56e670095b783f218bca9f542989f250a46fd4f1380563c4aa5ec7650ec60ebca5e55b58ec61d843308750ab671d8c3b0865f0a2a1d42ad8ce4508023952a9fc7650ec60ebca9f5219875e4862ad7c40708263892557caaf16ca07745744aaf83be078c5504a9f82b22c8c5578ae503be2a7aad6d5ad081e105471455ad9c5e102c72855ab87fe39428b7c5e90eb118863b2876303f20eb431d861487771884264845b07752c467228e3307f6368a465c06311952bf631b916e95f32bf4588869315f12bf6348868f15f956a62cf88c8ab4f11b4004413b888204eaa91c2cb2a4556961129040ab4751442494f8f9fe2432c15bc2b71f1d568690b93d2ab3f20c41e14dcb86b21a3c6e5516f8b3a15048b7559d8d521ee43be559b83b20562accc31907451c9e36d85cf091d1abe35787270f0949263ae823d249236f2acbce1f0e3a4e32aaac069285551ee104820b001617e41104f478b523d1a907c7af28f50e1e1c3920ea8970504a254de98b3a37a2150c2a12aa953fe1a7802f0d160cf4137469f8b5e1a7a44bd4ff112d4f161af93c4a64f0dcc99353c980de4f22acac5ff0ced564e1c48c66ab2303a408e558f871a259aac6c51729bd3f8e2e48fe2ab173b142058eeaab130b547a582d2ab0f0b5cac2c337061d2eee5dd8dd717ad4b8e1af92e2ab07005400580ca91af04fc46b557b9d4a089c81a557783da2f4aa1bc62d286d55be4aa956b83c2263a115cea1206208ac82d55698b6e16e42da8c02aac718dc1ec4e758222042473a4f739dce04147b9555f95d62b84aa9d39d1565542e6fd8492a9ef15dc2c08494a9db1bf424954eb8b92149a24cc5730931537e03783f0a983005400580c2a97b198c30a4e8580860f5223cc4791d09091e12386888487185412194c0a97721241d154838bf20fc2a38c341066e0b52a37c01d001e031aa18c1f9286151ae2d78784a8d34ce415f8e011b26518e1178ddaa8b715dc2c0848e9e6b3e5c0dd8f34a877104c875543780860f5aa1ac3b30c22181c3a9852ea86307f4135542d9e9e11fa46bc4bf11ad4fee0f68ae8a74313049c053518b5e46b40468de2a6373a941159034a43718c490d86bc9297252c1e952438c5a) (ReplayFast.packedGroup 6 0x21542a98a29123e006c009808723b2127c2548a3890ab17fc30385530ce11f066d8885514d6181c30686e101f21f0448b83af075a38bc00447c193ee29c430685ff0d6a1f0489d89b5151121564fb8a7114d6387442a87c1234b0ebc1d690f5222e0fe489b4e1d894e126c51c4daba80e50124fbc60d0c0e27dc2e185690dc203e46d582c90c1a17fc1bb93250d7246943c24dab8c0e183437089f70b8629ac07c896e93ef1d7c303860d0dc20ebc1d884911bba03ac6d591910b4227dc5354b119c3a2c4291cc7971bba1f2a8d9c3b1075a16b4060847c81f30ebc1d885d101f212424ccc92903ca26624b7d1b312dd48ce2d586b693ef183430386e103b223da48bc9f7122e128c51c48f791ee23c40f2892a91ef078447b4dc594221edc53e49f7894237124b7c90103ca25ba4eac58b0b72079c2f088ab13f6228c4d288d51b5a387c4ea497b93ee079c4bd521f932a079c50a48f783d623da010c5cf075e006c1d88021243e123a8ecc3af075a4764a0483f9244b101c76151d9875e0eb486e87ff221d229e43788a6a3731ed4a4051a5a30607148d251b383de079c47b516f83de247a83fcbbd11e13c6e02594489c7f288c8bd8e3e9cbb06cc72e4f138b1a162c50a88cf13ed3996354939e9cc716342c58a408c430ebc1d885cf0c4124fe2c7858b127d18462ff86110e62363c3974e5f875e17340bb8187286939763b094d09cb726a40914e4d8b5e0ddc9cf87831c9939561ba86ab0efd39461ba92a2919f16ac4674e4d8d56378a725c3b1075a16b405b847c9c934c949fa86b883930ddc0e44e458b5213da720c21520a138fe30386110eae1d4c719c39b282538be04284369c5316b49f14e25a0321a3446d886f08cd386e17790c29bdb1f240914de7894a44e26f2c35f26c137861b291991c3d377e2e6934e9bbb1d7c0d885af2321371625589089b770b6c0ce82d48fcf0ebc1d687e6919f0ec41d69336886736cc21988cf0bdd36e648f81e912a936d63d98a109b6710cc6d8c6070bfe19ca6d5c01b002648e40014a478362168c30d49b5948e29f24d5c9ab14721a4c4da49ab8d1a1a3c4d5443395260ebc1d68433145136a62e085269a9341fc7f782511e352a4e5498a83875e2a0c6a483f7081e10248874da38742416a6cec5a30bd535261d783ad1a92438420a90dc9a93100c1fe90ec9a5716849f04bc98ad24562549c3f30c0e17fc1d78a93179219dc88c4bc9875e2a4c1d690df08164432549c3f30c0e17fc33b83ad152643ac1fc912895270ffc1fa90f695070fcc303959494ef172c2c24a718c1a181c2ff86111506504453887a514ed2a0e54187ab0f4e2a02541ca830f622a4a523c68d147924461cb9170919f1bf445948c78b3e506a459c5c31221216e2e1858490ab0fcc30385ff0ce11ffe20994be8fd7166c9ac8bfa8fcf021421a47d38bca178c8c846dd875e0ec42e886dc8e3f201443e84d28dbb03a4248463b951e0ebc1d88a3d0942173c53e86218da6123a30dc7610b8a46421e1c4cf0785180e01b933082cf2dac205816685f30bec17c45f38bf2180c35c45639eba041475344c786d21a3c2c6877089632ffc29a8bf6878313c49a984f2877719a460643538b3a17a21a8d0890466417a164d1b31bd903ee6bc86691a71012601a83c0800b37e41dd888f067e0d3407d8049000a4a4c2728db4800b0eec00282c90c420d4c258835086a70b2400283bb0c4219741a842c9809203ec1dd863b0ade15f48f78562809303ec1dd863b075a1d943b1852d10b60eec31d80fb0a5a516c1dd863b01f648746fe83bb0c76001402483531b7e0b241a84049877618ec07d852d0c421964002888f054a2f2402491ef06a10d4e1dd863b0ec61d7c266872f1c190d466f5822d1bb50126706861b1be6376c709805d0e164aa4463871e800b03ec1dd8005085e3802002c0fb2b7201241dd8621111e21745e487f51e9e0d446f98153098a0a9419f8577069a15f416b92931c02194c33c85250d5a1f9c6e280051cb90d461dd8f4f0fea03ec31d857d23de0b240cf88ce81f70d4407d95b91be503ee1a88df303f20eec31d94bd0cce03ea1a8c3db0eca0eec1d687630c76216c02483bb0c420d441a98e051c0217643288da90be638221a9c3db1b3a368a1a8c667077603ee1a9888e8093131c6c983bb10ba1a2c1a8833f04de1fac3e983bb0c42223c02483ad0b0215dc1a6857d03f2124436e805f0226023407d91d906124c1c09847eb877621743458351067e09bca2d87d3877621742118a9701721fd2323c4a31ab1190e2bb856f22dd131e26380730d160eec31086432b72367421d86468c87131c039868b0cce190c323c3bb0c7616042b7857d0fea3d3c24094b12a460b2446746438cce131c03983bb0c420f9421d4563859213ca263c3bb0c42158c32e84c70856223c039835386a20d4c1a394692961158e1dd84c7083e516a263c3bb0b021a2c3fa885d0ade120405c8bc902222bd2258c66328b50eee26395b71c0207e42638563297a185c27c84b12b6e0eec0398df917921bb46f78f13237222cca5882ff1c26190c33545638776131cadb94631c0112c626395b7077607e47008e05045e18d4a5e8dda877737e471784b103f20eec31795b71c4a158c723845b28b61d943b18651147a18522b1c4b12b6e38943178df91c5e)) (q (ReplayFast.packedGroup 6 0x10346df81991b2513be70c88410caa16042b7857d10aa4ae4281928d09de11ec6fe8df91c0a37bc706845b081213246944855ab664a2432a92b90a0615bc2c0847b069a0d1c18a8ddb1bf238147098def1b92116c1778cd49083210470c485383b20022420cd990cf11f9e2fc87508fa704a48ca833722b11d2e22085c30dbe47b4a198e43091e1d2c3a680f707e113ae24084eb23a903ce0098391047e0a5c42080f3036e53fca908023152a54da35bc34906760b4a1f0c6b707c22cd40ef8b9e8f831d7c3b087c284af080c12b4797802602a46234777802602bc98c4025802618d4012404f8026013c00146e19aba1ebc67c46dd8dba1b84799845b1e591b8622f846121d51b768958f3b08ba43e2311cb1f17d2188c5b946b78d6e07840f38b2c8d6f2c640f68b988c430d649bb40138026188231dc3b721e1188653586211422079c4c746218dba45bc508461ba72a4fb2308c0e7282d183643e886c8c0f168c9ff45ff8b8a1e620b3c61d02cd14862b785770bd9120e1b581bc88670e3496f43bf8f4e4e72085ce8b044e08d482c40a38146042c1128e9687670e34924428b81d60a2a1d7c19f032614aa17cc25121150a0614082f8875b021408f428587fe10647604013802622ca00dd57b1fe1004e009801b14d610cc2a98a2880270ecc142801b14d6168c0d8843300260ebc1d686fd0fa60cfc588819b22b10ece00d8a6b27560a121d8c5530ced0a161428a1085931e8c99142859b721b744aa81df131d042e817822920c503e622e8f3c8103417c1d090928037004c36086210036042c2908483010207bc241828501f224ea142c0130c420b2414283b1029a4fb430842858906004c31082851cbe25ba142c01b145a1b04009862102161484241808103de27ec290810b0b6e0efc4ff85330bc102062db83af075a0ecc48482851202162c1c1878f12de07b447588f110e217842988a93120a3d1c6ef80808907042c00d84830f5e17fc731893f273228b2241c01309063c4c2ffc6dd00261b5c290810b0b6e1b0430688eb10e217842ff86068c1b4f0cac7878e8c0f178454180088a43148436e898f0bbe042c36093c311ca23540f081e70c0e126c004852100260ebc1d68085086e1bf437c811f0c1a4e7cab7460d9512255405a939d1349181e00d897a8bff14c43f34521923e128c00d8a3c8907188416443bf80261b044509169077d0ec61d683b3029a3912164ca110f5e2a3a142c9010f5e24a2107c20f04d5076e76788c11db9006e1d883ad00360b3c3e086dd2add008607389108037008400988cf0036042e0098621151d0086010810b00261ab434588cf0c421b040ed8e4b0b5a2664370828511ca23542c6877106ca0da48c1899e850b16dc00986c127861e3c1c686d712cd076e4ae8957125e24ac2c6836903b64f0a010c6dd0026233c31080210026233c34586ad050a0b2449181ef14290b262c682c90ee10a161d683b10026233c34586ad02160a142d6847d0132188446988db22d2207c24189bf14364d7ca2c89cc8907004c36085b7077f1e3c1c1838d0dae270a164c35f06d22692142c0130c421b044ae8957125e16dc3d3858d06d21b5c3b8893311a60e349a1410b81f21b74ab54021951e006e3d38a888027006c00987611b6600842e2810b03661f4c71f410ba7e6042c4638a470aa60024142849d0a410a164a78a0903be2622085c60d0bfe1a2c35a859f005e186a010c01b002618342ff810b077e0a140108e4905910a1672e877705090efe53583b1075a13a448b85cf177a3774ab7410b8f9629ac30685ff077e042c35b91b30d690efe00982850591042e00d80130f0e0ec41d682cf0c75006e00987611b6614c41d883ad021621543cb83bf003629ac1648dc512de06c49cf8607232216cc42980b70905214e90f858d0bc2228c46a897b293e22ac0f389a48c0f4e7c90f896f1b8a16b42d4897b13aa263a00dc6070bfe0ebc1d685c50036154c33880090bda167c429911121de0fe4898401b8b42006c19e91ba8f2f215408580131b661e5c46185e514d648e416488f712762ef407c48f783da07bc83f48c38ec239748c881b11c06506c42987bb05912156009810b0c1a17fc35b88551cba1ae41d883ad118629ac47b847d016e55ba47bc013021618342ff86b710aa3974461896f14d5230e9f9801291830fe477c48558c1a17fc91986b890a726ac54089bb0d2229023e0c91f03d62552370c99503ca248a085c0130216291c91c8a6b1b8a0efc1d690f5236618342ff85cf0042377405a86b51e7244ec2308a3c877f004c0858a4724720a162e98e3e82170a1436e82c9050a29f40098db30dba1d849f986070bfe0ebc1d68553077e19c4004810b0fa646921dfcdb515110a160098db3050a173c3b083bf0fa638fc010428592aa29ac07cc1eb123d006e2d0861a802729f400986070c1a1b841d783b1003603e42e1859f118e12443458285005e46446fc8005075e0eb46f98dd31bde214c6ed40f98036004c303860d0dc203e43608a6b151e12ac07e87ab0b6e23dc0f283ad076216b423e8099059e1a2c8d987c112c6230440d88c3065e0c9412c47c187620eb4167868b0de5006e00986070c1a1b8448f80f9075e0ec41d680eb2602124423e85c3016e0b22009c6070c1a1b846d983af07621f042e1849101d6) (q (ReplayFast.packedGroup 6 0x12dc2a1896e93731ee43c146afa54a1abc8fa44cb8f76132a013c9d1004d23be47e88ef165a244e0f68912926324c44e081ed165a2712013c375004e26e24e8c37513a136fe05c9474937307f40ff860f137136e619b8bde93731d7cab0499b87320d52496c9b9125a113c4cd4a85950a2832496c35b06ba24b26dac553248125667d3839b12b136ce2a991fc9b630a5445f4a7d8aa617ba51ec1fb147a410411490a48c1f0cdc6cc860f0c02184c53e8db10b5e4c9409086b90f0a533c8094db194fa29ac0fd81f92672067c0c98d99133e4afc7d34daf941a29e43db82c914cd366648d8981941a26040f78a6697330c6414a82ba93cb113c39a49d18d5650c24a4c94901fa07bca05428983f607f414449cf93ca274418e89ce930303f400f85a113020ddc5cc932f0f7e1e0c6f14d97a0ca3d5a6c9c54723f92e664c085a10c1218040fd81f927da364c5cc819d2481364e50681e3131534a6300861327f2404a539c3711c61272e1c1837f13951a6e2a4869a930325440f48a0c91e729cc4b588f303de2602539ca7303ce079447e4a739402078c489495992b207b4539428987320a2265dc751062932ae5968ca792a2311e0f68a6693f727ec5454b998ce6028a596cc47165a15242e086090c262e6493a81770ea614a42b5924097332e644a84c4792a22cb47198b98965b25440ef898b12a22cb40f48bbd1235308e24e8008983f1824309928127fa5122527c1ff03f24b6204dc09b149d30662a79250804f009ca184be981d24b0a596c951165a49d45ccc1df131529668b48a58965b2cb459ac31d13d52cb654589fb165a296652c8dd713d52cb64fd88ed109a0e0c4a8835d07452c7e2ce8b198a9e4902588c7bd13512be62e29196957f151c2f74abb8f5e2a2a55ac58d23712a260d98a888dab16acace42898daa0a22520c1fb03fa0e5c520499b86b20d6c4cd4a938b6e1e3a176c75d047a1b0c1764a8f8f76381a542ca850f6629e2544c7610736467a3cfc79f14cd07262d781c8950707ec0fc8fff2b4a41a2540c2031ff520264049014878707ec0fc83c31c0129f60fc81fb14e3028c535c6090c0219ca527c1fb03f23c5473582271e1128a65428a2913bd291e7fd903d044e3aba520c0e7050d28f60fc8ffe9473021433b4a2d9d3e089c8174a298e3a293a50dd0350452422250ac0110032007c0d880c300050cbe46d88df103e2134a8b832f074528462cf930e9413057c17949ff8c1e18048b183730d6a50c24cbc3810706265a4f2c31b063e2792242c1b10ebe0ddc8cf40c78022007c0618485018d27ee3d48a848e971d2c2a9925093ef0cdc18549d5941a1e7e3da8a848d131a644ea879f0ad215d48dd833b0d11275619b8343237615b434447498e92259a4e6c6d50f41270e033806f260126fe57c8ab515761a3455f40c5802a002c06249bb8b920f8c93d4995802a002c4ca49b5852e0c8416b49ab8eb6164c41e456588ca159426949a58b8e24ca4cfc0e9268126661cb80e703a526562e3891701c207524c7c62b237926269b4889492f708d481646af81b6004a32dc7490e86185226fc5ab0d5e1d7c0d985d1027612e4220849524f625ec32d84df0f0925ee220849524f6196ca6c496f87c653aa012c23f23960a1c8ce802504d1259e2e58798899717142d0879d09961e7a4b1c5a3278101f6041807d004525761ff84ad24524b924abc08d007e004a4aad1710d070cdc0e346278b42171c1bb91591f52508498b846d011a004a265c65923761a0c42a40498c4e132c024465b8d06196c30a4791870616ec3c8850c929f39d47b9493f88fe37c47f8493b8ec20e6c8ca4935896a16d428449338b3e17b2497c16f02f21e5a3abc757110e1d42495c04308f20f64092c6370f09004e00981248487004c12149298026515a184c01306111f8e00987e2913b004c44e4923802645aa48fc013298d245e00993069223004ca6146c980261b22484c0131e81241600994789203004c8c348f780264982076c01301d9225e009889691e3004c6d746a780261a9a34fc0130d3d1b2e00986ca830b004c0c2415180260542394c0130e51233e00994248e47004c391414580260512463c01326e1230e00993448ab7004c2ad4471802611c2460c013246d22ce009922e8e43004c3904855802647c230ac0130c29008e0098022908312d4418c5932b2d1f0601e83d28117022c187821a806b00d4118c0051ba500d601a8deb046608c22bec7630ade1d7c2be87310d7e18dc27845818b021f0460c868d183d1f06349868f194d16066558c230d2232ea118c0350b0200146f58dd30462364a2c0ce011c32190c70c87c10b021bf42bb848f0ebe38643b087c509df15247d0434d8cae526a01ac0351c020d3427743c38786376a277cddb000a0f0e1148dd2869b00d41a68577068e38046fc84ef078624d420c819f1b250f0e2bb8347091a13f41e182fd2b4d13be2768df91bfa10542c0857709de12421a6c035069913fea818848869b516c1a684ef8aee0d1c8db95a6869b0d1c1a68e011bf20f0c20c84150cc6364c6fe94f709fe4bea1e1ce011bf20ffc6f941f58df646aa01ac0131c321d943b184ef03f6195c6cb86150cf2140c94686170c5a1bf40028df91ba638247028def1c1a384c0fa80350cfe116c1d286490e1617dc4188e210786) (ReplayFast.packedGroup 6 0x7f40fc801f0762009c281867722ca0bbc0e880c3013610bc23f83c3136227cc78c8f2108b63c721e1c049004e182428183b103f207f48b281d1018d026e17783b103f207f43048049004e140c8b281d1018e004400f80c3134223f404d893683a307ec0fc86090c020ec40138677010a365417781fd0092140c8b28a6b0022007c08e811f01960f0c3af87bf06e2538c8cf82cd08f6068c0e88fa688f7283430486010762009c33b854b05de07e40fe80490a0645940428a6b062e0c841e1837101fa1ee449281fb1b2a1d7c8cf87bf0f4624b41d1884714b225621e1c95112922832177c3b10c02184c0ff81f906de052c23d4027876207ec0fc8a0d2672009c04288ef018e113c0ab8a00804f009c0fc81fb2672064c0cf83b106420f0c24282ef1fe608a481b448583f207ec99c81990762180430981ff06de11ee2278d8f1d390bbe1d8832103f207ec99c89eb0326009c1e182ef144a105481a42ef8092182430981f9045208547cf82ef08f61d4c3dc828912610f0e00c801103f60f0c024860903fa184c00f90391f8227ac177821521461d4c3ca87b905122274498402783f207ec506933903260ec41908027010a121453c402791de009c063448583f601241e18609002207f400c8613003e121481c8dff1f8227ac17790a30ea61e54953889d0fc63e9c1b88b2c890b19a451240c7818e23ba23dc1f91ff90ec650680490c1218040fd861303f20ec499c8a6b0a060c8c00d847b033a12142ed895f0e62291c5148a67029a2cb24afc0490c02184c3df87b919763e9c0a687351bc523ce903857b2a0911ee0fc81fb07624ce4535801b0c12180433b861308f64fb43988a47145216a42a89283090a15cc2ed85e914cd11ee191804908f632aa380c1c103860cdc27fc56908d90ec61d8819f00920c8c27f87cb0f862cb429dc5c50a37168c2f444ff8326066418b80490f46146c3b087bd05124a9c1ca88f313223e9c4b2835f1c4248548c280490f4638a44c8895f09fe25da28dc0490c1207ec30981ff0f8a2cb42d19159066e0c5498687508763066402493ed06460ec423dc7bf0f7232ec7d343b183324fb40c9819f00920ec43dd898a8763012495f87c8809307ec0fc89fb076236bc506847b0a360124541451b8a360ec429d8787265a2aea29dc51b076214ec1bb870093174a9c7d34701951625447058c468a77146c1d88a8b1512382c4c581e714cd146e23d851b03f607e40cf80a28a371824300853a890b07ec0fc851a88f70ec4242898108f6246a242c3b11302246c1d886010c2612149cc89e51c0d12161d889d10022007c24286a920a512160fc81fb07621c04a64447b93a2004400f847b090a414a4fdca83299201260cc80488f3f168c96d43b1876207ec0fc80a3150627ec30486010f3e2afc33b49fb87622a0c4fd8c1f15090ec61d881fb03f206740cc8a17299128f60fd81f91fde40cc112905c939728a44e58ffa876301241d889fb292a2a121d8c049147a182430083b10f3d28f60248a178f3e27ec50685c51b3a2cb24e5c1fb207a089483340499f1a07ec0fc94c9150628f48208fff0c12180433b92b707e610c4214907921364214024864f10a2484419a81931f8527061c69174932f02dc08f447b8b42180430987bf24f24cb435487830aea1df4539847a92d7153c1a94949965a311a477c8ef13022522477cd9911dd24964b58383132e272c520892492d723f450b838f071a25ac52089c09a53012c4d4460f8b8e49e2242c48506ee183c69487bf1c0d39267438e4920aa089c7794e49846a08a474c4cbb8c1207ec30981ff0726504c0ba8cba9c8b0dbc090427f847a09fa380c70115772aec50647018c12180436994490e020cdc8dd924d183e0f8c33b4abb9576299a6d5d4051b5644dc2098ee89c7f03a44aa4a6d816e52324efc31f13bd264653681e7132125964b281e7138938c611290589467435c8258229201d26c64d08937014227ca27fc38103ce0e8c51984ff14d9257e4af81e7136138be1b4939d0d26489a085c10b1d163fa4117902a92ef25dc9ce895e9c4306c41b9919e93f727ec5064e1d8da651b2527c58d252e387a500c6010c26031c0a5872f149d275685f90d50816432a4a4cb2d1291031e1b7814b018e4efa3cfc9d50f3e2802516c1fb03f228b47f54e1390ba011427a4e0d8b561e1220ed34d27be1e6203ac66900ea1072102c20512512f265e4846c8c4b1dd43124e09853a4f5a702c60b0d7137f625c813a9be71a4c7ee4defa7da2a3c2738e0a9bd706c42e584b708ee29226f1c37728d5377e31586290ef91a0e0ea81d30ad21a0a582c2cb1609223e0da88c729fd2106447847e895f04d442043518a92066c2578750850f0d447f84025872208fc14382170ebe0dd401288c7036a54d2012c3750ebe0e4411f94ff23be00926eec5cb1bb90be617c8f1c93ff36b49934027804e27fa49ac533126924ee2e9893a8fff102c3ff4ddd82fa4a6a344c7b90d11189e2428626939b0e644e64ddb8c564992263c62f2a5d0abe3d884c684f30d84157424d84a209320b2c36702c909de13c827697bb1d7c5ee469583661a52403c1af23190d2e1b088068487242412142e786960b9a6e9c36b27b52c8e1b4944e9297363c4a542bf800a0afa58ecb1d164537262e5865b0f391c6614f87189b8b)))) (q (q (ReplayFast.packedGroup 6 0x16ce2d181af00420e941d583a90f7e0ddc703871b1baa13447168879112a16cc2f3493992722a344af8953128a25944d4898183be26324bbc8c71ef5259628687bd14f5257e3cf894492b7196c94049458a1a29ea49cc549127124f60af899e92731d74298844d074a0eac1d48a5b0b76153c5288591126e49d44c681af03be22544a9887927f2134426989e102661c749f68a86926f294452d85bb0f0e1d7401083a507560e9c1d4875513da1cfc283888510f620f426981ad1c7204cc4a98f79262524be8cc939c92370f4c1e8800b290523f65e384d28a1b246c28685910b4247f43c8c54f14a1143628681af0f2216fc48d875d074a0eac1d4889510d223f42328099235a241248dc50d120a1e443c386e30f864eaa3c8c8fd12362a1c47e8791125e24dc6f78a8c926f2a341bb8021074a2a3c3dd8dd521e924be54687910b8a1e8c9cf868b1c0e1c6c47e892f0b460e941d583a90b22118c436887d09a214c42f5492f9bde294248dc3a5075224da47ec50d039600846114791920a143628689530f2226342d085c7089a0084a1093ed235a0ddc3af81b3074a0e9c0e2813d0fd624ac2818015089205dc2c2826120d522268d680ab28424fb43f5c13d0c111e46543898d0b8e143401083a507521a343d9859706be406449c88db10de118c235849d013224f448185a31c7d14364c681e90a1a1ecc4448bbd11f914360f487910fd62ef428688fda7e624823c8c1e9123a267c0af8ead03b249fc3c848898f5a2a323f5c021093a25cc5de89028a1b0e941d487ea804323f44c6888909f624bc2e3802112361434507899f1d5a057c3c8ca8d13921b0c3c84889925e246c2868a0f12b6161c2cf85a30b4225142a380e9111125161d283a914be28bc4a28a5d0f5a1a341ae901911b621bc23580850132357a4adcd9314b525662a38d9312af17bc4a8c5a10f85246e47e89511319143648d850d12a32ef4497450d91fa14344c6488987c64572286c951151a24bc4cf815f1d5a283c4ab8547150e27b452d85bb0a1a22243d488eb1bad255e497899f02be03a47568a0f17d2457436083e30f230eac1d389ed14b61cfc3c849518c1e29ea49bc35f0b2e1a343d989369293168c1b991610e42456249cc35f0b2e1ecc49c492f8aa624ba49cc3a5075212943468937a6b24062498c29706423c12497c8fd124a283c496c1e912390f2e1f194eb26e6522c25e84bf0dfa298c24283cb066924964c6930b12a5248e2b5896e923f4e7434988db10de11aa48dc8fd1319245e2e385a30bd9244e4fc9399127114361d583a70e7e1432488c0ad017a019401149098cb613cc31b941e91fb23f4507490583be254a47ec1df11f924063a6852a91fb154c8fe85a312a5045e042811691e71a345fd47eb8d1a1faa2acc95b148a1e2c49344cb872a132a26dd0230acd135e26b855909b50afe2e7947c8207040c15f87b50f5e362a15fc10311e6348a12ec25d057d23dea88872b26fd23ce3d38d2491e308fc19c829d04d64674020802291df23bc88383fb224923be209840721d1233e2d4814509ed231e1d483ab107912e61e285510b4a05347a388f31e1612ec25c81fd015a01f4336843c91870ddc2d79564915f01ac8b6489d8b421e1230cc6a70c32025a447c13d0d4d216665a8d630e3a35fa3e9c35b0745004e2e884410b5a0cd43e98347067e11b400991588fa706c43e9858490ab0ddc9a847cf8d161e8c9cf479786e6071a3bbc29523410a461a082908e6302e49b640258b864baa008c01100491ca6008888e8e4700446e446af80221aba390c01112ad137e00884de8d9700444ca407d802201f2364c011125d196e008865a8997004426540f3802203ca353c0110eed1a7e008879680270044009469d802254fa121c01104851a560088c6286130044184464d8022248a30ac01117b9184e00892188c13004448f46018022245a281c0111221132600886c8890b0044484447b802224121e1c0110d290ec60088900866b004447b40ed802203b2183c0110d4d0bbe008869e85ab00443654289802221620c2c01103090546008815083ff004439441fd8022233a0fdc0110e450516008814483f3004446341d18022230a063c01111e1030e00888ae81370044390408780222152024c0110c29008e0088022804f0c1c3c0401f8b3e17a42ba878b016e4d9c508401995c22a6c0ef8aa8802307ec0ff801f141a009c008809b06de0dc4596801914423e9a00cc011166a2832008c01103f607e400f80a30c12180451c8a2c802307ec0fc801f0146004400c8613123626040249529013628b47f5902f20ce1f3c3268087086228f482d83f320c2193c264869d10a2484419a8fb7031a13d4514409b93be2832024c027141a0db40634027813628340fd81f9003e028c30980c3130254a40138b2d038a272a013c0c31302009c0fc81fd03f6007c05180490c12180433986ff04d6285437e809b0eb2467c3e28289072a2a244e781d1138a556c6cb41d183de2832061c0271235026e0138049141a07ec0fc801f01461824300861303fe0b4c16a814b02a62544397867313021efc4894027809228340fc801f0c02184c0ff802701360b4c16a814b02a61cbc3df8ca6813728340fd81f9003e028c30486010cee02144ef8a2c804f07ec0fc8a71003f012430486010022) (ReplayFast.packedGroup 6 0xcdc05780a503a60f9c2358a3f0b1629ba235c0210b1a165c51a43e7813200841d283ab07520f9c5378a35130626cc3ad81af0b7a1a4c44a886908d50f9e04c83ab075216d41f381af150e1d6c0f3889510d22742283c16f02f21a9a1f3c9cf1325074ea2589df0c02074a198c93b1226155c9f683bd284204f43ef850707ce25f44a289e514aa279c3ae89f90e7e1ebc19843e7a7da46b44478079026602641d283ab0752134c43f886f110225e4482846b0942126c345898712e603949cf83e729da10da440d3ed235a0294a1087ea8a0f4fb409e8133284200841d283ab074e292c4c184d3128a279443c8a7513d2220c2dd873f0a0d1f7e01089391496164451a455780421f7c2c385570aba35348c184db14dd1f7e01083a507560e9c4ca8133029204f43ef899314de294c4ef89e509a647d44f788791522220c39f92ee8fbf265409e814902660e941d583a90eb62594269887910fe2204441886f0fbe27ac04c80b5133a25e44af8960933b02d404c8021139e27444ce8a3493d7052c09e8149026600844f5898313b6279438e89e91732280a4f5c13d02920e9c49a815f131a1a0e4ef868292cb0084525897d13be27948fa89e712ca295439f8330932b00841d583a7132a292c529897d145616d44e781c10e0227e41b9815f0f6a26b428491b527392656010899514de28d44c189eb133a280a4f5c021074a0eac9df81c113b60dcc38e89b3138f13449108e16933b00841d283a9013202bc05280b50c0226cc4cc8693138e11ac7a4935e932b26744c989eb015e02944ca49eb9b7207024cec5b507560e9c4e793bf03820dcc4ce88850a12057c380896d12d227763da89a0933b0e941d5887b11aa134438e89d713a626743da939c939f026405780a5016a247c4cac601133d247e1d283a912da25844bc87b5123d244e49d89eb122624e62c4858b1455244e49d89eb132a24e443c89cf074a0eac9f6813309a6079c489493993d626542de81af07560e9c1d488831272225497785090e72058c4f689dd03ce27d24f6d1ad139d27764ee93ed139d277604c8133111e27741de8a9113de0e544f6890514a527b625082bf14fd27761d283a713b927ae4ca85bd035e00841d283ab074e0ea45378a4b146a46b49f683bd0b22223c09984d310f2220c44a850913bb388c0e6806b1b6d26562de81af00420e941d583a90eb626548c193bf1b5a161c04c889510d227440f389b312be28d24e8c3a50752268c4af89f4932b16f40d789b709b7008452584db13b524ee01085ad132a1e2c05b9183235a38a4ab6813d0c3227444c18a6f1276292c4ed81af09b5274609989d1150e25b43da89dc8c33071c19b89df03a625540b986190c01277e07089de93cb505c4bb89df81b6008a4eec3ab12fa20c44b449d18b6a26dc4e7c1e7142526de0d781e7136d272e0f281e711fd27260f789f8938b07bc50949b793f2136c4e949b1872e03b40e949a18b26249249dc5ad004216ec2de8a75130647d4220956d12760cd226dc75b074a0eac1d485930e3a136a47ec3a507560ea42c488fc932b00844ca8a6893034fb48d6942113012656507899183de24724c5c601254d260605687ea92ef03840c143318b6a0eac1d392ef126e1f6419893f6914f1784453846492cb294c3d38a5492bf1a4c2354145828a4b3a495c0211cb518662ba8618877b0ddc2d7892b0392011c1de83d90c66378a296c065290614b24a6c02114d10bd610a82f4928b4a9c8d693ed0e4247d2482c3a507560ea448249418a6a134a49cc3ab07521d742dd8894926f0eac1d38976920b16443c8c4650c1a134a2b3c3a50752165c9ac939c80430084507450da3ea12348f040218a1a28ec2cf8567151a17142f48567151a00843c88953177a26023c8c567151a1714010850d1476167c2f687a327e62a1c29883ab1c520484099836f13c220c43c58a508acf00842868a3b0756241429885671c524fd40908133150e0dbc3d489e110621e422b3c9050a621d741d283ab074e0ea44a981ad0a921e4452d85950b76159c43e87d909a613442848507026604d438d815f0e721cfc4f089ed052e0c84ac3401faada007a2d9d2e311c900862868a3b0b66171c010859f126e49dc54349378b66171c2cf85ed123a241401087bd151a153c2988a5103d21ea42c9892512a618fc4f049058a1a2412010c91d0b66143401081e91476254c546892daada0d2e1cd847a804329ec2d981d90b8e45ec286802103d2289c51d89ed1392254c254859f22c618fc98689b713c2296c6fa834a920b494451d45b3931a078c48e450d8a1a29ec2d9893926ad179e3de85c50da64a046c885e7249a197c99f45b38b66167449c91fc8b6716cc52845eb8b4217aa2d9c5b3127249042c885a30b6624142e3917b089a254c546892d24fe24da492c3a50756387c38e9222920b16cc5288905039624e44968924920b0084513927f128916ce2d98a51128224124a2c53514b525062d18021144e14d49868a5a920b24144c645b3951a1d7428685b3149a261c2df894103be25324a0c3a50b220eac1d481af112a21e4269813309a2168c79f93ed13ba1c7453f45b3927216cc4be81df249625022d9c591151a1d7449c83a507560ea44c681af0b7e225443c88d309a604cc48285a30b662a1c3d48e1f1e7e27822f5c7bf0bd5)) (q (ReplayFast.packedGroup 6 0xcac29988a70f421864719892686af283c0f7858d07520eac3ad83310bae159c19488d3112a06bc0e984c5038a4fbc1d288fd067e37ac3c588a70a6e231a194c1d30bba163419481c5029a0d5c3b7871b288e0e9c4fa89fd240614dc4f843a7865205342c685dd038a0d5c3b7871b288e13140e981e703de23f43c5920310d90e962ac81ef14310ca60e985dd141e079c0f782710c7e0cac70f832913c50cae4be861912150ca62998e1f13b238cc4b44271948a25e45158e330a6628ba0e9c5db0bba175c2c6875b074a0eac1d483a71206074c44a886908ca02641f341d38656175c2ee85db120616343b8868b074e11340d781d309b62a340d781d30bba09c402180ab0652262c4be43298b1a1774194876f0bb6387c26689e10296370a26dc9ad137a25842998e33135d074e0ab81d303de268a195c5d70bba176c481858d0ee21a343ad8531074a0eac1d486af01321194434886f112a0cac3b7871b237e2a341d28e3b09b6052c6e084cd0096293226dc4db14a11abe2eb85dd0bb6240c2c683a707cf4fbc9df88ff09b64fbc4d68373038227e40a481e707ce07bc4be888107361aba481c58d0ee21a2c1d3844d0eb60e941d583a911a6236c44a886f035e119404c93ef277e23fc1388905120625f2482c3a50ece278438e86bf1c6d09c69f78f5304e123fe52a89e311fe26f2138d3bf27de06bc2c68271120625844b488ff86e64e9c47f49038736504c47a4271a7de26b44be837304e24a9c0e082410292180247fc3a507561c7470f88f9a4421362436c90f0a6e240a2b3c3310ace21b247aca5b0a662942436ca5b10da14dc29987a70bb623d40f381ef11fa0e9c0e98a1f110226b405a83ac83a7055c0e293ef11f2258419c8337015e02940e948fd945625e448388fb9b72071247ac9f913ea055c1d389a290db296c29b853310da231c0f781e511f623d44b648fb8fde05344fc48f594b614dc299886d118e07bc05680bd0a62180452881c5029a27c419b8e6f2a09231e4408903078a0714ab693ef1e8e23fc19b80ad0ae612ec0f38023297223d2436c0b70c3221b40f393ef13f1186671480b70b5a1862436d3ef10d9229e2c6875b07560ea44698895035e25fc45380b7121e07bc4fe48a78b5a1fbc4fe81ef121e1866ab6813d0c311dc61d283ab0752118c43788db06561dc2440c90f0a66242a436c97f0a6625f22b3c7a70b6e16343ad81b107560ea42b381c502ae4fbca23833706ae0cfc04c871b28261dbc4698895035e19f448f4567866214c452885390ace05dca0983bf06f621b444083e313e207bc48148818f4e16dc29587390f1a239446a8e1f11f607bc4e9487f811a068ca328037004521b6a0a817702964efc46b81a3011a01f451345678ace272c4c645678a6220543d087a70b6e16343ad83ab075222542b348158296235c9df86a702f601e40d147a1835e26322b3c8d309b7387c4f043e783de079c485897d077f2054a0a8149027a277a1d3c6930acd004e077801286630cc44a983e7129a0e9c52d83bf0f4e16dc4e5898d28260cdc0e289910b1a0e941d489f91342274c9df863f0132136c45389f489b723fc25189f4877f1e84714858d0f4e16dc3ae83ab0752205426d81af03ce225446983bf06ae0dcc3b889a30d2627d21dfc7a7102a136c2c683a9075616dc3ae81af107a23949e186c1112a22842f088d31c5245640e0856d016a28ec1df849b295a269a26dce290b1a1e9c26d81c1013202d448f44db9c520dbc26d8969134225f240ac177282650543808341066e03848ac94430d4d1e863d385b70f0e1d74099887f008e053443689a10f4206bc0a5813d102a25a243fc13310fe2924436487f8ece00841d287a10f8a38ea436c9f903ce052409e897d102b277ca0a45098b5212dc28447df808e3d2c9b28de2874f283c1f3894d12a60cc40f781e7074e2974487888112fd0e9e2db875d074a1f7c4c988f527da4e649fa813312fa0ef44bc88fd1c560e9c24d854b00111f7e0bb9413282a0d0419b87df27da1c048ac8921015e15ac09889de8fbf052409e83348f430eac1d48593178e0e941d5859309a51a6623c8de287cf0cc41f3461b83ce26322abc7b9273e1a64351895a8a13150c27943e7951a25341f381e7141d0f9e1f3898d177a247226dc5a90b1a4ac40e18099123d0f9e1f38a0e88d71e743d086d30f950f9e01081ef03c6295c719898282ff55f49ce4143897e05fc0a18814874f162c1d283a9074e55cc23243a7874a0eac436887d0c350cc64a9894d12760cc41f3846b27da24742da83a507560e9c0998149029a04f43ef8a2b09a621e4441850902be140c0f2897888d724ec198891d07ce128c9f68133029a46b404c890514a10f9e1f384db129a24742da846b074a0ea40f789f50946155c0d7887f0bc222ac45189a310d60dcc9ee846490ff25b43d187a70f6228644d48a068aaf16d43ad88c7126e228c39c85e103ca21fa26dc3e7029605340108557122a292c4ed8a0313421e8c3d48a751256260c0d785bd09b5155e0a6814b0aae04cc23585b5136e244c4e4890a922716d41d283ab074e134c43c887b1106228c977873910fe24942f084a311f521fe3d187b50f4e25b45118a188aaf008451a89f5145627744eb43e7924200844e28a6e866324ec01083312732055c0e293ef0672) (q (ReplayFast.packedGroup 6 0x277c108444b86ce06b414a8808848f4a043a1896682ab0dbc0aa81c0842345c41a1895b12a907262258246808b08440228041039127f62e489f123991a6611f869893f700ec01c86b7294127e650d8ff093eb0cac33849f38e0e1c14249862907c60fb433b49e793ce14aa339c3e90ce525be493896e856f0acc15b4699842e1a6402783548d330a7c10c869893e31d7c2d387ec92032bdca44817d120127be3b08a7693db18a4a9643e987d2194c29549eb8ad24a82460c349026223024f4c5cb28fd138e27684e28cf717f433d49e7897a1d4a278c03d007213c238cc4bd0e312796929852693c70f8c98041818302382238cc7470e3127867f99037045242524eed53304dd276e98d905e93b3418484a822d206d275e51989d7045a08cc7f449d79c6240aa069c5f901a5274e92e87f293a311e421e49cfa3864f3c9a6821b27be50324e5d36523a9272628b9300938b09bc31a8268937b2ba43da8b1292cf119432d80490d9a259a4b7c54b12dd26de20d840f1d851ec657487b7161d1eae3d887b70f6a36123a4c7ab0f6e1ebc3da8d888db71b6c3a447b19a3a1ec469147ab936e1e9c3d58d1e936f34843d88d26936734943d58d1c935f172c1cf49ad8ad6407a4d3c5c925021b4c28a92ea85a70b1416949a38baa369a4d0c6550a5526761be837f18d5266e3a6831083a7172c0e946478c8e30424cac58d0b1e2d9a4c9c58f0b122d7a4c8d4191e85027667c809d16c924762518d5c89e7152c48e4447807a4c7a04dc5a7088e112404d815109e5121e2438512931b06d4a77498b887610d431683d8930f1d8411f899a93071fd431686a4930325143e5497f8da649324bec37322b124761f1891c8c8f24b45fb41898312060401144ab8956191a4bccc9f1a461c746824973893643aa4b0c961149125b62b58aac92d32b4470f8b0292cb2c0c589871d15a11426a0f92630a1125869a9944692bf50243ff922521b923be1c1838d2b25076e47781da92b715b404b4953897a4a1a493c17b124d02ee05580ba929b05ec2938065034524ee67d8cf31c3e325a49cc5890b162f9249bc71d17c924b638e8bb89257126c8f9492782e2008a492cf0715f5247e0b8813d034924562a5802300fa4f9a3c4c789122a247c490c1e71561247e48a8ae8923b49c40bd9372922b07940f7878917a5244e0f2890f83de2f4a3c4c7891206242ea098341282a05dc07786090fd64f5a3c4d23f16de2ba22fbc5fd1c09056e0ad8789160d056e583815b0bed22263df8e4c82b70d2c0ad88890c4e25148d683770b8e06cc2d0875f2722260442a92e128de54540488585273236cc2618261253e1262444cb07111217de2fb8d0e911322241a5490783224d7226cc4d91bc5189e1cb8626920b005c1f844c988821c3c26442ad90360d641bf823d055a539a05dc0bb00451a8635886a100910c0e18187152a0103b61cb823f06e6240c43689b101da1804a62917090db05b409e8bc88f43528c47342bba3260aea1a5c34b1ae91e5e2a9937a8697343c1a58b0703b21e823c4c7a11a1d0d2e5838d0f03d2343c1a5815b0f122e0c58387970f43078c5ff47978f422c1c93a93f92756004c98587a30a9e23c43cb8de510c2241418c8cda90c3168c4818373018e456400a87ea8f2f164c2cb8d448f13056c3cf8b828e4b1f9437944d98e3613621a5c34b0e4917de0f48b8286970d2c3c485f71a1a1e9468947898696056c58387c30f2e56a43c447978696056c2d18b071206458c1b980c70f2e343c8ac80150132078c3f5886086970d2c4368d0e86972c1c1a58d0f03c62ffc4968788920b318465288cd18350d2e58389031a1e078c1a58bfe82b7056c6b647a187061e820adc15b1a1d240e1b98a36917749cc45d48ff8f461b0c4e048fd810610f23c4cc810f12353a47ac0ab0ad61824300813091e332bc38e8d6087cb0e6478d40138ba255b42d6801326820f944aa48e3967e08545aa48c78d1a1a3c62048ad8ec6477a453c131004522063d48d7690db1ecc6b845f78f521ecc6b94021804217da434c02111591dce26e813a8de7389c9b291d6864f164c38e8772864b1b0c34684a511c61bcc193832522e521866018bfd17ce2e9c3d285972a951f7e7bc87d1262509e646a875b2ace484c2ae82788f430dfc641479b81da400a3abd2b30ead1e264668c4e8efb02849af4771a7da1c848d646afa96e4efc04686008d330c1c47844ffa96e460c9df814b0ad602ac30084ff068204c430444e9842a0c7481743e5815a1802121c6ab0ba21d7c0d9919b0b56043422084e90e1e18dc8f280bf090a090c1eb83e525d91a261048fb31c2509ee419882306fa085413d461b8d4e1e6a30cd1af091a1e222ebc3950e9a0ea22b3c37510c20f4474a86370efd156631b83d0804300844a681ed141d136e2d3809b0ef9133604c868b25f111ae3dc8c4d28911196363868883a71d344e640218042074c53443a98b9e11aa198d1931731074e4a981d303de283a0e9c1d307520cc21f3c653065619ca1d4c3a9141d0eae1f58434875323d448e83bf0c350e9e1bb87df1baa1a640e443a582f646b405ec0ad017a008a1abc6a723590cae31586291bc50ca61f794ea84e3071419b941283a7074c9cc8a8683a7159c2c6875b06620eac1d485d703a60ca44698895035e283c0f7835704e2) (ReplayFast.packedGroup 6 0x4e7c703868b0e364d7c40e882b2af2080c15e477d847a0d643d19579030a212440d820304a51b6e2358b8703be1ee4a4946a3a8920cdc123c7b90da6091c74786a30efd1a5e0d991f50736288c0669205147916fe3dc86db12cd16ce351873484fb0c84545427786be0c6413c94ba81e709dc13e40e79aa6345c53b87870d2e1f1c50985bf0efa03cc6bd8c050b2e1c4430880e71ad633746aa85b31bad03ce1c18bc701ce30241af85970d1a256c46f884d0c424d6c70c8bb5062e03cc55640e7847e039a3bec5bf14ee1e1c34b8a130efa35ec602835f15e229c23bec5bf14ee0e0c3c38697142627fc5a58a2706be165c346895b26b6234c8b48c071d5a0c743be4a2798122e241ae8ead24fe2a3c6708ba11add27fe53b87870d2e2f222dfca770d2e16fc6bc87870f8e284c5ee823f13fe2a242cb868d12b600bc46f884d15760db470c8a27165916fe53b87870d2e284c2df8c8515222d2c0ef8b84952335ec6aa8a9118a516fe2df8bdd1696077c5c74be981ca008a5eec78717931f1c5098bc78d7635548564b8f97122d041af82828d2f345c53b86971af129c6756927f19ba2e846b546978d2e2e3c5384bad94f22e1a5d4c0eb1ec92e9e5ef899f068605b40b9860103f24dba538c697264a2e9c18b9579170e50fc0ef8c0714e232d25d3c7ad0d2e4c941c18b8b1552301c5c3835d0746211c8b4877d17422e9693f8d6c8efb31a4a4b877c97430e0c61346978d2e35e2578c317063a0c7c66e8cb314e30e4ca5346978d2e29c4ab8469794e22bc46038ead287e1a5a578c7ad070646b49f6844f284204f404c80a50c122ea45cf8bb506b61a443108af1274529c60ef87870f9229c25cbc295063222fa5c7c1d9180e2e2e9928b8183be2e1a3bed27f19b11a5e3d6869707060e8c64388491036211c8b487ad292e2e0462a86910ef92e0693f8b8095533ab46034a6b8f9229aa08ac99f01d205b40b981f902292a1636190b094ef345c53b8a8515522e2c6bc427b84f60c74423921497171a346bf4aa99552284c5c7823f1716302c073c611072e039a5c5c23f13fe077c5c54b8f9b060d7c2cb8c8b06fe4d6c5a58b8b03be302c756831d19c52d2e1b9855b120602d40e08241027a2cd601180e502292cb61af838126b6077ca074abb8702077c3108b4a955b0c745e04aa9942a2a0c0ef87cb170e4ac46d68a9b90b24012548c1af047a0dfc2cb875b06b605fcab38e2f03be234c46d8b851076207c153935f150e32ca547c31d19c12a3603c802295170a5ca874a8594ee355435d8a849513077c5c44a8781324efa542d2010f9642b2541cbbd180d08061ba820094ff2ef453c4a7ba64a2e1a53bca77177a360253bca7714f3077c6034a7794ea2e1a09fc13f029e008a53ad1ad27da223c539c079246929c65c38a6f8b5e460c9cc8a6ba73e3e14703424184824dba534cc3101422d8a533ccb5026a358a306c679229d135e30684d688a7523c22993629387267c07489c314c71ff49999300912307e4448811e94bf1ef496d93570da64a043fe924d0e0e03948f34a5b8d26296c9ce4a5da96a4e7252dd15f11b50c9694f84c28203165c346832502024a3a4c0cded1302048a52cc8af0929295e329926d0ced295619d824525c1294e74a91eb0e1129460ff91ba949b03a408d42c185825492525d0ed2252104477046b7a0f23c9c22e909284bf097c35b4a4583620dcc4c34a418b2e256a484c90919f128fe2ea81028cb3033436686c714461aac72a865909b61c3439a87858c561c22235c3770b5e1ee4369846b23764a0438681ff0ca61c1a100c26b04021e1232cc7b91caa119451180cd0cb207ea51ec6590ead28ee1a4833b05ad28e69058cc893331b3c38340e781ce53344cc407b81ca01ea51bcdd7178528d68fb81d30f9528ce3488d1e80f701ec08e47a78f4e1ed45cb4a2f98be1ebc61a4a2d97421a4c6074a2baaa62baa514c8ab1821289e1c89230938b128460642d5872206c41b9823f016a46744e288ad060e0b54a29469981ba038c0114005800a1a62512ccbd273a30823d3cb670f4e2da2510c7a3238a26ce2ea89b3241e1edc6c34a1f84062e8a50dc0eb0dae4f2a008c0eb0021281607586d713e5211608d811d006e032a410c4a108d220849d14781870a085450244698b1621c4422846889331d7c2e489fd0e1e16143c0848507da126250cd181001127963488b8e8e5b121438246d9871a1d7436c44f58e5a13d24e9c68d0d222e924bfc9e50a491a1e34386d08a8712dc36985c907c652b4a30897f22ae150a141c7a50505249637e89d2895712ac492427b863a09ea192c7a50649186e007861a8fd705243f548f786e223da03ac4a900e9256e3d9895a848f1ee412343a582e20e9250bc7631bf928563d594f294271d246be4a0f8b4636ca296c4230a5909363ad824c84ef1d7413b432f86b60cba506c7b31b9503ce1b680f28c2b0ddc30a4a0786ea1aac3c245438892150a501c37f07022eaa500c37f07060e045d649678f7211941b8878103f615ac3bf86a303fe196ca1149098f6a356a2a1c3e30b9237142a1806702a22424292478186e207ec3c0495b8d1a559a404cccb273a3092341c23d089506161ad921482ff0d7c0bf415583f2046a0a1c5cd0286055405780a513be06140ea41558b9a050c0aa8683030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ce06d8a8b02e634921c6cd0f0a6e33b20b9c7a701d22f7c93f899f06820cdc3aa8a39149a05b40b993b302aa0e342ef8e4119910e360af8a390eaa0e342db85d50f1a239c3ec8d0f0c3e34140a988f71f021f140cb91410bb64532545c0db15d207ac2ea8a8b0206113c5b24a8b96ca34941c684ff0b6e052c79f856922f6113c31f8f8b0baa1f141b781c5277e2a3c0ad87450eaa2a2c51c85e10f1a239446a955f021304440848eff25223dda547d3bf0c7e54540a58f3f0ad245eca0a890b2522010410d94c895172284451916911aa375c404c80919810f361e692ea91531cfc56c40db9152036c0f68b4d0c1303a42e88bdf133e0cdc0b681730d4e186c108860895131ebc65f4a1781721ab4a168dbe8e570dc439540db81b622a453881ed16850f363678441142e12140fe83cd29b11e9e1c982970642529206dc8a9177a22a43d3811501b52a0e5118d5c94f70d6ca6e40db889e036c53bc7af14ed036e22780db14ef07b45ca40db86e2036c22781ed15be2d6493f884117051e9e3d3811511511e9e45481ed14ee1ebc53887a694ef07b45388b9514e207b459c81ed14ee288c53881ed24fe3ab453d8b7714ba2d6253dcb7116aa0c740bf4a23a4fe288a53bca711725288e07485d1133e05b40b98a2294e3460c9df80af014a1932533c77d029e1df40bb807f0345288e93d869f2592045c99948a9944607bc564472b8e5622a4a7187c8947b1ed465e4a23944607bc5684a2383de288c2278b6e944f00dc9334a239fc207bc27f89bd0c7e4efc04c8a228d2f0ea43e595070d2d288e58989ff957a296c57d49f78f8a436a4dbc7b5172525de39f8dd71fbe187a420c31d174120a6360926e849b02e435688411b7d04ae1b0838b049903360d987610736033451191f502564a9a127c29506c2212412788292aad093e3ad8847109220ec46a824e914f01fc0cc88a692eb1e8c1ca94491429259e70f871d026a46a249fcff1275e24fa4adcbbd1425210e0b7954685570d9438e8593055612d429a938c84ab4dbc59a424d847a1a3c3ad8255054e09349dc42ab8e3a509a12ac75b276a0aaca7e8254905b20b47449027045e3f9a355c7cf0d5520d619c8974905f0ce4098418b801e002c0c5412b812604aa416c82d045208d474d482da0ae089c77a481d903a20b4119822520a920b6812822d1fc9207686990090452411a3e7c7cf136e292a3e7c409082a105c763477f9dc240742018ed08d57562c76f44e395ee138c249423b973e080c5da40e781160c2a071c0e301ce1aac3bf823a8f7301e41d5c54b075508ee68b80e304761e0e08a8c06859b06a416681a28eff02e4a89477da82a235c4ef464d8c0215ac2b4846d03aa0d0407089df0c9a04c226fc92704b508ee11d8d52858702e469a40e398aa345c3be927f01ce137c07183710efa036c161835b0f061e8c66f8d6d287e2e823becd1714f2038c1b884df02422e1a161c0e701c60dc426f89b91b01036e14b941702ea25dc19080db027e0a2ea7d81a083ef0b0c0fb41658dae0a2a071cc55196a345c071952701ce059435483230efa3542071cead01c51df66f888428db7560c065815128cd196606e941c8b330ce44fb4141853a050499e45198c22321a26fcd1702cb05946a940e381c62eb468b44cd8b9208064c6869e81874db423f80c30f39038e0dc877d01c6321c9fa82751aa6080468b447d810a15440d5445186ce4f32073c0e71a2d0ab61e7847c81cf039c0ec845084a75464266825281cf146415680e7180e06cc2d5875f08822f7c07485d124fe267c96483370b0a05b494f84df098514661568a8288a3301c156c2ad17010bd62e780eb238d01de1f98076857b55e465a42ad86ee0484073404586ee16bc9d2804484772e2c0b24115974e01fc08a420186b20a940b2837501ce1aac15e92bb0402394472a85a70e3629ec0d681df055a337c6c08a671ac60a543ae8b99104e20bc41d87dd0476459c62142ad8cb2301a100c2a5057a549c95d835902ca4c9407386ab0f462e045c381ad055a1d7417a85a719be301c14a820111ca375c5d24201905208043ea42f5854a549c6438cdf14ce0c8c10a8f87205e485c10d42018476080215ec1650efe29ea156c7b91b0105960b282ad057a0bd4ab8444b834214640d542f583be1df215ecc55054a549c1918d510fe23eaca3d8e8c855b0594156861114f10ab65c380e38b5e0ddc8ac91ad111e01e4071811c82cb321c62a80e7057a059436d8d810efa337c65a943f03be0ab427d8ba5180d0ab60ef80a106ba16640d6875d2a3a1d546038d6d0b762e843d188a91ac612d410a899f290e41440af82f5106a206c41e845126bd059662a8359057a0dfc07386db047a1f3c2cc80a103be36043ae82ad02ca21240c287a30eba02840d6823d19be301c14a844b1f06358c34585a71b7246ea3e7cd810f9e20743d18359054a2e1ca938cdf0b5e0ddc8ac8e072ae604cc38d8259173120761ac82a5170e549c66f8c0717420efc6b647cf9b021d7411e835906fe06bc3e787a3170e337c8d6939f052a02643458f828f9f06bc152952719be061436c884884b308f44168829103e212412c87cf03090af615e877f83be2aa2156c35d035a200c15681bc857b0af43becb87089e32d215ecc55170e16bc1bb9159235a026409983590efa) (ReplayFast.packedGroup 6 0x5cc68481ad009632640ec8ead18da330c05a885e85e305cc5bf927f16f62d7c0258b4916620d847568b53051f0c645d0417382322a640b981ed00960a3c178875d05ea07645ef927f1d5a0dec67a8c2f18de1a0c66242f581b61c4464d42f1851e49fc689428f835a16d429984b51a4a1d7440481351d5a267c0af89771982309480a8801100a200c44a887d11460a3c2f041f190422e520b9cead03b220240b98bdf24fe267c1bd8b6116662d5459f815f06320a540c288471066238c1784173901203a45ef899f06f6057c5ca81731032293404c897716562cec5a7820314f505ce8b48883152624d436081f08233288c08c81eb27f5051e4898a9c8233288c06ecaa103de2d9205acc2d0db2330a025c04b0b0e0a948c180b501ba036c0ac40dd8096161c8c1959b016b012c2c391830b16163c5bb82a5016a036c08c804b0b0e460c06e41198096161c8c18f54816b012c0ec82f50b0e460c2c4858f0b1a175405a81e713261cac4ca40b596521cac590404b854a202405a8b690c7e2fb405a8b69089e363c31f890f144a4efc5d68147174605cc04c804b273a1a4c46e846909360464004404b816a2da42278d8f0c7e243c5d6814702e617545fc8bb50012252c1db83e50aaa012c87f43e5854a13ec1f28780976b2894227863f023304642a5881482e702d44878b691b1e4efc5d681470c7e113c35d80b517462fb42ea87cb01320a940ed939d0d26237423484a107ca2f4452d817283b7303c5d286912275051e0a381db16d24efc04c91830ada15a44878a250c7e113c05a8c1117da02d4152939d11a645a49cb81731432296c5dd41db96d2363c48780b503b62eb6298881501e1076e5b4844f0baa1f1c4878a250c7e02d40ed956917462eb42f089c517d92e9660784a117dd2da605a9044964b2c940f68bd09547062cac191d30195244e0f581ef16bd243e1528809016a243c55848bb91762a8c0f68aec917707ac0f78b688f431e846eb48218e7e2d62404c1d901b5051e5d180b583ce051c0e581e5176a02d45748821144a244c40484fb02331b4c025928102321c12404c1e7176a202405a482183ce051c5da80b5277e208404c82a5186a0f940b988bb1a3920865da81e71a45202615283e51041129e2538008816b051c6c781cb12262ed40f385b903ca0a945e38a2517920e3c5d28173143202d451c878d11ca23544048bbf1a092e965da8147178e2f245d28a250baa1f146c781cb1226079c35d81db14721d545ee90ab1a0630b43478d0683b74efc46b8abb102a1a9c2a5819f0cf200244a581da97bb1aec1c785b914721d543c690ab11ca23544048bbf1a22231c6864bc983ce34925e3c1e710c52f1634f938b0045125e0da84bb092d2efe0b18976976b113c0a34bad9142228c8b488d5175a4e745df8be71bae2fc25d6cbc5182a375c6004ba78d261a3c5f54ba5a7e2460a512c32114492e7e0ec8bd2973b313c2998c4a971f010c9a94b8b89f2088432b843a8a6f13e45c5822087cb17541f28da6859f0b3c4f592f2848b14dc2998d32845f40f4757822f214103762c78b64812f091406e84450152025a5c5c6610a552e1634f847e9703100488c4b719d6655d48524b6f80da088259ac5af025a378a4f3c9e70a4d0ab62d2844101ca037c34f82ad0045125e3b085cf092d2cb65fa82af17392bc660687b717a52b7e08e811b00f21a7a55dc8d702964efc05280af0d4e249c03c81a0951b01fc5464a918e4206a245dc23d11760aba50cc78101b620840f38bfe90431e0468747898132296a3c0c78903ce1e24410878103c22d9450c88d70baa460c22793bf0ada040c35386d307de52aa50cca190b7e2a2e0f289bc9433079452147818f121e040f08d8f16c91e063c485b9152205cc06d81e103ca2d9405ac36f029607043c08cf9016a2ba461a88150a62152c50c478186de052c0e09183089e235c5758cfb1a0e20546d686a70a9630dc03c817b0012068424d91f30642228466588230f021b041f7924c8f13208406d8a8b0f121ebc55485bf18251e265458a9102e6036c0f68abb164e0dbc0a581c117da2b7c05ac0b50f112b7e1b7814b0382026452d8ba2957730442278f00955b08f49d649cb8b5a29b405b89ca95232a4406d81e103ce244c5b24aa997a61ed46084a9181b62f4c4898f00878f152c1e34a8f813229ea489ce450c7e0562410c0db1226208460681e71a3920862ea8a150f6e2082489c0db12262a440f38bff15222aa40f381ed0baa1f2c5478b2695532a440f681e7089e2c9a548cd0f104217543e58fb1151f0dbc6c7812111ae4efc40a80af0d4e152c1e98079001219e40edc3ef03b520862278fb086cf0d9c34880a110410f1e1f18085137610d407280df078d2a2e06d8bd2937f17249ea491381b617540ad878902b2113c31f86bb0f9642b448989be944b0a5c1b7814b277e141c14543c7878e008a253c58d055e129c94b417381b62eac0f38c7281b7036c0b98c7291ef1a7c08f4717944a32a2070c07901c2047234bc73f19290a8e38b82a282e705cc06d8c9e89ff028c3f88e8c830701a40c1417382e60e6c5ef84fe812747d42e9839b240a024c8ad91ae89ff1a5c06d8ae909fe48f234bc17301b623dc3d385d51c662d942e9839b089e0dbc8bd869691ef34a40b947a783d62ba237ac6690de9)) (q (ReplayFast.packedGroup 6 0x3c41bd4171829a292423192cf0792029449340f183ce03c405a944c81e3079c05a817301e20e6415f81710755095e35d87cb22a905c60b8846304ad05c60b8817b0d4e4fbc12bcbf7273a2364415825687570eac05a8c1088c705342a284b7038a4b3c0d281a30672029403c88a6888b126c2c583b71256158423143ab83ce05cc9f691ad01e20264099939907320d8c05a833117ee0cb45f04331a7da46b4447807927320ef41d5432d8b16126c1db85390572228c2f085610abe1e4215cc86b10f6159212bc71d06b6080c18f82b9065a37820edc33106f903c60f380b503de2ac40b980f1029a4b3c04c8257073202d40ed84a718210e661b180b503ce2fb20edc17301e2076c1cc81c506764fa412b89a303b5095e0b9939901e3079c05a836303b62fb40788bff03de02d4558825706c602d42508bf7016a126c004804b127212d45d48c11088a24b446c887d09a21174253ca5b1755128605a85b51451095e1b180b5127205cc025825708d6271212bd1ad01322ee423585b50bc2228c40d8c0d0d22095a1bec37d2b31076e0f781db016a2482157d1ad27da223c03c843500d63d920edc17306c602d40f381db055e05349cc81c5259e0cdc19d809918222fb452d93e917550abe0f380b52ad20d8c02585d512720abc3e286bf01e212842f08bed1822111446988d910fa2fdc3ad892d1cd2262425a8bfe8943228c46a8c11088b4e7455a893717650abe53a817283b7079c0b980b52ad20d8c2ea82af27321f1c35d81db181a11142988551094d111634791490bb644ea0edc1db17dd0abe0f380b52ad20d8c02585d5127211143e386bb09420abc35f80f10bc22e944968ba722a90abe49c835b114623541578c1089432f945fa8691094244ea222c36302e6012c2ea8a6a879f172c255876103621514a238a49113e0f3c931844509bd12ae1bb89b88947375c38d902886c7128c255886306c612ae05a945d094705cc12ac121067638a409e956d016e1e2c9b7825500fa272a157c04b055e1dbc596871d176d0f961c7838b18ed0f1606f80e5055a05441e28551097647220a0c16f02810dee05a8ba28043567c0104363816a2f4a17ad01528821142178c31f1aa10afe05a804b177105ce05a8fda81df03bc5d781e1168904260ae81b525d103be0f381ed163502d6084839b0ba61d8405a81b3009605cca9e82bf05e209c42d4917b23ea52e49f7847b22b649b4077804324ca233c2bd86950c261c9a0b9c36302e612ac2ea80b506f64e6417a437b86c605cc0648f1d23b62a9217ac7cb2125042605a810902e6056c2a284b702ee0ca4025941501de05440c383230349026e25b8545013627c2084c37b05ea0d8c17880b527de4e6427d85d50f8a535c3aa83e503de28e408443e589f61d542ea87c503de28e48a0437b85ea0d8c1788173016a071419b93990ba2535c404846d06f6057c56c82f3852a0c64179438988da0a5418c8a0886f72b8451594b515a50bd617a81ef1a490bd61b182f1016a4fbc04c939902e62b0457f8b1715da296c17a436380260bc617881eb02e64fea1b0d4d719a10bd60ec8aca85e303740b9cbbd02e60bc47568cc885e305cc0f680b511f63ab45ac4173816a49fc47d82f102e607b4687417382e62d82178c2f105ea1d741c48dd711ca0d840d681d901b60a541b187d518e608f461a436185e202d447d8b6485eb3494178c2f10e7e375c473883703b2036c49e889a85e307b405a88fb172905ce0f68b82828f0d6414740b5816a051c4a28e332872004c178817302b616d440481d91ace352c1bd88dd10e235341b083e50bc2128c56a8ab705ea2b8a1f2cb9d119a14fa1bdd39d18950bd618c817e85e302d40a38013254e057ca1c839b1c66251402581d901b605cc0ad85330b6a16242ea83a90e72187c442888b0fb2235441c88a51c3e17841788aeb094624ea178c1ef11362b6a0a3c173028e0bc417a8b0306f6359c6a588cd18950dee0a381d902e60d8658181ef18d9051e0b980b50096051c17881d905ea0d840ad8177030e242c0a48701006e0c8c0d04367801e052443f870086c3036ca6b836106ce128c6ad8e1f11a645a46eb8cd486cf14cc2db85890bc2293c45091691bae339a1b0cad91bae239446a8e1f16250bd605a817305e22154a0a91ad06ee16bc970809127da04f4a10875f0366012c2ea85d10a0604b459a8f9d14d6381c37d805884b355b412c816d0f36180212cc397136211b409e886d0ae620ba0a3c173016a0bc40a38259282a1c4467e8aed187231dc42a88cd1a4d0966178817302b616d429981d901b6096458a8d8b123a293a12cc0b502e60bc40a3815b0a664fb4a108855027a140c5768191031a158a0a3c2f102e602d40ec80db028e535c12c81ef159655fc56e414781b64fb48d6885502660264a0b81ef028d0bc600980b4828f2b04565814715b909660f78b1682e7182405a4147847a0d6418c8259030a2e64424871b103651dc6f1411986322d6205ac0b502320bd40b94119828e38cc05a811903b205cc0f581ed160e14cc06d8135096a20c45598ae115d62b14a9e836715cd051e05a82f1028e0bd60f581ed15c50bc605a811902e607b40f5804b11762acc5668ae10eba17440ec917b158a2b4c477868282e7037405acbbd02e60bc40f680b524fe33fa05ac2f103da) (q (ReplayFast.packedGroup 6 0xd041b981c111ea4562108c5d1029204f43f58335042107be12381b102b20a9403d87a30baa290c08181ef03ca16bc703939f1c9a4e648d686310e6a024438785d117a5091e0ac81eb80f6290c0f5824685f701ec55042afa82a242c0bb8366854716ac2e894db0991091e5b287af172907c60f88b8283cf22a458a415982b21e8c2ea8a1503ce0a8c53281eb048d0a8e0ac8af103ca079a123cb8d0f6e2d920f3c07b0f6105663d189a903ce1194152807b0f46173c94081591c0e18549cc9418848b1e8c4d4807b28b9079e03d87a3137a079417d41cb876e16d2086d27d1f5a070a077c75d0eb6362a061d419251901ee07787af018601ec6bb81ed03ce2e541df8c1281df030c2ea8539020601ec68780ef0b561d7c08684410a121332077c07b1a1e03bc93f8fb081df177c2ee807b01861b8468785d502061e8c703939f27320cc48d693ed0e361a2c68280b5013204cc23340c3839603bc3db85d5018628540f693f51719072e07787b701861e8c2ea8a15039601ec6b88e33055d03be07780c30baa28549fa807b1a1e38cc7d840ef818601ec6878e330baa28543d181cb1f61030e061807b0f4603bc0f681e70d462ffc5328b8281df030c3da807b1aea38cc23e40cd924e4f6401140c380f61e8c06180cd09ae26bc2df855701dd03363d183011a1e26bc15140c38f46091c26b80c308ca26e436a86a9066e1e1439140c3854a1e8c123824d01860de42af80cd0489030e15287a3048e093461a84d70b96177c05b8121066e0cec70a879d08861b343a183cf03fa030c4bc893f2272094479b4247854a177c2ee87a3177a1b4ca24833709ae091ca018aa9121207842af81c50c3625e435f8d050936162c1e9863a89af01ec687449b8a9644b2157c1e7164907de1ce81f684170ce4ac2407b841601ec15787b70f5e07b40f38b25177a2e42157c07b1f12082c578820b0baa2ef429c420b855e01ec53b820b054a01ec5b285b701b60e5c5ef420b855e01ec53b820a88d714fc692420b855e1e8c235849b0b4e39442ef8c9f145e1e8c1018ff104164ebc2fc85fb09b5126e03d849b16ca288c2db449b8936021403d8b652b2216da24dc07b055e2d9468284b509f61d14370899308d617542aa8ced093628bc26b8c9e8937341467683b709361e8c2b390ea8c3f18040ea40ef81b603ba26bc135076e1c7c80a446b8baa0abc081438d8dae0594075950a860328f464f42fb93522aa2157c2af03ce0abc0f0807b16c90abe157807b2a7a4112157c07b0abe5384122c1e1155101ee03d87a3071a4fd40e5d32514dd01ee26b81cb08d60e343d1939f0b5e3944703863106ee0abc0d884fb0baa4e6422791ad27da011439a94190272223c0138079073a141c03d85550cee06a417d82450601135e23584d70f5e182460944d78c122f4a233c4d708cd11ae235838d8f5617541c681028b6b1c744e3438d84aa0e322c5cced0f6a35021c6c38d0c1211f60f38aa8871b24242c587a30baa0e3423e89750c12173c369928119922aa439c8d23035e058c2da875b1a0a12d430f8885111620f4408843f070e033c24a447d9b1e11f21c6c90909f61e8c2ea838d12ea5124940926d066e07142aa83d119da02d44b942af8f46471415784fb0e9217860b280eb0dae124c7b28dfa855f13ec4d987a302ca03ac36b84930e0e37ec2128421055d174e0d281a900f205421e3c5d3078d176e04c811e8ba7003c25f45b9977a00222dbc1e12aed16961ac93868b1f029c5f444bf897e25ba2c6c115164d16262c48b4b009516267ed81150095159639f87a08ac71eb454242c186920b02080c7a5020115862c987768abf26dc5b2453f89f628e2181d5b506050df61ac837c870b0e1455645399366534a24bc5a5092d0f961c083e48a6736b4512450981ca26fa151c2a51431090609782a2814f029c12044f38b52142226fc5c909e50c0e1a48302804f1d8c01342f985f23fc225dc5310f9d129e2a281aa87772f8433c83bb1fe911a6348951a88c753a484b44459f5a1fc40d543eb952206aa1d5c0851eca047c04680cb007e010c0d1947303150cb650f832c873302142a58f65023e023405789270346223c3dc83eb07b219bc21d436380d22e2a196c96717ed095e6098a3717fd03c637390a8809703c40258c34816b34141db8cec809703c402580b502e7218c5e9404b81e20d8c0b980b500961754196876708c61a4c1cc8445010a152c0b886bf12f20eac2ed8257227244fc37f89d1023d0eae0b889790d7e152c04283ab228e452c25d86ff027a3d9408f843b00d61a9a222c009088a129ca654445a73a236c43788dd10e21a4c222849b115611a42dc809927de2f2a1ccc463065a03c40b980b50096137c23e8745073111f6042847c8733012c05a817301e20cb43ad87670b1a118c9ce88d311b221f41cc84df115602145e98d0f035e14cc23ec14d259e154423e81a30a0e0c8a299c9791a0a12d44c444df873200241c691808977152c04284ab8356068c0be8322894f053496780af12c112868858df120590eae35d87cb06f645242a283aa88c703c41b18cf8865b03c41968d2302e64fb48d6807b111d0eae35f897922a90cb605a800901e20d8c67c8d2301e205cc9cc93ed235a04cc04c832d1a090e662da85b917990dee3498a32857f175c3e240f183ce) (ReplayFast.packedGroup 6 0x30403d82fb1afe03043af85af27da4e648d6942102ea1e8c1804175809603041928359054a13ec0c1817508aa549c90a884722d207442dd938882eb4fb409991ad27320ddc3af8359054a06c41c98175282e075c03488550d52538c462871b2832023c96a835506220a4c18b82ba8307012c9f68133273216bc1928359054a13ec503871b2832076c96a8cdf00960c942d78a070e3650848d680ab0c024fb409e80bb02660d64152839303060c5415e829305770aec90a432580962602180c3011c0d0bee02589451afd036e06080dd0b8e168c06d8b1306ee4fb410c932f0bd64b1448340db81ba030406d82458f46245a06dcae901ba030406d80c124ea079c27d8755216e1f0c1bc832481b7251458940d182660ac454781c28183034406d80c1048a0bec22b8c1317561ea42328bf70a9e055c22c446585f6030460985bb01b603443d482450b46280425a871d0b26387c46988d922d221f43c786c1141e170c8fe8be10a62134426a83b702662fb49c1931288af2ac417dc0d103c6091406080d101b62c5456487a905f6153c0ab93ef157a026452d925115f50bee06d80d101822c543d485bd035e09143ad82a512d22c0c46988d9096a1c742c9916910fa225450785c3278610fc57a86c10a6a1f949f284d4818309143cf845705f6091406d80c10a9e055c4b187a3175611665d188cd24a22fb2060c45701a2091406d84fb181a280c5d58bf70f6612d46f080c1141e2f82060cbf71c3e236c40f88d910fa164c38e84b11062134409982b1076e4c4c5918bed01822e8a22bc2fb03c6034217dcab1048a1e7c06882450b46036c50782fb0a9e055c9f7925112c602643d189ff15910bee1c081af161e2c0c5648af50f6612d429a8de1106204ac099897d157909160258c07048a03465e9807b0b464bd40684063a7de07140a68141017a05e40d180631069034663980db15d20a943b386bf12f2034417d44558096547a193c5930e3a115c22c88f9064d110e347868d18550bee7b0908f021e04447918eaf00be4962155c5a306e64564099916319f21a3415581f7941e33b206dc1f71822036c0f18b1303ef0bec9c881f6877f03741dec04b2b010d9e0f18c1083ef07dc608836703c6036a1b3cb1303ef036c0fb8bab03c62b22198c04b190d07de2d780db05f60d9c46481f70f463034198949686cf036c17d81f727e6304a0fbd39903c607dc1b38e07273e1e1c152941924d2158c58743678f460d9c5874379828e2b621b3c5bd1b7a0cc64768303909a16920fbd3ed06ee3ea43af81b106060c94703939f27e607da192c7bb16290c0e1bb84cb16290bee02580db0573301c122c1e301b907960258d6281bb012c58440db81b616ec27d80dd2ada458c0f2807b043230dcad487a3183231d411e8aeb17aa03444e086c10882283c2e1872484331efc73241e5a2c655b42d687870362079450792512b52153c3d186f30f8600d43b6821883cb012c5e78ae518e230c40f08d1501a208f447f40dd80960a940f282451a322bac2d192f50096346467d8d07141e33bc3ef849f01b909169c8807a83cb036c0f28d23273209149cf8ae9054a381c3c3941924d2347467c8c73094a1b0c84642458f462f4c5748d1d18e6283c9e386c311d200243ed84a90de9079602585bb0eba2f3c68c8cf715ca31c40f08d15035e0e3c9cc93ed03ca1e8c2528d010266239447592df096a164443d883f0d16115426c41e58096078468a87a3278d036e02580db054a079468c8aeb1a4e4ea42e28d1f0f2e33bc2548c1912f21afc84741e58096036c2d684fb03621d7c1bb81e51a364e647d493ed015a04f4444804b1a36086622085c30b0a0c943f241e580964fcc68b41e18096048c57240db81b6012c0f0804b03ca4e4468d41e58f3e01ea0f0cd190f3e349a06dc0db03ca07845ea8aeb1a0e31d435d8cfb186e4fbc068837b287a3d7a0f0c04b273234040f08d0883cb036c15284c503ca1aec67d8c3706f625e40f6c6bf2151079602584c5077a21540f28aed17ae31dc68d8cfd141e034467883b71eb1079603d81e18f7629ba06dc0db0096055c6808d0727e6342206dc0db15d107460258d8082b3012c6bf40db81b6348c0258159179e4fcc5eb4159a7da04cc8d680990b7a01ec50780090a6a4fcc6668c7707ca33f4690816301a2164425283b7039e0ae440740db8096055c1b982a501b6346468f8cfb1f52283c2528cef1ef203764bc86bf0c75036e8d693ed013204cc03d8a0f03a2002467e8d21093e0edc29a85910572219403a407b9a2e012e0ac807b0b1207b406e804b01b505660f081b902b107860f08b6503ca012c5e94201866e11b20f7c0eb0b9214242208201023507ae2209256800b08fc1c888ad234e0864002830704d5078603d858915d106260c4852882e70ec496086df05f5012e03d82110095056603d8b650b121e9a06dc0db28ba05ca06dc58900f7078403d815915e2288406d41e183d6091422781e083d707bc0f541e183de0782122ca3f03df09140f7807b17a507860ac8a89193d01ee0f2807b03c20cc217dc303052101ee03d8a8a83c3113c0f082fa8663056403d8ad083df05643d1945501b505662ea815903de14e2180c13d0366174428187eb121604b6048812c848f195c1884211848e04f43f58211002a02ea123c90308f6)))) (q (q (ReplayFast.packedGroup 6 0x9c70385b3273d01d60348075018e05e40ec831a82f3031c0bc87670f8601d41228d1d199234946eb88e511aa553cad48cf882f3031c03a824502f20cbc67381471b150cbe0348627063709046098315828e2f0a120c1e315b22e5c58a4179818e01d412280691a4633246928627052a2f4c18d88be818f09142d193f327d6031a0b9c3671625031e12285c527e601d42d18069018e05cc0bc824119ae2c0c5fb831901da096462582271a95090670f88df109a07641be8bc282f30cbc1c085bd035e1d6c3b081b1096a1c742c98e1f11a6225421f8585048229140f18ad9161e2af418c8a0c82e7091403a93f3018e1d6c2e285a300d206c468284b50b26387c4698b9f101a33240d785bd070e2254067843f268d031e0348d231626078c0ec8c1080eb091493a8173018e01d43b387c30d7e05e418a8bf70e3a42d218ac32f07020c92155c8df042f21343104179848a05cc06380750ece1afc3e189791a3a34141558c350d1e4554ad486ba818f168c10b407582f205cc122927509f6031c5588c1100ea011450f8a0f077501d693a8c1307062fdc606916317da18844258a0f10ce2f8425883b700e9031e0bc8173048a0c54063832f83c62c0a18ac179065e0c5409e814900d201140f18abd05e2080c0ce8199031e3e7c55381cd05fe0ec433a432fa7da0c560f18b12818f12d41c085bd035e01a41c885a309f606c41b9823f018e458c456801709860bec0f18b130ebe1d7457d85910c420c5442342fb83c62c520bcc173048a168c0bc8217a732153c3e192d682f305cc0348391048a49d42d184fb1a4634745e98d250ebe0ddc9f69421235a16f41c78133027a0cbc61a8045040611d41b280bd042e05e417d8f9f033a066455383e726710d965748c3506ee4b1467c88c322fe11a2197d27517a6341425a85bd035e0e442d184fb036208fc8b188ad19f2130c2c8832f10f2283c05a894119d90cbe3ae8315912a10fc42d42fb8722497c8c78349053e4b9c44b4173848a0d940b98315048a49d417d81e318190bee1228315065e05cc9f986bf05f649d41de81e317ee1c7493a868f00d21d2c35d8de717d90ef60f18ba282e709141b2824527e6168c03486bf12f205cc61a810d15010cbe18a824527e649d41b3832e86f30444865432f848a4fcc6914315848a49d4558824515d20c5419783658a9e14ea197c38116060c9618f8de0862b09149f98b1285f701a40b9c4fb03620dcc0638903130e005c0b9424f86ca0e8c1278de48573012c66f424f8aba093a13fc97502050916025807b00d203740f19570844f1a4c04f832f273905a60258c5481b70ef403d40938096301a034c06901264fe406d8c6481e717bc0cd894e81b7024c9fc8069048a49d411380db0ece0ae40b48cbf0b761a5c9c4886111ca2354009871681b713ec049824524ea01a4113875527f20ae41bf8cbf197a32542dd869701b632e43d686c31b7a23a44768825109a2184610823d06b609fc0c28e0f01e5089e93a85a327f21d844a292a723ea0e6c5889485042205b41e1801302921aec2c0931320764a440208eab044e3fda122c09327f201a412282b90577078c5dc42b9812601a49fc8c9e848b024c9fc806915a1024e0258c87009601a40c194d7012609143b38103057218fc06e821118aa23346a942b980961d9c0818c93196e549c64e82a586be2e82049c18329ae52141cd91f5254e09143b384fb03620a941b7863f277e1abc948925501260ea402087570ca64ce2152c04b00d232d2122c04b00d203442278d7e8307012c0bac2b900f5023e04793be81a3012c65a40c18096491c567406980d203440ba80c12616153c63f406982ea181c0608175098a01a438e8183054a1d9c35f82bb01a249d412242bba4ea4a9c8fa948502da004c19a814926264a440208a46848b387c4698c911e0631aa068c0c100d205d412282fb01a20aec2d1831485771e8c6f482ba862b49d48fe854f1ad2051c66b40d180d20bec0c180c102ea49d430384b50b4647f429888311c3e236c40f837f2afe37840688c2885f703040ba82fb0b462c6468242fb818205d493a84fb00d20914235875505f50c0619b92c485f70a943b384c50d7e1c7485942bb8f5235a2122d275054a47d41cd948516220844009847b02924c4c04c92910082091415d8d051a96359462587b314b50aee2a78323035509163b382a5098a1c7435f8a4682eb012c64380690ece030427d817502061f14a6b81db8eaa115485b417580f605d403480c129c2012c953815f054a50e4a93839b06ca1d9c90a884710660ea439c889b19bd05d6060832501b901a60348c8f018205d493a8069128a036c6398359192231ac64681d786321eb45d041758096321c034c0c102ea01a40ed927503ae339c303814683af05d40eb8d8b03b7030400980c127da04f406d91ad27320ddc3af85a30b8e13ec0d8886110aa4b849ae80910b0a2cd42fb84c281b71efc48b4069818205d493a81d708d613ec3aa85c701b60a9469193ed235a50840ed813d015a458c05e861f008a01a402f8ffd207e089c75841db818249d427d875508d64fb4430885526ba3d8c0c681051d61075e060817503ae4a9c8fa8949019e057c4a29275048a339c1bf837d108e208c419889b0e7246bc4148c5c83af25146914183842203020bac04b01b6) (ReplayFast.packedGroup 6 0x8bc022800502b61f2c3e28241288e4fbc52483cf171d02b6ab681a30fde02b4493424180960114002815b0f8a38cc42c822f0d7e3abc8508be3211d08be022800502b6152c117814d096e13cc943422f809608bc0bd8045013e00140ad86bf10b2090411d83230fe2040c0c3824f859e40b2120c04b008a216435f822f000a056c0bd809f049e040c8a98efd0482031e0c38711053e031a120c04b10b21afc2a5831704823bf40be81a31f5a25ea127c00502b608bc71985cb043a0e7c12742419dfa0a7c120422f82f6011404f800502b606c43ac87cb0f8a172c11d822f288e4fbc52484b9079253548f2423b8a96064c0cc8323146a1d34480896d106a4562117c04502f60c5c002815b0f8a152c11787cb0476172c13889cd0a4610ea138c00502b61f1471987cb049f1b4c26f424180962b3c5728b0b16024ca46f0423b809600140ad8e330f46152c0d181330476090406081e318122fcc2b08bc08483012c64e8d011a321584663423b80962b3c5858b010ac22b5a117c04b008a216435f822e82f7012c022800502b608ec120824f017a0d9c0c140bd8b52053425b93ef0a8a13c44b0891f034a05ec05e424f84760114002815b02e6093c719827102060912127c00502b6152c04f84450635090611d8045000a056c1208545049d0d9e71981870206549c122424f8096216435f824f02063bf406e829f822244fa127c04b10b21afc8fb95271d7a0de406e4241809600140ad81a902ee05d211dc045000a056c3ac87cb0f8a38cc2e5823b062a093c2d484b70a8a0902127c04b008a1d64002815b0f8a38cc2e5823b062a1e8c04f86bf10b20a7c2eb9527049e4354868841521950a7e0228759000a056c3e28e330b9608ec18a809f053e37c4182429f8096065442c86bf0f8a1f2c3d18367053e549c4ea824e853f3c144f4899b053e1bec363863d11650d9e02588590d7e232c4cd952720cd0c5604f800502b606c42a58083123e24542228305288e4fbc524809123c90c1602581730d7e216480582cf839607dc0f18305018108ee002815b04760534253423b809608ec002815b008a1f1471987a3013e1afc42c82bf2a4e093c75e90d50832432a11dc04b000a056c022809f0a9606a40d5817d029a549c35f88591d7a08ec86a4045a7324fb4002815b059e381c9cf8631008a066c0c68226808b00140ad809f059e0cbc703939f0c624e647a88045235a16bc0d8831506cb399472688550122126218ac04b27320e9c091853906290cbe9cc8e07273e18c439a84bd0b5e06c42ab89ef088229ba167d399008a0e9c9f6813d013e46b41bb800502b6060c7198187282a05dc3e488550d52538c05e902100d60b3a043c08712a61cd2022c00502b6152c9f6832f235a4fb409e9421013e0114002815b122a0234a0a8365031a05cc1df804b179e07dc61f4365a35a50849f6813d122a02442a585af0ebe06c40d4851d08750cbe0cc9550863705cc03d831b1fd6078c0e5431b80962b3c1788ab884b70cac9cf8e0706ee16bc002815b0362462452494191ea2021c12d89fc862b36ac57942bd857a0c5477a84151dc90c5620d841722650bee0258c1d18ae378462442bd9dde451420c912c849f012c6758c3b194234ec6679329049d08be002815b146a240411742bb93ea23844d042598d5612ec12c8a4b081a43da12cc419287509160258244848313c41e7896082f3012c002815b0482511c42c8178848b1afc42c90d88483150c35f421d8096087211dc2351f5a402a113c735097a1c3497842198cda10a4217852b149255043a3873483ef012c61882031939072e025823a82f3419c0b9c04b0579055e0258d3881e7007425f40ed8dfe2772063c04b159e2b1c5728b0b161a2b5c58087a92afd027e04f80ab8b460014986815a813f012c108817480eb012c54d40698f52375a002c06903b2012c00293f900ea027c0f18d16813f012c1df8bce80eb00149fc804b077e2b92002c069000a327c56881d90575018e25a85930395001600287a327560912013c02700c61ecc3d48d8680c734743d28d24804f36146c587ad1a450016122806900ea2be4002802700c6027c05580c703b20c52063cce918260c64076825918be089c6ae40ab95b22c540638ab0813f2be404f80ab1822339c063c5c7072e0e22055c6270629027e6c586271825018e0348af90481009e002824500ea01a457c8d251992375c47288d515d211ac27d87550b46009c6918e1f25ea3412013c5a306ee4cbc9f682190f7e4b14079400580d2091403a92750722009c002809f0156031c70f8bf702ae018c5d1939d17d9031e57c8c1307060aaa055c1e3048a168c97a891900d209141c88027013e031c1c085bd035e2be40778b0312d212d438e859311a623648b4889510fa1e3c9c486810e761cf40b980ab15f505ce2d18a0f23fa2bd42989548818f2be417d409fa4ea05ca031c54f029a168c031400580d2091403a8391004e168c57492f524ea2f4c0d78af91a4a0e3c2dd80ef1416348c4bc8d05096a164c70f88d311b2236c8b4889510fa21bc3c7878d0d821a0439d873d000a30d404f8cf901571b8c13a8a0f24a21b144298531117213441dc8868813f1a4c04f945f03ed00160d8837322c202ac0024063a6f6018c2b99558804f168c0d8837727324cbc10c87bf14aa)) (q (ReplayFast.packedGroup 6 0x171c10387a314fa270c2f642078b8e49d4103937b0a62051c67384af19ad081e93a899f02be0bcc66a8ce71016335a0e4d275040e32f464a8a5d144632a20bdc35b172a2d345c98b590f520a3a08cc01102f6168408c81c903be2ee460983830b764e4460687ad04722fb4310884722d2170c075938f259108e634885c31b66214c4b5849d20022fda0e4c17b140607245dc8c13175616ec9c88c0d0f5a085e6de821711d90726008817b03be04662d08b95169a2c9c0e48b4327222e343d6811907221eb41c180eb23fa36cc5b68203063e18843348847109645a440b8dd9278608e439c86c10426124c8d18291032e4f220e4c1af0b760e0c2d0835b047a4e445c688070f5a36f41d9869111ca23b45bb881b109a094c15387d282f700441ad817b043a07242f0802703be30446068c130b361a3c1c1822f863e4d6a113c31f06590726501821d25fa077c6088c130c8e166c3d4831f1bc905ee5ca8b4d17261ea41c185c3049900460e4804b02f600445c38a7f1b010046117817b00220904113823b022a317211dd011177a1ecc93a899d0dc61f0c6748de9063237846b44227802205ec117824104b608ec008817b045e090412d82270b8a1ecc4b581df17ee04d425a8e1f1062237425887dd0012310c04285da84b72ce45ca858d0b8a2e4c3d98381172609364b5832516f909060bd8241049a2ef408a8c5e849f209c6e9424d844e077c52f8c0c84832e3452f8b94845f05ec5a68cbf03be2ef45dc417b82f607266278b8303be04545ff417b802205ec0e487870dc61f0c117824118ba045411d424180961e1c37187c30482093408a8c54849b16ec1ac87ad24ea40444d2814718d60a0c66a424180961e1c37187c314f21eb41c181df17460aac70f954f17f62fdc5f6868b0e624032117cb9300962e1c3d68383063e37849358b7c82f7012c0bd8b8718aa077c3c1417b82f607265a6822f184105ee008817b189e2ce462e81c903be2e8a0e4c7a924ea07220bdc17b022a07dc97e824d022a09043d48c1103be2e4a120c5e104822df45a18b931c3e0c0c46f42418b761d7411d81df0b3606b45fb8bed047f04d425a8e1f11a6237444a87dd064e310a11dc1df182105ee5c6811502eb077c606401182ea05ec0088b4d045f045410ec1df17710046008821d172a0454113c1df1825087602593f301c5004602580e30b42045497a801082332d6408c8db0843307e408f4011802207de5ff81df1705004602580e30b4207043d682c31b6647f429881f7043208fc0758011260a04749e5807903360654a4e933303f20d0498e813084331eb41ac800903be2d0c5be8b77278e12d42c883b711ca23b443d884d09a6134415a921483ef0b0c3c38bf7164e2fb45f08135096a16541db84d310f245a412b949700222eaa0e0cc0d03be2e320bdcc21009605d4071817b03822ef462f41cb80964afc07141c1a4ea070462781c9828e30a20bdc17b174507063d68c5a82f7077c59c417580964e4407140c7800a056ca0a8301282503063c981c90cb502f62e0937a810f00140ad830d008b027c002815b008a021c06080c702ea040c05e804b02f6061ca938323048902f60d8814d288e1514524857d1bb610bc3a083af017905ee0258fa50d7e216412741758096031c0228087018200140ad91f702ea549c0bd40c78096011404380c1000a056c3e587c50dfa27a4a9380c702f70c8c05e86bf10b2419a063c00502b6011404380c10f8a172c719875904760c52060c09f000a056c9f691ad06564e640cd818d0182381c197825b043219ca060c32b01821bfc1138de281830cac33982ba810f00140ad8087018202b402588590d7e3abc0bd80dc818300140ad854b0182053425540c1818e00140ad8087018238cc0bcc10300e90306025808710b21afc0638045013e05d408181731f5640b40e581f707020bec10180c082eb00140ad91f7043a0c8c0bc40c7800a056c2a58087008a027c3e587c50dfa38cc4f48fab064606ac0a68304810f011404f800502b606c42d791ad06564e6404380c71c0e50647a8836513e9031e0438045065646b404f800502b61fcc0638de30dfe1f244fa88e11c66172c2f991ed2705031e0228087273250641958676810f4e64022832b06ee16bc002815b0a96031c70394191ea2021a063c00502b6152c022832b018e1f2437f866d118a378c02484bd0e1a4a1a063c00502b6152c9f69399008a0cac8d6809f0b96031c6f18175031e0fa40e08de308e60bba0e0cde306ee16bc42a92d30d0d05ee088908e82eb00140ad854b27da04f4a1091ad035224541d2877101224b4c36840c78a963d4439a865b12a50116002815b008a05ec11780c70326067c0cc81750b52511c25b81c527de292427883390c6e498c1ea93d7122214aa0bac04b02f6031c0cf822f062e011435f8859038205d40819153229601ec1208ca11a7634c469e83831bc1090620a913e82eb012c002815b1c6605d20e0c17b008a00140ad82bf0645031e117800502b6031c056c14d288e4fbc2a28a49015a2e3a063c04b048208bc022809f000a056c35f88590382040c77e80c722a63bf40048413046a12820e0c04b0382011411786bf10b20af469c41c1813e05ec120800502b638cc10e819d134e172c1cf92810da6512428a833722b20704a1e94b28483) (q (ReplayFast.packedGroup 6 0xcd401b93bf059d090e08187c50489069e12182a282871f441e9803d034d045e1e781170592135c26a84d905da0af472281431d5a2ef417082fb060a297414842ed89b2045c26a83cf05920da40ec82a71132234c5de8ead05220bb418244d981c61b8c4ad411789aa137c34784d906be1ecc26d889911b6207c9d18099047603a408b44df879e05a226dc1c914e2135a26cc1d90661135e93f860902551356071815889a701ec9958b6489a313341ff8eea899b1324265841507fa3b52265c419082e2e02013c761004e00d2264c77f203a106c202910e892f125c69f44bf8ad622c21c5d2851b260f5a114d0490452093a142c38b12be1ffc14244bb88be116c78b8f0d044a3ca225cd0bd21921174795424d849a1fd2259c51304c112c633c8258895f2bdcaaa843a895b18dc44e44ab9706343c0ef8bfe8943128467c41c1838234721c5c95f071610341fa8ed487173b1c20090e085e70d64153838b05e50f964ef935c839f0f940e744a7a6ca0f4c8bc8e0c89432fb40ef8b7681ab15b406a4499802225e2235c59f12664db42ba936686e315b43fb436192da4c321aec54f249508fe8568cd3214908ee371823b047d0d5e0218160847f038c5de83cf1446284c3e383670d7603ec306423ba4fe267c24c81952b2105b651c846b1a2501465de83610476055c93f8ced133e05b4365835700220dc42d08d430f5a00d42e381b316da34dc1ae8ba1062e2f7c51191fd022a29344b583410322014211dc1570dc61f0c11f823a893717bc4a885e88933270c8fe44978f5a350a23ec6cb0b8e168c447814913be255211fc23f0bdd08e61db8238825b40442e381b30dc62ef424b84c517be267c511927f022a29343048341066e0d1c23e89c323fa06440cb805100c631ca028c051025a0b5a24bd011163e31fa23ecdb50aa6255a23ac11307d511ce0b4820301a111a62fc94f888cf167c9cd4465965e1a3c5bc434f93a62e6c3478bee867b28b45f540f7966e27945ba404f81ee000e001804f069e0cf4017868b1b991166736810f1dc5115e002815a886716ec21942d582e60b540a5427f81c609fa16ac6110126077c0e4827d85aa09f20f0c39b289207820a5c07b065e01ec0a580dd008a07a40e4414b81ba0c5c22b80d7852e00140a5836f1b1e113c0ad80d7272605f448683110342152c4654457a9ae2c72228c497055a3872225c0e30f9511160fe8b8487d318b43198708877701ec15c84e906610d561b683550fc6081405883ba862b235ca0a941308960cd41a0950c859f081c06e4271859e09c4274831487cf4c749998058879f2d2c08a83b0879304dc94643c38e06491438443bf8a8a174a1dec22101450eee19c94a88773064c45342efa7424d5214ac29505dd0ece025832b86be4d6a14ac29503be0caa1d8c07b075f07241d3c1df0125087e03c821e874b10bc01e83d6871f49fc008404b809650ba071c04b01c50e260258a6886fb012c42c4379809625721bbc04b1bd903ee02580fa8247012c0914373809631f21b3c04b1aa90d96025954486b7012ca93435980964ca2197c04b287d0cb6025884e8657012c5c443278096354a192c04b14610c7e025853c8637012c25943198096324a18ac04b199d0c160258cc68607012c6a343018096340217dc04b1a150bd60258d6c83e7012c0f942f380962f3a177c04b1a310b860258cf6859f012c67542c9809630c215ec04b16c50aee0258b728557012c25642a7809631c214fc04b1af10a560258c088523012c68d428f8096302a141c04b1aad09e60258c5884ef012c5794271809631e212dd5a10351094e4f386cf26e508ce119822d1fcd093e82b9027044a4352126c54d1ea5090604681132a9908fe2e0899f01d227242f6423b8b8e270c11d41898e9a062205ec547017908ee2f68bbd0f8508e6371849d0d221aec87740498ec61d940244163842a058c7da422f866e21ca113c04b18e207a45a0421d80962d5c0f48cc6842f01941f84207809632220fbc04b182d075e831905b07f241720e4c04b170d06166fd817b8912144a0a3c59b0eb606b411f412b802201ea08cc8d31e062cea008c04b0022018c5c38d6d14fe012c6c080e30206077c60381191446354a08cc04b01c635fc0508a5d14b6146466f406381de4fcc0778011177a07dc1258bbd0b8a0d6c031821d0232077c6088c0d0f6625ac11341198b8a4ea44b581df18222fb44058bf680c72d345c98063169a2e4c5c681191686404459383810d1e17141ad824b02561e5c4b589850cf22db435f8737040619a4813412b8f662ddc2cb822e82331a3c3d9837f047a09dc13c8b59109249d40c28b27035e04aa031c5c50f7a4d5c9d4896b14fa14c45bb8b7d00c62db2077c01101de35dc5c18caf035a077c5ff92752022336c64086d910920df444087ad1aea183c6b840ef8022046493a901101de183c0bd8147197e32446748d8703920df43d18de9134a35a417a8d5c839332446c38849103611445414147835a183c808927503920b242dd8147202249d44ce8ce5042e31aa0e4c5bb133a0d6c6328cb9192a08f43d686c31b7a0ecc5d088e905c247fa0bdc35b172a2d345ac81d7171903be08c901124ea00441ad80ef163e05ec0d681c9197e362c6488ce91ad208f418c8295202e093a0e4c011023249d40bd8b1f0392) (ReplayFast.packedGroup 6 0x65498682c305821dd49f9858f01d6039452694ff06f2029c99583750ebe0b2c1ce8755043a05b4008830b94761f8a165c0e30b864cbc1ba89b5053a09cca9c922b0af609a4350848f068619749c242c381c604d408f82af033647f2160c0e3026a047c9f982af23fa0de41618375113a09bc1a4819b26562934250811f04da4cac52691fd23de08bc2c780eb01ca0b0425c819527ae022c1858e7b0eaa42ac0b681df03e10b061608f1d08c241b2160c45f08b63c6209ac0e3055e36cc16081130b1e0f6409a837901ca0abc071930d0b8625ac8fe872901d60dd444e932f0ebe19e41138af709160fc4260851128320684165933885830f640718375026a227405382af23fa04746d9930d14e62a340ca82c107cf0f9c09843d981c60abc1ec80e3055e0dd409a889d06f2029c997875f01ca163c0898729025247f424584e7044e36cc09f899087b347f40cd811c826b099409a83d8876f133c5a441358d1600bc1bc80e30b86029c161932b265e0abc1ba875f1b664c344b583b7264629cc3ba80231d06004464f84d30012341467c80b5026a12747c843d984ca038c053932b265e0abc1ba83d9261a4c8c3ba8a7300463a0c21dc0111a3910de99180e287b31a2c017837901c64cbc157875f076f47f46d9819b023a19e42c78ebb044d0de607185c305860dd41bc83b70d621ccc1ec43b786ea038c16183790b862274399956286f34c7c25683d4868f0abc2d08156824718cc90e40318f46048c1a380dc80030aac1bc8875000200c21c7c19b05b20df21c0c3a5132e0f621b4c1e7160d0cfe5898b150f522ba218ac76702b10c3e22a89f685fb10ec18a8008850b0fa41eb4227886e0a14004422383b2089a0abc44f059d04561db8008817f13744d6405188821d7c8cd86b306ea4be49cd80bf23ca129a004c0511a860024676405199da16e417e400980120bf40288a231a5901460ab82fd0012014469f860f1a82404463d8223022a29343c48c3c85fb055c57a81e901562db2111c1570f0e125c9c8822285c73d3cac4409fa656027a0fac1f505fa01b4a7a91cf236e3f8a149c3d515fa0f4a11cc6f1213907ee5578ab083eb46dc0fa91e9032610ec11c81570012014498581fa84271a2c80341f585fa47a40c9843b0472084c0af81570bde0c5c0fa4239a3d2064c18a41f58f4634fc0ab8d3719a21ef42b28d42838f0da449741a78ec2069a0e1ceb1022242420dcc7bf1a5506460c887a306fa4eac4bc81b908d6191a0c8c1b912f208e41be864709922d3419f879f032202dc71481c3012e047c09e8a8c838738a405b932b0b46170c9d5924b14da11048eb8a6103ea2bbc247419186fa4cac61082390f3e32fc2d18381035e32f41af875b19521c5c46991691bb21ce41c78c6514b608f40bf809910760c5c92581c703860a4c1718191066e0c3c64a438f86fa08e42d1930d0bc10cfe32384c9010e2d3211cc37d12f206e4323838f12ca0cfc11c846b83be2d3211cc5a31c2230842d18ca9197232b49b5855319461f7c11c433f86fa25e40dc8647071e25940d78cb9197a32b42c9859f261a004405b81211c5238449b588f1036255b419f8c210aa612d42de846b0d1e4f142f1843f09d50e3e07e808703d22d320dcc1b9169a182404341b9837225e40f4838f12c913260ef8978897b32e46c2871d1ac90f2e035813f200d0d56394835487130e2417043b99fee1da47fd436186be0da41644207808a056a0acc36102b2081c135437786ee0b22103c44f040d0dde0f48b3885770b840f482ba86c303d40ac434781c6285205dc94d0175035e19080d6866b01e41dc43158992133426584d11da50c266c391c119c90c1639b8b9285f717f43f342ed81b23fd2169c553075a021423a811c857b4274373909e855f168407142a3841249f401d811e84ef167c220885a84e31bec35d426b81fa021c103425b81fa4efc04342538caa5002013c75f004d04961e88e95024909162ce87ec844733b46a087a91a85087610e8223226a0fd4882422387fe0fe4879421da22a439c205912283ff493446441fb95ea2db40f48cec83af2c3c5c681e91a39069e081803481eb038c06e4045848a15242a5815724fe09142a48291034e1c4493f82450a9238cc0c380f5008a504c19b8341282a235c18482db066a00ec02089cf277e089c9d8821c834f49fc122854901b903d61bb80dc808b504c19b8341282a03d471982450a9615142a4927f02ee173402281030f8a1afc09b830904464a340d3819f0596042a0d3c2d303410116122854924fe069c2278044834f09142a5854524fe06cc0d3855924fe06cca09834706865054122854903ae0fb4287848d09161dec9dd81fb0521075e93f81b3034e094ca098343066e50540c382450a92052c2a5871102ee1734297857b097a123c367848509fa07fc315863904d603740648583033e075c1384253a8260cdca0a81871c6609142a585450a9249fc0d9867b20421454a7895410612113c0d38653062a0f440cf8285040e09da122c253048a38cc0bb895907962afa129c24505460abca0a8e3324ea49fc0bb85cd23fa0d8424d82530b4219ec8de82bd06120c8c12d42bda8260cdc1a0927502ee068c34d8a9705b60c8a151c5cd12d5091693f8245052301141674245848a05dca0a830903450916a0a88d724fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c7fe8f9f1fd63df47fd82d905d20ad4019852d0a920342039c0211fea102c7f840338a9e151415c802b9bf60c42010c0211fde00ac73e843100663fc41fa8fed0a9e04b2019c02b1cfa020c0158e7d086200847f78ff107ea3fb49668fd925263fec9558f7d0fd204b47f582d9056a06542a28f9f00ae0b9418c8141055a052a015cff100423fbc200855300423fbc200842b1fda00ac02980730222037408e803300ef01dc3e687e08067192c3278ff909da3f62010c425004239f41928ff0804313bc32a84250462373c7f88021071e3e843a0850f1fda00cc0f583b90ffa4a3433b819b1ff613dc3148f7d1fee133c22d830283d700cc7f88425053e08741934033871e3e8428780210caa10941188dcf0fae19f40f583b90b563d0c019438f9fe210941c740219fe21094010838f9cfa0c9620692b91fd9008621288af1b9e01ac32a823106f2008433e85ab251a00ce0cf838f1ff500861188dcf0e823fb42648ffd084a12347fc86491fe21954946867703363fec30b86291efa1c2c7fb84cf006619fc22d8325004113267f88655084a4c0c73e840d1ba23fb21dcc6fd1ffe109437c8655251a0ee40ac42ef833e065417744b983d20e9459c44b19dea44cc2009120895b1ff446444a990ba2ec42ec91b08943168c002932102b5127e57d8abd0d262c4a24bcab108d62fb2159c2b303210e2618a8eb88593077c0e442a79bca0b24153823d0711042e77c840d0802441c892885d09f2042a1c4c2c905c21a4c1c48a8729c90e2616482e10712550a1e0c32f00f50e1631687f280c7152403142bf868654ec1174291924647f20f1c7bd14f906667c981bb1e5d020e04380830522059655782bf03f5006600c81151555058e4bc864703c62592043c3850522021c0c9819f0332021403f807902c6059495f84bf066a2a3414983c109321f0435f84118822125c87883f72259125e1fe83f521f5104688e90e5062a444a1e0c59d07810e8e1ff83f921e10a4e99983a284e3440c18a914482cb058c043819302ca0c8c3a693d082cb0e140428087033201fc14981630326067c98685ef097e4f4494285a1066a4bfc35f83230f862a3438c816501be029c3fe87f1124a1214138863c82c7021c0c9819f02c6104446b8a8d0bde4f443c983a381be4b0a0bac47d171a05d424b4163810e064c0cf81630745127617c846307fa352224bc47d1a3909be1b6826e874701e404283a282c70c8403c807f010a0e140438193033e0664149853711ae2a348fe85ef01be029c9e887fd0cf64c541068162882301e404280870326067c1d1d1fd097e4d5454680df14c50e16043819f24a10cd69aa827306450afe59381e917a50a4604380ab017706642d1915906724c4c0cf80a5097e0cd2041c199033e064c04380bb0332067c0c980870b8e11b41cb803b010600f493a9209066e0d0414882db057e0d1c2f442bfa3fa16741e481628523021c93a83228177171c236834123fa510c28140878176535c05d8321052202140438a9e852302ec19081810521080e17d802c8303038c05d8203057e02ec07191f70206061c0cc818100f20c8403d809303be07242ad825b0fe211cc35f837d2059096e35392ce840702ec190819f00f60344008855b0fe2080c0b4416393c227e420a831520e102ee05d80dd079e058a101c203042b3fcc6e782311fe210541fe83151fea3fbc3a08fec82c702ec06e816301d6064c0ec80e3010a024c50d80fb006219e43e58f75039a3f5a0b1c07b033e064c05d80dd0646482418b807306620ae410a8fb501c6096c08192a70126077c0b181c9102a0bd212dc21504b652643e292a702b20d7c1d18847104605a404981cd070902ee07e8199033e02ec167425b86b24a9c1b240bb81ba096c0438005230618fc0ad856b0ad2036c46b80ba87e70fcc335431f87e60c7a18dc3f306350f7e1f983de87bb0fcc1ee42ab87e60aaa004c411001111f633480088827104c004440f881e0022235c49f001111562548008881b1034004440b8816002220bc4170011114e29a8008880f101c0044405880a0022201c40300111006200800887ff0ffc00443fd87fa00221fdc3fb00110fe61fc800887ef0fdc00443f587ea002220dc41b0011106620c8008882b1054004400187fe00020c4c5cb031107de21581f681af14cc06b444f827a11f2204c113144d069e3af81a6874b03f4055439981fa021a09dd32d01c504b631683a4822f04b408b4049808e0f541eb84e1027600d427287a31c7a00c402486cf25d61a7438343778b2e114a0b8c17107310d460ca8350869f012434a434b8f7a17fa19ecd5d0f52356a18ac40900110aee15d8f6f020a3b8215dc1111ce1088e18a87c483ef153c8f541e1836a09da0abc34f0679036e07e81e101b6055c0028045069507861bb8b1d044603f40ab81f7057623343d180fd02ae2c740e4810303d2078221ec11d01b90af6372843d05790e2e2f8838a887b1b9437486ed214d0f66113848d0e0d0de632a82cb82f60fc212cc259087a002209ac13501624e2a161c4b10011087624e8008826b04d410e811a8583006c58289da843b038c99182c10eea04d408f82af23fa163ca7f932f06ea1d7c1618db3033e19e410e848b030a04bc16b9539014508760719323265e0abc6d98135023e19e400491fd033e) (ReplayFast.packedGroup 6 0xd62090c171040208440e4836f024208a42e581e506620c9c2c99379073e05a43d18693065505c6100821103920dbc090822906be1d6c2e5807704ea0dfc6d6809303ca05a419381af02fe1a4c13f87a3102a4efc55d81710572065c04c8f79022a4ee420e903105d63ee2114c3171575084603d8077074d0806a48832306b61d9c35f837d20cd01de5de80dd04d6037495391f5059e1abc03b40c78452402a05ecaf712fd027e0c180138026084404f85c70b46031c227931322b202bc0528601040102ee05d80bc84231824108807701b903e6089848d08fe1c0c15e8d5901f241cc205908a81f3440407c9130868f0d1c1ae911f07ea44c21aec40b07f244421a3d10121c60ffc877433d88aa11ac6ac42f181560a4e022816484a743c479b825188c2094462241eda172431c0048eb6821b043487840c3818641b20a4c14921d63b0c20290dc8293052400483fb2219052676883f71dbd02f605e90ee821b3b94004912c81873a941fd907a817b44441fd8ee2817702ec1fa84011d9102ee871840d1dad007e00f86e303da4eac53a87c2803f35c49fc801f06ba02f42d18149017636cc6ba87bf0186381a05ec5a31c22043405e40bb941e168c70880b7014a094c08680ba84a7168c708811d044e0f64035848d07e21efc12940bb8b46384405d8a8d027a4fb46918c5105e232c20a4c5a31c2237c405e80b71b66022205ec5a31c2246b408f8d2318a232c404182f0803f4fe42d18e110ece0a4c09e8149029a23c435f801f016e02944478a8d023a02f40358553065b10d417e862d07010a4e1ae85a322b20ce498980a50ece4fe447886bf0526044c546808500f2492c0ca83e6851b0cec19b949d051a4b9c42142939c52168c7088db3017b047404480bd00d6123412983f0803f053409e811f075a046c02f8a8d03360a4c00f8089082107b619693f31aea17140f680b71c524dec0cd811e83db4fe42d18e110f3e4fcc35d835d0b46384446388f103d90cb63cf8d70864b106414091eb22850c7e72784191cb10c6618c8ebf219e100420c90c52572435a18ccebf2182103486743039dda100488d430192f21afc41641f3893220b2003c1cd000e204c0f942ed85da0fd42008ece85db3b7420690e8817b02f48898ee507f643c2170c8dd0fba120c5b2416b9ee207340b542b5a262103477942ad8816104c77142ab881a44d214fc7751f5d0a2e08a8bec8503103420b90f882af542416c81370ced042603580df091204fc011813d021102f605e90e508023b2a05ec40d017903de0ab81df01ed08de18e8b5881ef03dc59c869108c9061e691844318661a3c1bd8d5882d744ac888958d1fa9054e0a990ff225e1034778415382a643d420b8ece82a70c540048ee882870cf467c40899ef21f0408f405582a616742cf82df09f6152419088d702fa050c0c381a9151a17bc04480df25864c5407e81dd046201540e6816a84633d6c7ac83151eb907767e08fbd082a3efa002c00520de421c2068ea6830f054c93a80d702c9054e06b81c902a603740ee818682a70a041a389310f8a08c41f681530e0e1c14314867682a70a04118834712621f1411b817d0642035c0a98af70621054e1f783ed11ae0d1c3a38515090a0fa422285b102a613d2140c34712621f140be88d70462035c2b4856b0a5e149c3a787470a8a16c40fe872d0a120fa42224237a7e208c61a387cb006219e407d90a4842b0fec75f4187830e024a0f8c301022a0b820f5c3cf153d078603d9439075d06fe1d3807a82df1aec1b390ac82cf29cc0b3801d01be2b7a0b3c13f02ce05bc3648a8d023d059e190829705160cdc073414ba0f242141fd8eb2825301ac1bc4111a3aa298490e811e821f00d44c6410785623e62079cb5f022a2d7206dc67b0ced0366a768b4681a300dca2840bd9db20fd47724077873218fc06d4073822a43ca02ec0b519f1014e2e18039266625c201cc5c324f622f4916402ba60600aa019c16d03d207c2010ce43070a38f2002c005082e0c5475040059d4a00248364001806600842118fef085e3fd4322800500023fcc18f805311190086019808500423c2401b80051fe200cc01c917f00be056c04680f3004500e6002803301ba2c1c05e8d930b4609044f140219fda00147f88033021e117401080dd160e02f457d4021810a00ca002c033010a13ec02b805f1fe200cc0008ff30462373c0028fef0852108c2468ff51fda3fe4176861d065a19040b383f31efa3c2445a8039011a21dc011812909160aac0df844d2a9900160008ff30a023e7c27d80571fe200cc118818d1efa001401084bf00ba3c24087930880bb090404681e100f900860008ff30a023e7c010803380020852014c5c1113d0086042819300b900060198553006600047f784271cfa3fc40108ff50462373c99c82371fd600a47a28107087900a627c82ff15ee0e447f884ed0502036414f87070e061de41d487c4800300a47f68ff100420f6c113807300ae00047848113033e01760a58fea800300847fa845d00ba13b406c800080bb00847fa8b6b10a2484432280331fb201741ef40738a9600ca029d21107b900a6019842d1cfa107c7f7805300423fd43228ff100e606747be8111005201da039ce7d1fea08dc7f5403380423fd40398fed1fe20ffc20c8fef1cfa4c0c0ca819f0336)) (q (ReplayFast.packedGroup 6 0x3b9a081cd8b0e7e339a07dc0e7044d03d6713801281bb0c140c840d7802600d43d18520819b47f400940ada696004a04fc8c90025024e7e491050a0a4382047cfc71f9a0fe47e9404ba496004a018c33d013e2bea009c013011e037412a808f01ba0f3c04780f500961aec1b3803101260372009c1c9002606fa049c44b215901ee0698f0e80eb128c16b404b80f6023c06e83cf011e037406b80750096286a03ac07501ae024c0ac808f01ea02b408180cd04f20a0c16a81c68097023c06e804b03c205040e2814d04b60cec9a4407581f6024c047801301ea02b43e28103051e01d416440d78126035c0e84075811e037407a85330f1601d206bc0d70392004c1d340fb811e0374228804a81af023c06e804b01ae05346c7832306660eea06bc08f01ba07840a0814d14e6096a049c08f01ea1e1c3e280dd012602bc00980fb076102be3848707023a047c24683d905fa11e42a8918881271e1c04981df0392023c07a80dd015a14cc3e2810301f6035c1be8b4b023e02bc99d86bf08e640b207dc08f01ba02b429980f500f205cc0a086a727dd035e04780dd023e04740a080e50d4d02b60938117011e03d408187c501ba0f3c05683c101ae424c834867901f604840854127822e023c07a81030f8a03741e78a1b0782273c84990690646048446b81270a1223da093c3c1011e03d408187c502b2004c03d832729922dc42cb87fb0766117c79340938026024a08bc08f01ea045a071d16d00160582070c16913b1035e4dd80df078d021e84883f520ed004e04780dd177a004c04780dd01c6535c04780dd03b2038410d80f5024e021c08180d6824f023c06e811f023a049c4ef8041011e03d411181032991049ea6b808f01ea235c08bc2230206076a06bd4d704460f0404780dd01ea035c533854b0efa01fc18c410f81ce490a076d591032a267a073c03d03a5038e93f812a81af040c187408f81fa023a066c37329ae0d92063c59f11921e8c22085c30a12364c087869e81432b2408b8c8c813f087419e8b0e80ef031c119824e80ab44cc878840f2259000603b82f100ee15242e4896b24a20224000808300090076106810c8003172403b854902fa4c349e8874d013e015425f8da914e6146c4b585ef008a06a4486807f02ba00740938000813f0dc49cb849a80030abc35f92510112146c07383370686126c0008113019603b411881dd02d20734323909880030cdc57b82af24a2022415f82a300021bfc27f409b82d2027a04bc4630dba3112000c001012e026c83782511e3d026e04d831504a23c7204dc6bf20ea0acc82d4097a12e41cc18a908a80ef01dc050809b079e175c06687c5140a038c04b80ac819b01dc05080d70106026c03c85d702fa039c1a180e326de02a406640e3810605f41df8a8d11ae05ca066c0770142026c2eb83cf015a1f1406b807f00f2044c4f9929901c6024406680ca81c705f403b80830622028406b809b00f2039c1a281a70bae1724248851f260601544868173029a060206bc083013601e41a48297053a2a349b786a7030102b601887c702dd0286071809b808a060a03bc04503060f3c071809b0bae040c3e2854500ee0c8403a40778136175c08187c5034e1514022817d030601dc10580a1052e015478882e3068a04740bd814a8143175c3e281030a8a01d203bc09b0bae1f14081854500ea026c28a85d70f8a040c022818302fa06840d3854500aa035c1f0829500ee07bc0b3407783923d3431182ed02fe02846f9807703e1026e11491f702fa05e4a95874f257a0c8417f80ad096e0ca402281a302a206dc04d810303d61a24a644179845205f40d491f70642023c0718178845305f411484b72a563774194874f0f8a026c0d181b702a108f623e84bc82e7020c0b982428453023c071844b00961f1210ac677005a091a108c41707fa0c54760420d882e0c54765420984120834729841b1b35083620b84151b41082618f8d9e840300f425341938f7e064a0f2c0dd24ea2ac20e9c043023d06be1368abc83271684528418183c205cc08187c520d105fe8628215218105a60b48315081e42220b4d06d082a41c2052c1cd05162fda04fd06f212a102c843408f813e0b3a03bc3a10295012e03b809300f60b240ac8767079e05a402583a9072a01ec1978341277e460c539950f0d4e15ac0529354809701ec03b83af0da60604381817f0b9e52bc1e78169009606c41b787570326541c50d808e832714cc0b4418182b21d9c1e7816900f61b4c2e7804b00ee1a2c01783af06de0604443827d0d0a092490293348303541c93686bd08824bac2d6861282ff05643b383cf0b9e012c03b8345072a1e54a83926d292a4df435e865308820d3c2d683b082d30f3c0ac804b00ee06040bf85e104aa01ec1b082f502d21d9c35f837d0eb6024c0f28331064e06bc2de8593096a08f43499067211e53941d083768303012c095417f824205643b3837d079e012c35f811f015e082436985e109c6291a0b8c11f015e04740d1888f00d60cb2090c085030102968c185870ada15a49df80a506de063c71481970326012c03b818b02b21d9c08e8067125204842fc86d3091e0fc4337825908f20f0a090c3cf02b21d9c0258077041a0b6c38d81370ff2486c4e682f326fa1e8c153404b82b208440e4809f00f601dc090804b03a6) (q (ReplayFast.packedGroup 6 0x4482138d0e507fe440a11ed06d20e20ffc835421187fe3f22052c0a50135005604d8015014b074474a4015802a026c0ed92f7014a08f409a86b50c6a029c0dd82270422046c249931d006e089c539819f033611c40514211802a026c0ed92f7014a08f409a86b50c6a06ec108423d802a026c05281bb044e076c97b86bb0d7218d410882ed0236112401b8a7501950846113814b01d6067c10f80a2814b005401880a505a203461389088814b026c00a80d103b60754249931503a200c4844906d07f23f340528f6881a300c400a809b03b619e4113805f27a60b1406881c903a2115c0cf8ff10c4a0b641088269047a0adc7cb90ed1e6a0eda134d1330746444a108c77904d2084423691fa84e341b41fc907a8487445489a83f921e508b65a593ed0d75005604d81db002a034c0a5865f0cc619541f682330062090c236839303a23a540558033226a414408b822d033e4332121c0150296041a00ac09b03b6090c0e480ab07e20054005806b04e10a7e03582ca8487026c0bc868b0f4600d4017829f0486047214fc0e50595090e00082168137026c33c809b04860964060815100ca0fc4069816f0199026e12186ff0135090e22382431d2a071411182d5053d090e37f824285272e5469281e9162909e60ea816484e3187c0b2424384b207b474a4211866e0afa0ddc6ff0cf105de37f8180818303040dd4149829208440a481771d8a0fd476941f19f4222bc08e41ed838a03320eed243025a011c0d5403380660da20bbc1490802103486f4169856206420a7c1c9024d041e05581648003072417881dd00020a4a06dc2b7020d025e13680968183036c20a80c081b7036c1fe831521c1036e87683f7221d03060dd8403081e437203ec00507c601f2002c07d0caa19dc03e81c903ba001404180652a1200049e94005839218b4002407d85e207240ee82d50a4e05dc03e81c101ce059203ec1dd03920b54292818101b605a403e95090cf6020c0d38435058501f60ee81c905aa14940c088d702a2053c0d380c10cf201f421a414f83e207740e482d50a4a090c0b7898f0ca6036c0b487530e2a19dc21a808305b20b5c1b68fa281b705a40e481dd029e0b540c085270a4a063432981c1086a19e40d380da838318b416d4169839205f416a94ea80ab01541388415081643ea0acc1ed02b210341c441599d6a105c85d410d8d7e25e400ec10d003a3bbc20690fa82a307240c0824302de059c0e0824303e205640a8804503ba07240b4825883831bfc03d415982b2020c13c81c903ba05a600082f102c905660e4824302ce07c40ac8e952aa205640f882430c66059c74a81c903020b540ee84210dfe4ad4292415983920604121816702de096437f862901a651cc3384151808e215a07bc3ad011a0472070c0f7030d02f60e38001810a054416a8159017a000414582c90112020c07040bd9bf64c1405e400182b2046c16a8151010a01fc7d0865501be000449386790a5208a406d415982a2021403c81592666000427c808305160b24044818102d21bf40704169851605640a8808500f24ccc0418475282a0b2404482eb03024c540e0847d02d242520acc08308ea08720a8c15905160214164808902a206ee0dd90eb21be0ffc87b41bb837644341fc912883770fd4205911882b30a2c042815907fa100c1fb82c90112054487640f3837603ca009c5eb0025064e0c98012864f119c009401f803e004a031c06300250c7e250801283c7078c00942918522004a18cc4a900250c3e25c801280430084009430d97b2004a014c02900250bfe256801280a7014c00940398072004a06cc0d9002502ae055801283ef07dc00942f58696004a179d24f00250bc61868012837306e400942eda45a004a122c245002509de13b801285a70b4c00941ff83fe004a126c24d00250bae28d801285c70f9400942db8716004a06ac0d500250b5625f8012859f0dc400942c992d6004a15ccdb5002503be0778012856729f400942af874a004a155c7df00250a9e6d9801285471e5c009429d8de6004a14bc79f002500960128012852b47e4009428f8bce004a145d37b00250a26935801285070d44009427f9422004a13ed391002509e634d801284d756a4009425b9266004a128c3530025093e7218012849338f40094247a7f2004a121d30d002508ce9f9801284634b6c0094229a6ae004a111d36b00250876961801284374c4c009420da2ba004a0f8d285002507be399801283d7475c00941e1a362004a0eec5c10025076e2f1801283a7150400941d18a9e004a0e4c5490025071e2e18012838b167400941bf8aa6004a0dbc7bf0025069e3de801283471eec00941838b8e004a0c0c5ef002505fe2f6801282f717a400941798bca004a0b9c5a3002505be2d0801282cf167c009415980264dec042896b02b20c542078151221d056604490dd082a43840a8c0130bde4c54927414d834a020c0d1414b8be604d40694141882e450a093d2510025048609580650241031e0098441018e049a095c01301ae494408891d70242044c9998e42824f004c942859f1b2646c424080e726c90486009859f23aa044c8fc41118026167c2e1812123f2044c2bc87730221048600985c300ca14b41448772822f045c0908ee708163bda090c4130555045e8828ecd083243ca085c3ff080e) (ReplayFast.packedGroup 6 0x643e080bf0aee00d43d1825a817f00640df80bb8f8200860638110803306fc98882bd00321bbc3768e0120e208fc6ff83f502f2008483e4019837e4c446fc801880430194243933280330af484480d11bee1bac0329333047e05e4243400d87ea41f2004c019001202ec00691eb2486010c07a400d80420034200840503a244aa010c00d0032002405d8e032222391c20b830309ba09dc0fb400d8032002405d8e031dae369477183fd060600340108289021d00860ed810f023e039c26e847702c1003600480bb003200340108efb070a0092010c00d00123b5c77183fd0606369400c80bb1c0600843d1800d02ce4db40bf40218086490c05f8276801b002405d80191dae3b8c1fe8303255605848f580431cda002c0068e77028a116498440198012006476b8ee307fe3bca00cc0190832100488f4019a262101c88840098012008415682b480133aac01080e3003205bc2b681c70012103489581792276072445781f114b219e47b886d3020a0cfa071cda5081a395a00cc021019a4a241da83271c0604a400c8ee31cf239cc9a081cd023a125a014c14308d60cfa00cce03019a04a4010840d1ee24a2429883b5064e071c32a83db268205ac08281c90592047422b80188043380c076802101c600a40b381c7088203d419380430216092407f92430fda4c5452c410b82160c9a014c0ed0052038e7308e350c5a1a72014c029004243bc14081c9004243bc0769101115e3d9c8b6800b002e0a049448fcb0a0607c40e684968053071c01080ed1c0600a4071824523d644c420b80f90649038e701891b01c607148988585082e13748a140298912008407680f9005203fe0a09130805300143fa8161008609b407f8abd08c6105c17c402181da3b24779862d00420f441ea81c5001645b40e980cc804318b46d28e03088203d413b804307ae137401488af004103b60768ec9021a3bb420a8ee2821b03e4086850f1b4a380c13b410d9b4a199c701810d1bf61fd472440ed81da106420d912b0832380c07c8e570262143c13b41319c0603e472b810d81f6137413b410b83a2072407dc0f504ee010c1eb85fd0bf2241426140f983a2072448d40ed883243ba075c42d0f8103a6032812a81cb3e541ff8f9a81c3042c76d84192229037689284191db900160e3800504a20a2c04440498bf2071c024401d838a059c7bc4005803a001433c40d381a641340048e9281a70c5420b8e90800b001400ec0bd04b1001609d80bd029207c40f680d305e20014022801d021a191c0ef80dc81a706e40f680050d7d02360e8811f023a023409a816f0ebe0224113806b01a64fb4065800f008207246fd82611b2a122a069c06b011a04d401f888f0195026e22d840b2139016604d8493023a01940ed84950236024401b802300b2005406980cb0392066c0ca83f102624d5446085f90672083a069c09b09260474981819b01f5026e0ed80df01d6026c06980e1091e15ec0728a8d033e065433c827326aa0ccc27f40e583a202240a840e1813603a40bc87a3006a039424581b101c200ba072c0d30136037c0728179002a1e8c01a857f1b8e04a414f8185057a17e46ac80ed001e0f5407d80cb023e03e40cf8fa309760a1a07dc1db02f21f0c8c5915881db05e43d180350afe039424481d10965034e04d819b01be039408f803f004604f4065409b81ca03a400a809b03a20f4c33c8b4b002a0af46ac8d65022a05d483840a59696044c136824d0cf20af46ac81d103362e340ba8d65022a066204dc00f1121005600a80a501a606ec076931f0136052cac68195044d034e076931f014a005404d819501a603b400a809b032a029498f815081db029400a809b03a2065474a80ed01f6054633c822681f7074474a819501a70724ac6928925ba034c08b8233040903b605280150136052c0dd958d01f5029637f8015013605440e88195032e3a5411380959bf63a3200ac09b03b6005437f81b70df602940a881d100b602540cf80ed02a9081622b80770065058e019910922a2102c89e41558336067c22b81d102aa37ec54b80a282ab09a413c82c505b2058c051846d29ae0e5c19940ed8d7e486c09b89fb042e568a04ac0150136054402d80a50dfe089c04a8dfb033a3a3204ac1510dfe115c0d381a1012a0c84053c7550066045a04ac15108ae0c8c03bd4d702c9016e04d81d1002a0544345802f036e069c37f81db02f21e8c01a805b1bf603b41c68a7307e20b7409b865f1696029c03b811f023a0864058826704ca042474181f280ef2d2c0e8819f033601fc188839d012a54e424c8076812b0db4185405b8136074400a8151014a1bec0db81a70dfe1e8c01a8227033e066c03f825f04d2016c4bc82d904c626d416b87550536081202dc0790336067c0a8868b005e06dc0d381db02f2087c3aa82fb04e21d44141860b00b62a340aa8095069d09c616e8661169616644da8010843f01e40cd819f03a2054437d81b70dfe076c0bc8271040a018ca9c8b4b0436456405182dd02261a9c146821e840b01fc03c82d916b6098c1839381136a19941a082050cb20cca138c07902a2016c1508b4b151a0554008809505ce4b2a12fc07f00f2066c0cf81d10d1600bc0db81a70c624abc94586bf243604dc397825f1efe0db4959831105de286c171839c84d309a4138840b07ea)))) (q (q (ReplayFast.packedGroup 6 0x38c0028457024e001406283f122da17e47428259048200dc02940e383920bc402280e3000a0592074cae9063a2b62071c1bf01bb037400081ab07c60bf421a8047038103760df80dd05210326064803f01ee032a06ec083037e05f4aa8807d80fa0c8a06dc6ad064d031e6fd81c71e9e363400740ada62a02b2049c15b040a024a054c065266614b408591d5049e1ab420440a383920814848409381460ffc1fa80928147439c205912281171b4c0ff401985b200647d2829903f1022610d81bf03a2022400381c90d7e03bc24c90f11f3203cc79b407f833638a40df81c900fe01e40ca819f03a2044c054869f018e24a49aa82ef0af6130419b8319051a022c0ab80a2818f001c0e881c90d7e1264847406d84d64c54012400f82ce03ec17b936500da003c00584b281773a9411a9088815b11040e38a590049007e00f815a811f023c05d80ad1f89030e06d8f8e8177102c1fa8fce815b08440474095840a026a048c1c7091d018e0e480630122115c03b40638392018a036c46f1d29018e04a806303a201b41e9936501e901b60e88063032e02b40368195001611047a783d10bf2088435240ad80c606540e8816707a60f4400585f9032e08844c1406d80c6035c0cb819503a23d3c4a386a500da088430285f90a220f5c2c2818303150256031819503a23d3c02183d70bf2065c5b786a48123018c0ca81d1023e010c1eb85fd0a223de408e80d700ce250c13b4063832a065c1138517012900d63b48102805f00d406e802f08023be201ad137222e101c774402f87fe037200dc01b01850036068800d0479006616b82d906da3e92003c1bf039207440038019006a00bc08781f100c602440cd819514ae02ec056905b063a336c83585051f7102b60568651022102ee0879076815b19dc946812d2a1204ba048c1bf0392038c0174063837e19e4017c035003207440df802f00f2018c7a7921d0bf20ef2031c02f00f207240df8063012202960749333018e03b2048c007037e08f2031c007037e08f40df81c9000e0064017819500c60244089847f00f237ec10b9333133e17e40528fa3014502460df81c9000e00bc03c811b015a08f499981c7092a0bfc02c8091026a29d442240ad839206fc090406380c6052c10b823c80c703a411e402f8032001c0df81c9005e06fc0e88019006a047407f85f925f63a3201ac063003200d400381d1039206fc05680ff025207440df80af03b605e405d40ff81ce0f5a05dc11d023e035c086822701661b2408481a0815b018c01a801903a207240df85fd0bf202b408f811d015e05e40d382fb017604340fe939a8177022431986c926ea1c0a056c5f900c6001c0df80d703a2072410b80bb0479018e00c8035000e07440e481bf021e03fc0cd8195042a18aca84812d025e018c05682970406082a097c97920e904b60b781b71bbd03fe0df81c901c707c40e8810f003500d60df8679003207440df80e31e9e0224073917926ca008408f811d006a02dc05486c901fe0684a388a95027d00860e881bf0112035c01040e38032001c0e481bf01c604a60ca802b0479038e0e481bf005f089c6fd822a803307440e481bf033e0474017808901c604a433c8321044e0234035848d038e01641f880bf0296006407f412981c607440df802f0112067c08e81c90cf2089c046806b091a071c02c83f10296197c01a81170f320c22088c73905ea05b2071c1bf033e074401780890392038c086c11d044e02bc24680c7802a1c0a017c19f023e02cc05c81d1037e00bc7a793bd064d00be0cf811f017206747148167023a001c0df80d703a20724063868b231200bc0868679044e01ac245826104d60a7c097929d08d21de46dd80ff08fa41c2086c0c7037e067c08f9189039204140f886f9004904160cf81bf0392089c6fd9338818f067c08f80b3033a38a408e81d1039206fc1939243006a031c00880ff015e1c0c0db84ed060103fe0e4843a818f06fc0cf811f016607441eb85f92486047419092fb2671026e07090a2800f0ed40638327037e0724063809b08160fd483e80ff037e0724063809b07ea0ed400d81951f76067c0cd81c9021a17f42fc862b2a12041466a81bf033e19e403f8195033601e40e881c9000e080c119829709324202003c0fd0622082ca1580ad032609d41c880110932001c42186991ed9041616f834d24da0412086c1bf033e065433b802d042a195c66a8105820a0ba4172904e820b386c82140ff837e07240e880c701360fd422d845d022a0024798819502263f449a08f6b039a2fda04dc3b503e229cc19393330e060af404d8d58818f06fc205840d039203fc06381f11d51031e0df80ff018e0ed411381bb04d503fe06381bf076a072409040ed9f424ccc38340c7837e102c20683b50392031c75480e383e2006a063c1bf002a0724063800d042e26640a5400d88160032063c1bf002a07240f8843903fd02fe0b9817e8037006c1fa840d1d45006e750840120d500660df86e30032006c33c803580121bb415e8ea908024ab483e401b8032031c15e811d091a089c0df8f4f018e0af400c811d09da006a00cc019211602fc00c8e03037e031c1a382bd00ca4ccc01a8239047d00d63d18179006a121a063c6e3037e19e205fc019025a02fc11f8239211502fe0df87c10f4600d40104019837e) (ReplayFast.packedGroup 6 0x33e469182930b760dac0a38293193e01d46644015801a000c0f180e329ae1d54005800901fa06fc00a83eb040a253a00ac00b0b060022006c00303c6038ca6b800b0012020c3aa80fd040a070a005c00301c6056c00e80e3003e12aa004c003037e033400181bf001202f47b282d3001600341908247019e06043d182d5075a03dc11480e302ce178400e83ab0162262c0358023027e0cd40af801511a620348b4802904ad005600d80090016003400181bf02ce0b4c19082470302038c2f0801d07560db41d680b1049608a41ce80bd01ee00542c3856f1eca0d8c3aa87a302761b8c0c780670b1e0d5474181390e36558ca40810321560b0418d8875116e17d422d90768037000c00481bf02ce0b4c005800d0642091c0c080e30bc200741d58f65019e1e8c114813b017a348c00d871b059a057c01688d322fa134a016c80d22d22eec014c5bd039d00760df80bd2b21006e001800905a6002c006832101c606fc114816d0276348c05e80f7075a06040b385e1002a161c7b282470132033c3d183ab16ca006c472880f177637641c38ccc80370dac40188d5037a2fec0998212802b059c2b88321048e0104065864d073a0972006c003075a06fc09d8f65017a038c35f800d02e6059c24c85e1095e291ca988f5304b1003615380028017000c0e381ee801309f458980e308ae2ba450e800915d2038c0f287a9070616ec3c3835f06d203a48bb93888013000c0f18b148007002c004800303020054041814905fa1bfc13f85830fea003200ac0090016038c00d80830029006e0c088af262a087200ac0e30012096409381ed12350036002849d035d002e00480050006038c006800b003637ec0e3828f03d6004c01480151f42195400e81590cee034c20b83150c5e08947404015800a07ac0148dfb08ae096454b89d7002a207425d8afb16ee07a467c401d83d63e8432a81530cee005431780968037002c00e400d81c60024002818105aa06dc005800d00360694186806100763fc400e94df1f4204dc02a82d90186064200ec0090302030498a82f2803700149e9806500be0832006c14904b206a4037916c8017038c004800508ae002c023801d001a006c0d4401d80120b3c0c0800303ba058437f91dc80370bf4104804929bd00360238005031a024a005c005035600f403040098006038c0e88009000e047c041819b0436002c7a792931fe20b640618011193d002e005800d04fa000c00481d1000e047c041819b003619dc328802d05ea002c1e4801d0dfe07fa00ec11f033611fc04482d9147609bc7d2401b8436038c31789ed0c5604b431495091fe2126423f82532271002600480e308ae07445818003003a00bc00d826b14a5006e07180030012115c0e88b03003a00bc06a80330016078457d811515d2368c0cf801a8067038c001800908ae0744581801d005e027c07180030012115c0e88b03003a00bc0b38afb14a61ada017cad9154206b42ca8b07096a14c43d181b7034e05e40ed8b1315d22c540f380690b76059447288e711aa26ac3ec9567087e142c345848102be127c117846c803b0024071845729ae07ea004c0fd01c6115c03b80e303a2000c00481a70eaa160c019812301c6000c0048583034e1d540bc81d100664be407540098012006607180fd08ae0592004c0e3003a1d5407e800b03a2060c0bf816f02ce056c01987c1112607dc2ac8009005e026c01a80188067038c07e82050016021c841401d8116002e07180030016019408f845700d601bc9a081648017000c071916d0016029408f400b81c645b499983f10cbe0bd40e3800b03a2115c00e8117033e06540cd802b04fa04dc0b2816308da0d0419b82d712ca25e40c881e906090076071933307e2197c17a82048017038c0e880030a5a246c14e800b22da035c06340198962006420383ff1dc9006676c84192225000e00181d101c6007401b80070066067c0cd807904fa044c1e48019098e015c0618191211d00ce00181d1003a50dc019801a806f038c22b8033003a000c03681f7007200dc00d4039a47600e2019c01d0006074407181f122da115c00580c52982490c06d401d81ae000c0e880e3003a00cc02680c701f1013601980e3003a035c00181d1009a0474057810d01be01ac0bc81db01660c9c5e283f1021206d430282770a2206842ec8104809b00cc00e80e30087115c0b294d70a1a029a019c01d01ae000c0e880e3006e085c032804d014a02ac029824102ce02a200ec00303a2038c019807f011e007402183d704620bec04a804301c6115c0ca809382ca51449a0408f81c6115c1138195011e056c0b2850529ae4a9c3aa809280ff0034001800703a2039c7bc8f4f050a285c7f881b700fe02ea019c0030066001c83d40338006038c22b80ad044e06540b294d7254e1d5401980938126090a056c0e30006074400e9189008645e41eb8f4f04620bec38480e303a206dc102809b2246449c80d819b033e039416c81692185000e071800508ae03b4056803701b200e402f80030481036607680d90182049c7bc40d9815a00dc06c924301de059c0bb89eb02f503be056803701c6001422b80ee81b302b401b80e3000a115c06c80ef818a090402940d9800a02b407680d900be000e00181c7079902b607180ed01de0bf4056818081df05241ab82fc81db)) (q (ReplayFast.packedGroup 5 0x1ac21a898b08f2059c7068222800f000400283ad001a05340078133017a05c40c087a301320044003868b054e161c0b784991a460b843b54007800200340a680bd000a05c41d6803f02ba06d40c0864305aa001c13b80c8800f003c00080bd000a00340b88011029a0eb401f811d026a02e435f84991316123400180071a39003e00080dd000900360008009001a05f403e400d800206041678003001a478c9688655012100360008005002a0004004800d0642091c00283ad017a047439080030446059c00e807b03162a8c803898b0c5e34ba006c001017a00240fa8005075a0c8ca988507054e291c0b78498800f423c07890ae800300040df80030cf2018a000c1bf000619e400081bf0006001c0068227001e004c08f80b7144605d2009c00d000206fc0e480ab02ca535c95382050eaa026a007c001037e07440e482ab07a60f44073816529ae4a9c936820501c1003600081bf0392003407c8043001a071c0df81c9000e0004001808d133e29cc9998059017e05d2006c007037e000c013800103a207240e3800d001e09dc0098117002e06fc0018007133e09540ba400d837e000c0d981b102e9001e00181bf2112001c01880270392003400c826b052a00945ed879311a2013c13b4019801a422400380ab000606fc0188027000207440e4865f00260fc413b806b03660aec0fd400d839242240038003037e00c4013800103a2006410281171cce003404d4019a112001c9538106802f081430c81068003065400040139b8e005c9db4001800202ac00981648003000400180bd010a001c03c81c903a2067c33c80210256016c00c8313266600ac02c82bd034635946ac830900e5006604280bd000619e4010800701a1004e4cf9341030611b419b92a70002000c009814f0546115c00c8409003607443e1820103d5006e09380128033004c0c192a7036600041518167000601443e14013a54e535c0098015040e000c01884fb040a1d54848401582de0a9a009c00300024a9c3e140018006000405e8085000e066c0cf802104d60204009823b1a39004e21b8003051202040098173048e384411686bf12f2061c89c4013800619e4040817500ba43b2000c31f02ca060c0bf94d7254e00040b38003030206fc3aa8031014500360e3800e801707140e880cc80130b4c00240038006002c00c80088007000ca6b81e301c61d54005800901fa0814906800b001203f400180e303c608140df818300260a2c0f782b90b0e0acc3d1800d002a006ca6b87551e49006ea6b8183055e03f412082a903aa47440c6834100360a4c5b28b9316b208dc152401ba9ae0abc07e81e91a0a) (q (ReplayFast.packedGroup 4 0x114a6b800f02b6002c691400f801205cc0b7800e80230014083400f96ce040459e400b8012040447994b518cd00260028ae9000a00240058b0280130014009800904662c52004c003000a004458787ad002605bc0048afb157a1a4400781fb054e01140ec80a1006210cc5834011801e001400983750f0e13140b7800915f607ec1538001008a535c0088115160e08143aa845321f9004e0028b13002601140018005161e002457d8a4111a645a43d9801329ae2c1c0ec8015002e2b74a4b8ac2802f000c0028009002607645838b0f15f6290446f884d11a645a43d9835f1bae2b2c18e9214802b000c002801303b22c3c3d9835f29ae47d495380cf02be2b6413d80a0801b071c0064013801e0014550800503be2ac2008c16f0249003e00280aa801b00040bd40078f46001a004c001024d001e0008180800b000405e811d000a0eb400382fd04b2180c005804b01ee0b540c08003001a088c3e181671ea6558c0078009031201c40f940098002000c006822302ce003c1918008801f000400283ad017a047400382fd04b2180c005804b01ee032cab18f5308f20f2a006c0010395001e00080bd000a03dc16a811d075a000c00381c5078a088c9cc81350db5001e00080bd000a03dc08e8009075a000c006814d007e001c166813f058e) (ReplayFast.packedGroup 3 0x7000a000c000800d02e6075a000c005001200340b3800103d2002c0e2858702e605bc0b28e7f16ee0a4c5be8b9303b20e6c02294d7258e1a345a1899d08f62d6436088cd065655fc8d7830f062e2d34389944480030014004800b001a07140b9816f02ce003c2528165013a2d946918d2500020e6c1b5847b0dee389433383b511fa02d2007c16719f1002e002800d02e605940028009001a059c00581e902e6076402294d702b600441af800f10822d42008c00d02e605bc5c9400f801207a452081010231002e002800d02de059c00881d919f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34467 : (runProg 6 (evenMask 217) (s34467,get4 s34467 0) p34467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h76 h80 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7512,(R u1 Z3 1)⟩,⟨Z883,(R Z4534 u96 96),Z883,Z883⟩,⟨Z1825,Z5301,Z1825,Z1825⟩,⟨(R u113 Z2510 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3715,(R (R Z7657 u24 24) u88 88),Z180⟩,⟨Z1186,Z4716,Z1186,Z1186⟩,⟨(R Z1974 u104 104),(R (R Z5574 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2693 49),Z6796,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4008 u96 96),Z7754,(R u16 Z355 16)⟩,⟨Z1396,Z4884,Z1396,Z1396⟩,⟨Z2198,(R Z5733 u96 96),Z2198,Z2198⟩,⟨(R Z2887 u104 104),Z6887,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z554,Z4234,Z554,Z554⟩,⟨(R u29 Z1556 29),Z5178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,Z7206,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,Z7548,(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z4566,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1847,(R (R Z5440 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6534,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3758,(R (R Z7675 u24 24) u88 88),Z267⟩,⟨(R u93 Z1299 93),(R (R Z4765 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,Z5612,Z2044,Z2044⟩,⟨Z2769,(R (R Z6819 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z406,Z4043,Z7784,Z406⟩,⟨(R u76 Z1442 76),Z5066,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2233,(R Z5749 u96 96),Z2233,Z2233⟩,⟨Z2978,(R (R Z6977 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4326 u96 96),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u16 Z1625 16),Z5218,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2358 109),Z6006,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,Z7309,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R (R Z7577 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z4616,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5475,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2576 49),Z6576,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,Z3827,Z7696,Z293⟩,⟨Z1342,Z4812,Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R Z5654 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6839,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z489 76),Z4163,(R Z7817 u104 104),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),Z5110,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,(R (R Z5786 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z3020 u60 60),Z7054,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4378 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,Z5253,Z1736,Z1736⟩,⟨(R u109 Z2409 109),Z6193,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3311 u124 124),(R (R Z7337 u24 24) u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7636 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1131,Z4692,Z1131,Z1131⟩,⟨Z1943,Z5515,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z3880,Z7735,Z331⟩,⟨Z1362,(R Z4850 u96 96),Z1362,Z1362⟩,⟨Z2171,Z5700,Z2171,Z2171⟩,⟨Z2835,(R Z6857 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z528,Z4195,Z528,Z528⟩,⟨(R u29 Z1505 29),(R Z5142 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7115 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4459 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1789,(R (R Z5274 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2456,Z6424,Z2456,Z2456⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7517,(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R Z4540 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1829,Z5305,Z1829,Z1829⟩,⟨(R u113 Z2514 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3722,(R (R (R Z7661 u24 24) u88 88) u104 104),Z194⟩,⟨(R Z1196 u88 88),(R (R Z4724 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2016 103),Z5579,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2731,Z6803,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z362 16),Z4016,Z7766,(R u16 Z362 16)⟩,⟨Z1406,(R (R Z4895 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2211,(R Z5737 u96 96),Z2211,Z2211⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6947 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z558,Z4240,Z558,Z558⟩,⟨(R u29 Z1566 29),Z5185,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z5871,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3216,(R (R (R Z7230 u24 24) u88 88) u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,Z7555,(R u1 Z37 1)⟩,⟨(R u20 Z993 20),(R (R Z4580 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1854,(R (R Z5451 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R Z6540 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,Z3762,(R (R Z7679 u24 24) u88 88),Z277⟩,⟨Z1310,Z4775,Z1310,Z1310⟩,⟨Z2049,(R (R Z5622 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2774,(R (R Z6823 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),Z4048,(R Z7797 u104 104),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z5071,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,Z5754,Z2238,Z2238⟩,⟨Z2990,Z6982,Z2990,Z2990⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4334,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5230,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3268,Z7314,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7585,(R u65 Z71 65)⟩,⟨Z1091,Z4654,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5489,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2586 49),Z6588,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z297,Z3852,(R Z7707 u104 104),Z297⟩,⟨Z1347,(R (R Z4823 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2150,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2816 103),Z6843,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u76 Z496 76),Z4170,Z7826,(R u76 Z496 76)⟩,⟨(R u93 Z1493 93),Z5120,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u76 Z2275 76),Z5798,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3042,Z7085,Z3042,Z3042⟩⟩,⟨⟨Z722,(R (R Z4411 u60 60) u124 124),Z722,Z722⟩,⟨Z1753,(R Z5259 u96 96),Z1753,Z1753⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6248 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7356,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R (R Z7642 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),(R (R Z4699 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,Z5527,Z1948,Z1948⟩,⟨(R u20 Z2647 20),Z6705,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 Z335 103),Z3884,Z7740,(R u103 Z335 103)⟩,⟨Z1370,(R (R (R Z4856 u60 60) u96 96) u124 124),Z1370,Z1370⟩,⟨Z2179,(R (R Z5706 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2846,(R Z6862 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z536 u12 12),Z4203,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5147 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3169,(R Z7137 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z791 16),Z4495,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1799,Z5280,Z1799,Z1799⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6450 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3373,Z7500,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7522,(R u65 Z22 65)⟩,⟨Z934,(R (R (R Z4544 u60 60) u96 96) u124 124),Z934,Z934⟩,⟨Z1833,(R (R Z5310 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u65 Z227 65)⟩,⟨Z1200,Z4731,Z1200,Z1200⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5585 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2750,Z6808,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z371 16),Z4028,(R Z7771 u104 104),(R u16 Z371 16)⟩,⟨Z1410,Z4899,Z1410,Z1410⟩,⟨Z2219,(R Z5741 u96 96),Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z6952,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z595 76),Z4246,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1590 93),Z5189,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),(R (R Z5982 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R Z7249 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R (R Z7568 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z1003 20),Z4601,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1864,(R Z5459 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3793,(R (R Z7684 u24 24) u88 88),Z285⟩,⟨Z1321,(R (R Z4781 u60 60) u124 124),Z1321,Z1321⟩,⟨(R Z2053 u39 39),Z5641,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2778,(R (R Z6827 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z455,Z4134,(R Z7803 u104 104),Z455⟩,⟨(R u29 Z1475 29),Z5095,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2242,Z5769,Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z7004,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4350,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5237,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2381,Z6080,Z2381,Z2381⟩,⟨Z3278,Z7318,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7610 u104 104),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z4663 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1927,Z5497,Z1927,Z1927⟩,⟨(R u113 Z2602 113),(R Z6604 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3868,Z7715,Z308⟩,⟨Z1353,(R (R Z4835 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2157,(R (R Z5669 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2820,(R Z6848 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4178 u60 60) u124 124),Z7840,(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),Z5129,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u76 Z2283 76),Z5807,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3046 u124 124),Z7092,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z767,(R Z4426 u96 96),Z767,Z767⟩,⟨Z1759,(R Z5264 u96 96),Z1759,Z1759⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6355 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3320,Z7365,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R (R Z7646 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1146,Z4704,Z1146,Z1146⟩,⟨Z1957,(R Z5537 u96 96),Z1957,Z1957⟩,⟨(R Z2675 u124 124),Z6742,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3980,(R Z7745 u104 104),(R u103 Z342 103)⟩,⟨Z1381,Z4862,Z1381,Z1381⟩,⟨Z2184,(R Z5716 u96 96),Z2184,Z2184⟩,⟨Z2857,Z6868,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z542 76),Z4213,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1533 93),Z5159,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2317 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3182,(R Z7147 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R Z4515 u96 96),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1815,Z5284,Z1815,Z1815⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6458 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3385,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,Z7533,(R u65 Z26 65)⟩,⟨Z980,(R Z4551 u96 96),Z980,Z980⟩,⟨Z1837,Z5434,Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R (R Z6492 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3737,(R (R Z7670 u24 24) u88 88),Z247⟩,⟨(R u93 Z1286 93),Z4758,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),(R Z5601 u96 96),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2762,Z6813,Z2762,Z2762⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4037 u60 60) u124 124),Z7776,(R (R Z402 u88 88) u104 104)⟩,⟨Z1414,Z5058,Z1414,Z1414⟩,⟨Z2225,(R Z5745 u96 96),Z2225,Z2225⟩,⟨Z2942,(R (R Z6972 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z605 76),Z4252,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1594 93),(R Z5211 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2338 45),Z5996,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3258,(R Z7269 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R (R Z7572 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4608,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1868,(R Z5463 u96 96),Z1868,Z1868⟩,⟨(R u113 Z2557 113),Z6561,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3820,(R Z7689 u104 104),Z289⟩,⟨Z1329,Z4808,Z1329,Z1329⟩,⟨(R u109 Z2115 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z6832,Z2783,Z2783⟩⟩,⟨⟨(R Z481 u12 12),(R Z4147 u96 96),(R Z7809 u104 104),(R Z481 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,(R (R Z5780 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2999,(R Z7015 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨Z1726,(R (R Z5244 u60 60) u124 124),Z1726,Z1726⟩,⟨(R u45 Z2386 45),Z6152,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3292,(R (R Z7333 u24 24) u88 88),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7622,(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),(R (R Z4682 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1934,Z5502,Z1934,Z1934⟩,⟨(R u113 Z2612 113),Z6630,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3876,Z7731,(R Z325 u39 39)⟩,⟨Z1357,(R (R Z4846 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2161,Z5693,Z2161,Z2161⟩,⟨(R u103 Z2827 103),Z6853,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z504,Z4186,Z504,Z504⟩,⟨(R u29 Z1501 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3050 u124 124),(R (R Z7108 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4447,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1763,Z5268,Z1763,Z1763⟩,⟨Z2452,(R (R Z6402 u24 24) u88 88),Z2452,Z2452⟩,⟨Z3333,(R (R Z7489 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3707,(R (R Z7651 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1167,(R (R Z4710 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1969,Z5546,Z1969,Z1969⟩,⟨(R (R Z2679 u84 84) u124 124),Z6774,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3991,Z7749,(R u103 Z346 103)⟩,⟨Z1388,Z4872,Z1388,Z1388⟩,⟨Z2188,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2188,Z2188⟩,⟨Z2867,Z6873,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z546 76),Z4219,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1552 u96 96),Z5163,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2321 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,Z7174,Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4527 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨(R u113 Z2506 113),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3420,(R (R Z7508 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z7513,(R u1 Z8 1)⟩,⟨(R u20 Z894 20),(R Z4535 u96 96),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1826,Z5302,Z1826,Z1826⟩,⟨(R u113 Z2511 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3716,(R (R Z7658 u24 24) u88 88),(R u76 Z182 76)⟩,⟨Z1190,Z4720,Z1190,Z1190⟩,⟨Z1975,Z5576,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6799,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z4011,Z7756,Z357⟩,⟨Z1401,(R (R Z4886 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2199,(R Z5734 u96 96),Z2199,Z2199⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6889 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z555,Z4235,Z555,Z555⟩,⟨(R u29 Z1557 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),Z5868,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,Z7208,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7550,(R u65 Z34 65)⟩,⟨Z988,Z4568,Z988,Z988⟩,⟨Z1848,Z5441,Z1848,Z1848⟩,⟨(R u49 Z2528 49),Z6535,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z3759,(R (R Z7676 u24 24) u88 88),Z269⟩,⟨Z1304,Z4767,Z1304,Z1304⟩,⟨Z2045,(R (R Z5614 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2771,(R (R Z6820 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z408 1),Z4044,Z7785,(R u1 Z408 1)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5068,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2235,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2235,Z2235⟩,⟨Z2979,(R (R Z6979 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4327 u96 96),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1628 u24 24),(R (R Z5219 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2359 109),Z6008,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3264,Z7310,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7579,(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z4618,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5476,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z6578,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z294,Z3829,Z7703,Z294⟩,⟨Z1343,Z4814,Z1343,Z1343⟩,⟨Z2133,(R Z5656 u96 96),Z2133,Z2133⟩,⟨Z2796,(R Z6840 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z491,Z4164,Z7818,Z491⟩,⟨(R u93 Z1490 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,(R (R Z5787 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3037,Z7082,Z3037,Z3037⟩⟩,⟨⟨(R Z719 u80 80),(R Z4380 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1737,(R (R Z5255 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6201 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7342 u24 24) u88 88),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R (R Z7637 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1139,Z4694,Z1139,Z1139⟩,⟨Z1945,Z5516,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3881,Z7736,Z332⟩,⟨Z1364,(R Z4852 u96 96),Z1364,Z1364⟩,⟨Z2176,Z5701,Z2176,Z2176⟩,⟨Z2840,(R Z6858 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨(R u29 Z1506 29),(R Z5143 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2305 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7116 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z785 16),Z4467,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u103 Z1796 103),Z5276,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2467,Z6426,Z2467,Z2467⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7519,(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1830,Z5306,Z1830,Z1830⟩,⟨(R u113 Z2515 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R (R Z4726 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2021 103),Z5580,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2734,Z6805,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z364 16),Z4023,Z7767,(R u16 Z364 16)⟩,⟨Z1407,Z4896,Z1407,Z1407⟩,⟨Z2212,(R Z5738 u96 96),Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z6948,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z564,(R (R Z4242 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1567 29),Z5186,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3233,(R (R Z7231 u24 24) u88 88),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z7556,(R u1 Z39 1)⟩,⟨(R u20 Z997 20),Z4595,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1858,(R Z5455 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6541,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3763,(R (R Z7680 u24 24) u88 88),Z281⟩,⟨Z1311,Z4777,Z1311,Z1311⟩,⟨Z2050,Z5623,Z2050,Z2050⟩,⟨Z2775,(R (R Z6824 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),Z4124,(R Z7798 u104 104),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z5090,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2239,Z5757,Z2239,Z2239⟩,⟨Z2991,Z6987,Z2991,Z2991⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4336,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5232 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2363 109),Z6068,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3272,Z7315,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z7587,Z87⟩,⟨Z1095,Z4655,Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R (R Z5491 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z3854,(R Z7709 u104 104),Z298⟩,⟨Z1348,Z4825,Z1348,Z1348⟩,⟨Z2151,(R Z5661 u96 96),Z2151,Z2151⟩,⟨Z2817,Z6845,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z497 76),Z4172,Z7831,(R u76 Z497 76)⟩,⟨(R u93 Z1494 93),Z5122,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u76 Z2277 76),(R (R Z5799 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3043,Z7086,Z3043,Z3043⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨Z1754,(R Z5261 u96 96),Z1754,Z1754⟩,⟨(R u109 Z2420 109),Z6350,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7357,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R (R Z7643 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),(R (R Z4700 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R (R Z5529 u60 60) u124 124),Z1949,Z1949⟩,⟨(R Z2649 u60 60),(R (R Z6719 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3885,(R Z7741 u104 104),(R u103 Z336 103)⟩,⟨Z1374,(R Z4857 u96 96),Z1374,Z1374⟩,⟨Z2180,(R Z5712 u96 96),Z2180,Z2180⟩,⟨Z2851,Z6863,Z2851,Z2851⟩⟩,⟨⟨(R Z537 u12 12),(R Z4210 u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1510 29),Z5148,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),Z5853,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3179,Z7140,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4502 u60 60) u124 124),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1800,Z5281,Z1800,Z1800⟩,⟨(R Z2484 u80 80),(R (R Z6452 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3375,(R (R Z7501 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,Z7524,(R u65 Z23 65)⟩,⟨Z936,(R Z4547 u96 96),Z936,Z936⟩,⟨Z1834,(R (R Z5311 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2519 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3732,(R (R (R Z7666 u24 24) u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R (R u103 Z2026 103) u104 104),Z5593,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2754,(R Z6810 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z380,Z4030,(R Z7773 u104 104),Z380⟩,⟨Z1411,(R (R Z4901 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2220,(R Z5742 u96 96),Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z6953,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z599 76),Z4247,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1591 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3242,Z7251,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R (R Z7569 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z1004 20),Z4602,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1865 u104 104),(R Z5460 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3794,(R (R Z7685 u24 24) u88 88),Z286⟩,⟨Z1322,(R Z4802 u96 96),Z1322,Z1322⟩,⟨(R Z2055 u39 39),Z5643,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2780,(R (R Z6828 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z459,Z4136,(R Z7805 u104 104),Z459⟩,⟨(R u29 Z1477 29),Z5096,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,(R (R Z5771 u60 60) u124 124),Z2243,Z2243⟩,⟨(R Z2995 u124 124),(R Z7009 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4351,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩,⟨Z3279,Z7319,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7612,(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z4667,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1928,Z5499,Z1928,Z1928⟩,⟨(R u113 Z2603 113),(R Z6606 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z3873,Z7718,Z321⟩,⟨Z1354,(R Z4838 u96 96),Z1354,Z1354⟩,⟨Z2158,Z5675,Z2158,Z2158⟩,⟨(R u103 Z2821 103),Z6849,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4179 u60 60) u124 124),Z7841,(R u76 Z501 76)⟩,⟨(R u93 Z1498 93),Z5131,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u76 Z2286 76),(R (R Z5808 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3047 u124 124),Z7093,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4427 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1760,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1760,Z1760⟩,⟨(R u109 Z2424 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3321,(R Z7371 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3689,(R (R Z7647 u24 24) u88 88),Z141⟩,⟨(R Z1147 u88 88),Z4706,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1960,Z1960⟩,⟨(R (R Z2676 u84 84) u124 124),Z6743,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z343,Z3982,(R Z7746 u104 104),Z343⟩,⟨Z1383,Z4863,Z1383,Z1383⟩,⟨Z2185,(R Z5718 u96 96),Z2185,Z2185⟩,⟨(R Z2864 u24 24),Z6869,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u76 Z543 76),Z4215,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1534 93),Z5160,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),Z5859,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,(R Z7150 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R Z4518 u96 96),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1818,Z5293,Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3386,(R (R Z7505 u24 24) u88 88),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,Z7537,(R u65 Z27 65)⟩,⟨(R Z983 u84 84),(R Z4552 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1838,Z5437,Z1838,Z1838⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3738,(R (R Z7672 u24 24) u88 88),Z261⟩,⟨(R u93 Z1287 93),Z4759,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R Z5602 u96 96),Z2041,Z2041⟩,⟨Z2763,Z6815,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4038 u60 60) u124 124),Z7777,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1415 20),Z5060,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2229,(R Z5746 u96 96),Z2229,Z2229⟩,⟨Z2946,(R (R Z6973 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z606 76),Z4318,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1595 93),Z5213,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2339 45),(R Z5998 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3259,(R Z7270 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R (R Z7573 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z4611 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1869 u104 104),Z5468,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2558 113),Z6565,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3823,Z7690,Z290⟩,⟨Z1330,Z4809,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5648,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z6833,Z2784,Z2784⟩⟩,⟨⟨(R Z483 u12 12),(R Z4148 u96 96),(R Z7811 u104 104),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5103,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5781,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3011,Z7017,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z682 16),Z4364,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1733,(R Z5247 u96 96),Z1733,Z1733⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3293,(R (R Z7334 u24 24) u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R (R Z7633 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1936,(R (R Z5503 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6632,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z3877,Z7732,Z328⟩,⟨Z1358,Z4847,Z1358,Z1358⟩,⟨Z2162,(R (R Z5695 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u103 Z2830 103),Z6854,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z505,Z4187,Z505,Z505⟩,⟨(R u29 Z1502 29),(R Z5138 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,Z4451,Z776,Z776⟩,⟨Z1765,Z5271,Z1765,Z1765⟩,⟨(R u16 Z2453 16),(R (R Z6404 u24 24) u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z174,Z3708,(R (R (R Z7652 u24 24) u88 88) u104 104),Z174⟩,⟨(R Z1169 u24 24),(R (R Z4711 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1971 u104 104),(R (R Z5548 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6793,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z347,Z3999,Z7751,Z347⟩,⟨Z1391,(R (R Z4873 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2189,(R Z5723 u96 96),Z2189,Z2189⟩,⟨Z2868,Z6877,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z547 76),Z4220,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,Z5172,Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z5864,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3201,Z7202,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4528 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z5298,Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3422,(R (R Z7509 u24 24) u88 88),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z7515,(R u1 Z9 1)⟩,⟨Z926,(R Z4536 u96 96),Z926,Z926⟩,⟨Z1827,Z5303,Z1827,Z1827⟩,⟨(R u113 Z2512 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3718,(R (R Z7659 u24 24) u88 88),(R u76 Z185 76)⟩,⟨Z1193,(R (R Z4722 u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z1976 u104 104),Z5577,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2714 113),Z6800,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4012,Z7757,(R u16 Z358 16)⟩,⟨Z1402,Z4889,Z1402,Z1402⟩,⟨Z2209,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2209,Z2209⟩,⟨(R (R Z2890 u88 88) u104 104),Z6918,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z556,Z4236,Z556,Z556⟩,⟨(R u29 Z1564 29),Z5183,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z7209,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z7552,Z35⟩,⟨(R u20 Z991 20),(R (R Z4578 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1852,(R Z5443 u96 96),Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z275,Z3760,(R (R Z7677 u24 24) u88 88),Z275⟩,⟨Z1307,(R Z4773 u96 96),Z1307,Z1307⟩,⟨Z2046,Z5619,Z2046,Z2046⟩,⟨Z2772,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z4046,Z7786,(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5069,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2236,Z2236⟩,⟨Z2982,(R (R Z6980 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4328 u96 96),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2360 109),Z6012,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3266,Z7311,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7582,(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z4619,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R Z5478 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z295,Z3830,Z7704,Z295⟩,⟨Z1344,(R Z4815 u96 96),Z1344,Z1344⟩,⟨Z2136,(R Z5657 u96 96),Z2136,Z2136⟩,⟨(R Z2810 u39 39),Z6841,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z492,Z4167,Z7820,Z492⟩,⟨(R u93 Z1491 93),(R Z5116 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2272 76),Z5796,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3038,(R (R Z7083 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z720 u80 80),Z4402,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1749,Z5256,Z1749,Z1749⟩,⟨(R u109 Z2411 109),Z6216,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7353,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R (R Z7639 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1140,Z4696,Z1140,Z1140⟩,⟨Z1946,(R (R Z5518 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2626,Z6664,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z333 103),Z3882,Z7738,(R u103 Z333 103)⟩,⟨Z1368,(R Z4854 u96 96),Z1368,Z1368⟩,⟨Z2177,(R (R Z5702 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2841,(R Z6860 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z533 u12 12),Z4198,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1507 29),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7117 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4470 u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u103 Z1797 103),Z5278,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2473,Z6432,Z2473,Z2473⟩,⟨Z3359,Z7496,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7520,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1831,(R (R Z5307 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2516 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3725,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R (R Z4727 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5581 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2748,(R (R Z6806 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z366,Z4024,(R Z7769 u104 104),Z366⟩,⟨Z1408,Z4897,Z1408,Z1408⟩,⟨Z2215,(R Z5739 u96 96),Z2215,Z2215⟩,⟨(R u113 Z2921 113),Z6949,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4243 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1568 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z5974,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3234,(R (R Z7237 u24 24) u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,Z7565,(R u1 Z40 1)⟩,⟨(R u20 Z998 20),Z4596,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1859,(R Z5457 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6543,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3767,(R (R Z7681 u24 24) u88 88),Z282⟩,⟨Z1315,Z4778,Z1315,Z1315⟩,⟨(R Z2051 u39 39),(R (R Z5635 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2776,(R (R Z6825 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R Z7800 u104 104),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),(R Z5091 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2240,(R (R Z5758 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2992,Z6994,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4343,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5234,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),Z6074,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3273,Z7316,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7589 u104 104),(R u1 Z89 1)⟩,⟨Z1101,Z4659,Z1101,Z1101⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z6600,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z299,Z3861,(R Z7710 u104 104),Z299⟩,⟨Z1349,(R Z4827 u96 96),Z1349,Z1349⟩,⟨Z2152,(R Z5662 u96 96),Z2152,Z2152⟩,⟨Z2818,Z6846,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z498 76),Z4175,Z7832,(R u76 Z498 76)⟩,⟨(R u93 Z1495 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2279,Z5800,Z2279,Z2279⟩,⟨Z3044,Z7088,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z729 16),Z4420,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1755,(R Z5262 u96 96),Z1755,Z1755⟩,⟨(R u109 Z2421 109),(R (R Z6353 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R Z7362 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3674,(R (R (R Z7644 u24 24) u88 88) u104 104),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z4702,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1950,(R Z5535 u96 96),Z1950,Z1950⟩,⟨Z2660,Z6726,Z2660,Z2660⟩⟩,⟨⟨Z340,Z3886,(R Z7742 u104 104),Z340⟩,⟨Z1375,(R Z4858 u96 96),Z1375,Z1375⟩,⟨Z2182,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2182,Z2182⟩,⟨Z2852,Z6864,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z539 76),(R Z4211 u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3180,Z7142,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4503 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u103 Z1808 103),(R (R Z5282 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6454 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3382,(R (R Z7502 u24 24) u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,Z7525,(R u65 Z24 65)⟩,⟨(R u20 Z941 20),(R Z4548 u96 96),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1835,Z5312,Z1835,Z1835⟩,⟨(R u113 Z2521 113),(R (R Z6489 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R Z7667 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z4751,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5595 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2758,Z6811,Z2758,Z2758⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4031,(R Z7774 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1412,(R (R Z4902 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2223,(R Z5743 u96 96),Z2223,Z2223⟩,⟨(R u113 Z2934 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z600 76),Z4248,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1592 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),Z5986,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3244,Z7263,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R u20 Z1005 20),Z4603,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1866 u104 104),(R (R (R Z5461 u60 60) u96 96) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2555 113),Z6552,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z3795,(R (R Z7686 u24 24) u88 88),Z287⟩,⟨Z1323,Z4804,Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2781,Z6829,Z2781,Z2781⟩⟩,⟨⟨Z478,Z4138,(R Z7806 u104 104),Z478⟩,⟨(R u29 Z1483 29),Z5097,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2244,Z5774,Z2244,Z2244⟩,⟨(R Z2996 u124 124),(R Z7010 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4356,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z5242,Z1712,Z1712⟩,⟨(R u45 Z2383 45),(R (R Z6122 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3280,(R (R Z7320 u24 24) u88 88),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,Z7618,(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4671,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1930,(R (R Z5500 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2604 113),(R Z6608 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3874,Z7720,(R Z322 u39 39)⟩,⟨Z1355,Z4842,Z1355,Z1355⟩,⟨Z2159,(R (R Z5677 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2822,Z6850,Z2822,Z2822⟩⟩,⟨⟨Z502,(R (R Z4180 u60 60) u124 124),Z7847,Z502⟩,⟨(R u93 Z1499 93),Z5132,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2289 u124 124),Z5809,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3048 u124 124),(R (R Z7095 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4428 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1761,(R Z5266 u96 96),Z1761,Z1761⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3323,(R Z7372 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3690,(R (R Z7649 u24 24) u88 88),(R u20 Z160 20)⟩,⟨Z1148,Z4707,Z1148,Z1148⟩,⟨Z1967,(R Z5540 u96 96),Z1967,Z1967⟩,⟨(R Z2677 u84 84),Z6746,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z344 103),Z3983,(R Z7747 u104 104),(R u103 Z344 103)⟩,⟨Z1384,(R (R Z4865 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2186,(R Z5719 u96 96),Z2186,Z2186⟩,⟨(R Z2865 u24 24),Z6871,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u76 Z544 76),Z4216,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1535 93),Z5161,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2319 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4519 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z5294,Z1819,Z1819⟩,⟨(R u49 Z2491 49),(R (R (R Z6461 u24 24) u88 88) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3413,(R (R Z7506 u24 24) u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3530,Z7546,(R u65 Z28 65)⟩,⟨(R Z984 u84 84),Z4556,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1844,Z5438,Z1844,Z1844⟩,⟨(R u49 Z2525 49),(R Z6504 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3739,(R (R Z7673 u24 24) u88 88),Z262⟩,⟨(R u93 Z1292 93),Z4761,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,(R Z5603 u96 96),Z2042,Z2042⟩,⟨Z2764,Z6817,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4039 u60 60) u124 124),Z7779,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1418 20),(R Z5062 u96 96),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2230,(R (R (R Z5747 u60 60) u96 96) u124 124),Z2230,Z2230⟩,⟨Z2965,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z607 76),Z4319,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1604 u96 96),Z5215,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2356 109),(R Z6000 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,Z7307,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R (R Z7575 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R Z4612 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),(R (R Z5470 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2574,(R Z6570 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z291,Z3825,Z7692,Z291⟩,⟨Z1333,(R (R Z4810 u60 60) u124 124),Z1333,Z1333⟩,⟨(R u109 Z2121 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6836,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z486 76),Z4151,(R Z7815 u104 104),(R u76 Z486 76)⟩,⟨(R u93 Z1487 93),(R Z5104 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5782,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3016,Z7022,Z3016,Z3016⟩⟩,⟨⟨Z696,Z4367,Z696,Z696⟩,⟨Z1734,Z5248,Z1734,Z1734⟩,⟨(R u45 Z2395 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3298,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R (R Z7634 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1127,Z4687,Z1127,Z1127⟩,⟨Z1937,(R (R Z5506 u60 60) u124 124),Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z6636,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,Z3878,(R Z7733 u104 104),Z329⟩,⟨Z1359,Z4848,Z1359,Z1359⟩,⟨Z2164,Z5698,Z2164,Z2164⟩,⟨(R u103 Z2832 103),Z6855,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z510,Z4188,Z510,Z510⟩,⟨(R u29 Z1503 29),(R Z5139 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2301 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7111 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z779 16),Z4455,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1786 u39 39),Z5272,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u16 Z2454 16),Z6412,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3337,Z7491,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3710,(R (R Z7654 u24 24) u88 88),(R u76 Z176 76)⟩,⟨(R Z1170 u24 24),(R (R Z4712 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1972 u104 104),Z5554,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2681,(R (R Z6794 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z353,(R Z4006 u96 96),Z7752,Z353⟩,⟨Z1394,Z4874,Z1394,Z1394⟩,⟨Z2196,(R Z5724 u96 96),Z2196,Z2196⟩,⟨Z2871,Z6882,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z548 76),Z4227,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2323 109),Z5865,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R (R Z7203 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4531 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1823,Z5299,Z1823,Z1823⟩,⟨(R u113 Z2508 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,(R (R Z7510 u24 24) u88 88),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7516,(R u1 Z12 1)⟩,⟨Z929,(R Z4539 u96 96),Z929,Z929⟩,⟨Z1828,(R (R Z5304 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2513 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3719,(R (R (R Z7660 u24 24) u88 88) u104 104),(R Z190 u84 84)⟩,⟨(R Z1195 u88 88),(R (R Z4723 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2015 103),(R (R Z5578 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z4015,Z7758,Z360⟩,⟨Z1404,(R (R Z4891 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2210,(R Z5736 u96 96),Z2210,Z2210⟩,⟨(R (R Z2891 u88 88) u104 104),Z6946,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z557,Z4239,Z557,Z557⟩,⟨(R u29 Z1565 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,(R (R Z5870 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3211,(R (R Z7227 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,Z7554,(R u1 Z36 1)⟩,⟨(R u20 Z992 20),(R (R Z4579 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1853,Z5449,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z6538 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3761,(R (R Z7678 u24 24) u88 88),Z276⟩,⟨Z1309,Z4774,Z1309,Z1309⟩,⟨Z2047,Z5621,Z2047,Z2047⟩,⟨Z2773,(R (R Z6822 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z4047,Z7794,(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R Z5752 u96 96),Z2237,Z2237⟩,⟨Z2989,(R (R Z6981 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z615 76),Z4331,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5229,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2361 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3267,Z7313,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7583,(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4652,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5488,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z296,Z3843,(R Z7705 u104 104),Z296⟩,⟨Z1345,Z4821,Z1345,Z1345⟩,⟨Z2138,(R Z5658 u96 96),Z2138,Z2138⟩,⟨Z2815,Z6842,Z2815,Z2815⟩⟩,⟨⟨Z495,Z4168,Z7824,Z495⟩,⟨(R u93 Z1492 93),Z5117,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,Z5797,Z2273,Z2273⟩,⟨Z3041,Z7084,Z3041,Z3041⟩⟩,⟨⟨(R Z721 u80 80),Z4403,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1751,(R Z5258 u96 96),Z1751,Z1751⟩,⟨(R u109 Z2412 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3314 u96 96),(R Z7354 u104 104),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R (R Z7640 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1141,(R (R Z4698 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1947,(R Z5521 u96 96),Z1947,Z1947⟩,⟨Z2628,Z6666,Z2628,Z2628⟩⟩,⟨⟨Z334,Z3883,Z7739,Z334⟩,⟨Z1369,(R Z4855 u96 96),Z1369,Z1369⟩,⟨Z2178,(R (R Z5705 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2843,(R Z6861 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z534 u12 12),Z4200,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1508 29),(R Z5146 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,Z7132,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z787 16),Z4487,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u103 Z1798 103),Z5279,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2482 u104 104),Z6440,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3372,Z7498,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7521,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1832,Z5308,Z1832,Z1832⟩,⟨(R u113 Z2517 113),(R (R Z6485 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3726,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R (R Z4728 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5584 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2749,Z6807,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z368 16),Z4027,(R Z7770 u104 104),(R u16 Z368 16)⟩,⟨Z1409,(R (R Z4898 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2217,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6950,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4244 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1569 29),Z5188,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z5978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3235,(R Z7240 u104 104),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R (R Z7567 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u20 Z999 20),Z4599,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1860,(R Z5458 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6544,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z3773,(R (R Z7682 u24 24) u88 88),Z284⟩,⟨Z1316,Z4779,Z1316,Z1316⟩,⟨(R Z2052 u39 39),(R (R Z5640 u60 60) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2777,(R (R Z6826 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z452 65),Z4132,(R Z7802 u104 104),(R u65 Z452 65)⟩,⟨(R u29 Z1474 29),Z5093,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z5760,Z2241,Z2241⟩,⟨(R Z2993 u124 124),Z6995,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4347,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5236 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2365 109),Z6076,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3274,Z7317,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7603,(R u1 Z90 1)⟩,⟨Z1102,(R (R Z4662 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1925,(R (R Z5496 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2591 49),(R Z6602 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3866,(R Z7711 u104 104),Z300⟩,⟨Z1352,Z4833,Z1352,Z1352⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨(R u103 Z2819 103),Z6847,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z499 76),Z4176,Z7836,(R u76 Z499 76)⟩,⟨(R u93 Z1496 93),(R Z5127 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u76 Z2281 76),(R (R Z5804 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩,⟨⟨Z750,Z4422,Z750,Z750⟩,⟨Z1756,(R Z5263 u96 96),Z1756,Z1756⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6354 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3319,Z7364,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,(R (R Z7645 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z4703,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R Z5536 u96 96),Z1956,Z1956⟩,⟨Z2666,(R (R Z6736 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z341 103),Z3978,(R Z7743 u104 104),(R u103 Z341 103)⟩,⟨Z1380,Z4861,Z1380,Z1380⟩,⟨Z2183,(R Z5715 u96 96),Z2183,Z2183⟩,⟨Z2854,Z6866,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z541 76),(R Z4212 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1532 93),Z5158,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),Z5855,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3181,(R Z7146 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z797 16),Z4507,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u103 Z1809 103),Z5283,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6456 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3384,(R (R Z7503 u24 24) u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,Z7532,(R u65 Z25 65)⟩,⟨Z979,(R Z4550 u96 96),Z979,Z979⟩,⟨Z1836,Z5426,Z1836,Z1836⟩,⟨Z2522,(R (R Z6490 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z244,Z3735,(R (R Z7668 u24 24) u88 88),Z244⟩,⟨(R u93 Z1281 93),(R Z4757 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5599 u96 96),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2760,Z6812,Z2760,Z2760⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4036,(R Z7775 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1413,Z4903,Z1413,Z1413⟩,⟨Z2224,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2224,Z2224⟩,⟨(R u113 Z2939 113),Z6961,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z601 76),Z4250,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1593 93),Z5192,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2337 45),Z5992,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,(R Z7266 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R (R Z7571 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z1009 20),Z4604,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1867 u104 104),(R Z5462 u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2556 113),Z6557,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z3811,(R (R Z7687 u24 24) u88 88),Z288⟩,⟨Z1327,Z4806,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5646,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,(R Z6831 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z480 u12 12),(R Z4146 u96 96),(R Z7807 u104 104),(R Z480 u12 12)⟩,⟨(R u93 Z1484 93),Z5098,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,(R (R Z5776 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z2998 u124 124),(R Z7013 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4359 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z5243,Z1723,Z1723⟩,⟨(R u45 Z2385 45),Z6131,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3284,(R (R Z7332 u24 24) u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7620,(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z4675,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1931,Z5501,Z1931,Z1931⟩,⟨(R u113 Z2605 113),(R Z6612 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3875,Z7722,(R Z323 u39 39)⟩,⟨Z1356,Z4844,Z1356,Z1356⟩,⟨Z2160,(R (R Z5690 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u103 Z2823 103),Z6851,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z503,Z4184,Z503,Z503⟩,⟨Z1500,Z5133,Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z5810,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),(R (R Z7107 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4435,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1762,(R Z5267 u96 96),Z1762,Z1762⟩,⟨(R u16 Z2442 16),Z6378,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3328,Z7387,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,(R (R Z7650 u24 24) u88 88),(R Z163 u12 12)⟩,⟨Z1160,Z4708,Z1160,Z1160⟩,⟨Z1968,(R Z5541 u96 96),Z1968,Z1968⟩,⟨(R (R Z2678 u84 84) u124 124),Z6759,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3984,Z7748,(R u103 Z345 103)⟩,⟨Z1385,Z4869,Z1385,Z1385⟩,⟨Z2187,(R Z5720 u96 96),Z2187,Z2187⟩,⟨(R Z2866 u24 24),Z6872,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u76 Z545 76),Z4218,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1536 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2320 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,Z7172,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4520 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,(R (R Z5295 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2505 49),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,(R (R Z7507 u24 24) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z7547,(R u65 Z29 65)⟩,⟨(R Z985 u84 84),Z4563,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1846,Z5439,Z1846,Z1846⟩,⟨(R u49 Z2526 49),Z6510,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3756,(R (R Z7674 u24 24) u88 88),Z263⟩,⟨(R u93 Z1293 93),Z4763,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2043,Z2043⟩,⟨Z2768,(R (R Z6818 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4040 u60 60) u124 124),Z7782,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1424 20),Z5064,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2232,(R Z5748 u96 96),Z2232,Z2232⟩,⟨(R Z2970 u60 60),(R (R Z6975 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4320,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u16 Z1618 16),Z5217,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2357 109),Z6002,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R (R Z7308 u24 24) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R (R Z7576 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z4615,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5471,Z1871,Z1871⟩,⟨Z2575,(R Z6572 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z292,Z3826,Z7694,Z292⟩,⟨Z1335,Z4811,Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z6838,Z2786,Z2786⟩⟩,⟨⟨(R u76 Z488 76),Z4156,(R Z7816 u104 104),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),Z5109,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5783 u60 60) u124 124),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3018,Z7039,Z3018,Z3018⟩⟩,⟨⟨Z715,Z4368,Z715,Z715⟩,⟨Z1735,Z5249,Z1735,Z1735⟩,⟨(R u45 Z2398 45),(R (R Z6188 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3304,(R (R Z7336 u24 24) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R (R (R Z7635 u24 24) u88 88) u104 104),(R u65 Z115 65)⟩,⟨Z1128,Z4691,Z1128,Z1128⟩,⟨Z1940,(R (R Z5507 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6640,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3879,Z7734,(R u103 Z330 103)⟩,⟨Z1360,(R Z4849 u96 96),Z1360,Z1360⟩,⟨Z2170,(R (R Z5699 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u103 Z2833 103),(R Z6856 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨(R u29 Z1504 29),(R Z5141 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2302 45),Z5838,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7113 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4458 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1788 u39 39),Z5273,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u16 Z2455 16),(R Z6420 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3712,(R (R Z7655 u24 24) u88 88),(R u76 Z178 76)⟩,⟨(R Z1172 u24 24),Z4715,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1973 u104 104),(R (R Z5569 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2682 49),Z6795,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R Z4007 u96 96),Z7753,Z354⟩,⟨Z1395,Z4875,Z1395,Z1395⟩,⟨Z2197,(R Z5732 u96 96),Z2197,Z2197⟩,⟨Z2877,Z6883,Z2877,Z2877⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨(R u29 Z1555 29),Z5177,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,Z7205,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4532 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,(R (R Z5300 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2509 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3430,(R (R Z7511 u24 24) u88 88),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34467 ok34467)
