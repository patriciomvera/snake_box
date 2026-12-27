import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 14496235552) (lf 57349)) (node (lf 52229017165839) (lf 954870336271843392) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 1134993975838375966) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 13288824902) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 3473789) (lf 8707908134668730171440) (lf 13490004103)) (node (lf 1044936279761125512) (lf 774704907478728732) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107668906121) (lf 9298113875234985246772) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590605) (lf 7305658325498614562824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559501) (lf 954852741401444376) (lf 9076843038133824847960) (lf 114910844559501)) (node (lf 11879686289) (lf 1144031962760986710) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 698134917183275016) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8560262105793049591822) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 1134993975838007326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 7084360458003596869660) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384969) (lf 792718756635082774) (lf 14564384969) (lf 14564384969)) (node (lf 1040449) (lf 1062931982679539734) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1098997064119549984) (lf 1335443)) (node (lf 1351843) (lf 109958679560259) (lf 1351843) (lf 1351843)) (node (lf 4362477601) (lf 900814490990870572) (lf 4362477601) (lf 4362477601)) (node (lf 16443613413) (lf 972886377069330459) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 86871082819614) (lf 8781587028970692018232) (lf 9887652997285959254020)) (node (lf 90673421238059478307651596) (lf 1134993977180651550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 954863184077553718) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 118756383326216) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 774708756574732316) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 774702706307989528) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 1071941932593037320) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372058511608756486326) (lf 891794094777696276) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759285257) (lf 94565516730412) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007677) (lf 900805694897848348) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 90170355646496) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 9002839852772854530070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3359063) (lf 9003074047650059616292) (lf 1105927)) (node (lf 1368103) (lf 116561319690324) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1108013062084804712) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 112163273441356) (lf 118761215164496) (lf 112711552966797)) (node (lf 26941189316623) (lf 864790094165835828) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815628) (lf 963875880890449984) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7584194641) (lf 666609712812425228) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108525670533) (lf 954852741669879836) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 7822284261949826400280) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1062926486128656396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852466233) (lf 8781442893991406600212) (lf 7852466233) (lf 7852466233))) (node (node (lf 101715094446217) (lf 819754099167117364) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 774706004842872862) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 972867689868099620) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 8707908120375079010326) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 114361021104176) (lf 13355835527)) (node (lf 15637815463) (lf 1144052852273938499) (lf 15637815463) (lf 15637815463)) (node (lf 57729259986953) (lf 9297978767246163886132) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261412394) (lf 6124994647185017716744) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10671497359) (lf 711652308504789016) (lf 7969930297422576746566) (lf 10671497359)) (node (lf 1450033) (lf 1135012668878323776) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9372081006510169096264) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 118756651761676) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 810734798842003486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 1134990677303492632) (lf 135801968418967) (lf 135801968418967)) (node (lf 972895731106496662) (lf 81372115107860) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548161054703836) (lf 8707800032884510294036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888187405) (lf 864791188510081078) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 7822284265248361283614) (lf 12953559197) (lf 12953559197)) (node (lf 14765719760) (lf 1130538757541249062) (lf 14765719760) (lf 14765719760)) (node (lf 3375405) (lf 891809487940616224) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 16375513120) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 105560633008192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 7527082324569524437036) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 16846094424) (lf 1990819) (lf 1990819))) (node (node (lf 10268844169) (lf 3383707) (lf 9076870037741356564528) (lf 10268844169)) (node (lf 11745468587) (lf 900805697045331996) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769480) (lf 9372080995515052818484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135037413930598572) (lf 7674638242969750470664) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7674638247921714299016) (lf 963853888912908312) (lf 9003074085033454960744) (lf 7674638247921714299016)) (node (lf 1466419) (lf 6346382606463792283672) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 675621310113693716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 810733702350274588) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307448473) (lf 10403102742) (lf 119311307448473) (lf 119311307448473)) (node (lf 8389533761) (lf 9002758787979561713686) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 872488965) (lf 3457353) (lf 91270471270436) (lf 872488965)) (node (lf 1351717) (lf 1144024264971190339) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 9371864818334892130348) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 1071965573368102982) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 107213927612460) (lf 9076770962947600744504) (lf 112709673787531)) (node (lf 130303739125901) (lf 864785696119324716) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 1144014369366868022) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211053) (lf 134149546344456) (lf 7584211053) (lf 7584211053))) (node (node (lf 46731190509573) (lf 878297595318222876) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025198314593337364) (lf 9297942723055982067736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 698136016963354636) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913337) (lf 1062930883167911956) (lf 7986913337) (lf 7986913337))) (node (node (lf 48930482233353) (lf 1135014320024813612) (lf 48930482233353) (lf 48930482233353)) (node (lf 94905178124558540946620442) (lf 918820093407363100) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1269792) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 118757322850326) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 127554489745446) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 117655261069379) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 5534689829625983565832) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582794) (lf 9664593987) (lf 134154378182736) (lf 7527046286980976582794)) (node (lf 34637770711055) (lf 1135006071808557108) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730823) (lf 1144019866925006912) (lf 16040730823) (lf 16040730823)) (node (lf 7584161841) (lf 972854491231813644) (lf 7584161841) (lf 7584161841))) (node (node (lf 7822230220957885309074) (lf 89620667564060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 7822320290746845429784) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 747682759824424974) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7047159865) (lf 7969822183543728963604) (lf 7047159865) (lf 7047159865))) (node (node (lf 828746454143238280) (lf 918833290969448500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 783713204097630238) (lf 1548349) (lf 1548349)) (node (lf 1810589) (lf 792724804284579878) (lf 1810589) (lf 1810589)) (node (lf 3408159) (lf 792723697592205344) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3359083) (lf 130853695766576) (lf 7305658333200028598407)) (node (lf 11879620745) (lf 774702708455473176) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 864790092018352180) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 8707538817509052563464) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 783715955561054232) (lf 9003074066341757288518) (lf 11745222795)) (node (lf 62126769446957) (lf 963880281084444744) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432137) (lf 963882477960216652) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 9003074034455920082956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421443301511) (lf 878307491057238046) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 7526983236581629083676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 10403086356) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 8707908119275567382548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 963870381587324982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 9371810767442782191646) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1130512369932877872) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 1062946276330831904) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1098987168514752544) (lf 1597573)) (node (lf 104464276209814) (lf 1135012667535679552) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819226783) (lf 9371756731943835041836) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 16846258284) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3539327) (lf 118759604551736) (lf 1006739467)) (node (lf 1417261) (lf 1144000076923781148) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 864791191529979958) (lf 1679563) (lf 1679563)) (node (lf 1135037413527748780) (lf 9002803816279254106120) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 1134996726496591896) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 702645112269930520) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1130500272620437512) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 8707538824106122330132) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31337759301653) (lf 878307491996762156) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 819740901605031964) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 972862741730230294) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 7969786155846221561878) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 101166076067876) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 112157702848579) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624272048) (lf 963864885774172204) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449927751) (lf 1107994370387132486) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 100066498052150) (lf 9003074058645175894072) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 1135001673762045996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 7896125303430559924288) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856913489) (lf 8560181037701221892104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 819740898585133084) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 7379508360984463310872) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109332) (lf 747682759690207244) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986815065) (lf 7674593213570546450452) (lf 7986815065) (lf 7986815065))) (node (node (lf 84628054252200188107210760) (lf 864786790463569966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548443) (lf 9298113862040845713436) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 138004279394336) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 8560262118987189125158) (lf 4764917767)) (node (lf 15503646887) (lf 1144031961552699459) (lf 15503646887) (lf 15503646887)) (node (lf 14430036103) (lf 900815590502498350) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 138551552508028) (lf 130856380121176) (lf 9961448981879698046982)) (node (lf 131403519221903) (lf 100065222721590) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 954873079682203720) (lf 13624729743) (lf 13624729743)) (node (lf 16443662547) (lf 8707601870102859120652) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 1134992876326379548) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9371846792941266337816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 972862741193359374) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007723) (lf 118757188632596) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 963869282075697204) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 810734801861902366) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 891803996086911014) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 11140382752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989884648439812) (lf 3252619) (lf 8707800048277673082928) (lf 1188989884648439812)) (node (lf 15637717129) (lf 864774701003046936) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013063) (lf 7896107282434980642868) (lf 119311039013063) (lf 119311039013063)) (node (lf 68727060930637) (lf 828737101985218568) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745353871) (lf 819738699561877528) (lf 8781695128555888640080) (lf 11745353871)) (node (lf 1369155863667154990) (lf 112159850627148) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027399313) (lf 963886876006727764) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461493) (lf 792711602964267022) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879239) (lf 918823944785068062) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 9371657643955939688476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 1130533258775068692) (lf 5973401673) (lf 5973401673)) (node (lf 140204511772910) (lf 9076897043945958047764) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 846763051944411276) (lf 1144014371850010678) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1107982273275625499) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 12348489760) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1071971067906097184) (lf 1597575)) (node (lf 35736342749209) (lf 918844280247222339) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 16846323828) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 89620667826204) (lf 135252279214136) (lf 11476787339)) (node (lf 59926672416805) (lf 864777999537930270) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 900819988549009462) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203773485231) (lf 8707691939896383438856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 1143997876692082712) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 711652311524687896) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1130512367248523272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1144050111280365750) (lf 747678904554356756) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 48929945346057) (lf 918841537910636588) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 7896071240443822080028) (lf 12416622745) (lf 12416622745)) (node (lf 1007711) (lf 1130534358420930582) (lf 1007711) (lf 1007711)) (node (lf 3514795) (lf 101165136543766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 127554355527716) (lf 10000375941)) (node (lf 12148056197) (lf 1144026466477916236) (lf 12148056197) (lf 12148056197)) (node (lf 680003) (lf 7084360467899201519662) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1044953871208480856) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 107215269789760) (lf 127556637229126) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 963865987433283630) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990906280989769868) (lf 7896161332227578953792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856716849) (lf 8781587002582412951560) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339658901) (lf 900805692213452828) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 7084369463003828371480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 936833944040112140) (lf 65426915254343) (lf 65426915254343)) (node (lf 958553) (lf 7305703368091958116372) (lf 958553) (lf 958553))) (node (node (lf 119307280507029) (lf 95665028358190) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 1134992876326748188) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 747687708499165220) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 9002947939163911618582) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8560118009296671146032) (lf 11208302727)) (node (lf 12416508069) (lf 139648916504688) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 1135002771931398190) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 8707529810309797806088) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956875) (lf 734172511369134104) (lf 135255500439656) (lf 9731956875)) (node (lf 8781442908838841073806) (lf 918839886764146752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114362766901390) (lf 9298122893429356281928) (lf 114362766901390) (lf 114362766901390)) (node (lf 9224480056519836713138) (lf 9002803818478277361676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 774708756708950046) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 954846691403137048) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1098963530759962638) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 135249863294996) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 9297978755151535980574) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1044926383417786406) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1071947978161569824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 8560262124484747264048) (lf 84122371432583)) (node (lf 15637880969) (lf 83572548304920) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 7822338320538517733428) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 1062924286098145288) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697059469) (lf 900803493190197272) (lf 9076870055333542608976) (lf 114908697059469)) (node (lf 12953460911) (lf 1135023663994601556) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 1144031961552912470) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513980596) (lf 127552879132686) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615985488007) (lf 963857187447791646) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 774704905331245084) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 85222217744406) (lf 5973385241) (lf 5973385241)) (node (lf 1040509) (lf 891795194289324054) (lf 1040509) (lf 1040509))) (node (node (lf 8117414155484147122316) (lf 900827140743299136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 954849989938020382) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 1062950674377408544) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 15570108448) (lf 155653)) (node (lf 86440483642843358226989070) (lf 963875879145439267) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953575607) (lf 1144001175227334686) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 16845946950) (lf 1925315) (lf 1925315))) (node (node (lf 9731907717) (lf 3506557) (lf 8781695110963702595632) (lf 9731907717)) (node (lf 1044936280432230536) (lf 783712106733486108) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 972891882211819656) (lf 963869283820683316) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127590573) (lf 7674593206973476683784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559497) (lf 954846689523949592) (lf 9003074076237361938520) (lf 114910844559497)) (node (lf 106114751766673) (lf 138548129792112) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309199059) (lf 698139315229851656) (lf 16309199059) (lf 16309199059)) (node (lf 8523800663) (lf 9002983963562884136974) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026205551489900690) (lf 1135014319085289502) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 7379508363183486566428) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 792716006044074006) (lf 14564384921) (lf 14564384921)) (node (lf 8523751489) (lf 1107967979624333334) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1071984262045827104) (lf 1597587)) (node (lf 1368227) (lf 109964249923656) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 9298059827641410191404) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676901) (lf 972886381565771846) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 107212988088350) (lf 8560262128882793775160) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 1144001176435408926) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285802504266) (lf 963870383332311094) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17114718383) (lf 127552476479496) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004497941) (lf 774704902311346204) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 9297933715856727310360) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 1130534357481406472) (lf 134704470319253) (lf 134704470319253)) (node (lf 974965) (lf 936830091722489876) (lf 974965) (lf 974965))) (node (node (lf 48929945329673) (lf 107213927350316) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 9298059818845317169180) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 91269867290656) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 9076626829067826954262) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 9002803832771928522790) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 1135023665269669972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 819750797209681966) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 116557896908867) (lf 127557308317776) (lf 6346382602072256233604)) (node (lf 61026184060967) (lf 900818891184865332) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415751) (lf 9298122889031309770816) (lf 14027415751) (lf 14027415751)) (node (lf 7584194609) (lf 8707529812508821061644) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136348821) (lf 954848888547205148) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 864774698855563288) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1071941932861472780) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 860249) (lf 9002803822876323872788) (lf 860249) (lf 860249))) (node (node (lf 119307280490633) (lf 864790088998453300) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 9297933719155262193694) (lf 1400987) (lf 1400987)) (node (lf 1810645) (lf 1044925283906158628) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 9076843001849941131286) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 118759067680816) (lf 11208417415)) (node (lf 12416508041) (lf 1144052856904466556) (lf 12416508041) (lf 12416508041)) (node (lf 57730333810761) (lf 7527136372163099492404) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 6789077433839769534472) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 878288798956634136) (lf 8560226107782356140102) (lf 11745239183)) (node (lf 35737416622125) (lf 1144019868133081152) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 7896161338824648720460) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852564565) (lf 127552744914956) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421443301523) (lf 819744752982736926) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505322663) (lf 1143997876692451352) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 738675560972320788) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1139548161054703804) (lf 8781587009179482718228) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51129505521685) (lf 878307492667850806) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980123837) (lf 7896071241543333707806) (lf 16980123837) (lf 16980123837)) (node (lf 1802456) (lf 1130504673351368752) (lf 1802456) (lf 1802456)) (node (lf 3391789) (lf 936845484885409824) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 16509747232) (lf 1138821)) (node (lf 105014031999119) (lf 107215269527616) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 15570526312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490069641) (lf 3408255) (lf 9076897059339120836656) (lf 13490069641)) (node (lf 11745452171) (lf 954848892573876252) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874766045320) (lf 7527136373262611120182) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1067481769849749676) (lf 8560081958509419560968) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248256136) (lf 89620399128600) (lf 9076897090125446414440) (lf 936845489248256136)) (node (lf 3691421747) (lf 6420169582758764707864) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 747682759421771784) (lf 16309182611) (lf 16309182611)) (node (lf 140204310421719) (lf 6789077440436839301140) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 878297596391964716) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 9297969746852769595420) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 16845553686) (lf 14564270233) (lf 14564270233)) (node (lf 925761) (lf 9076545764274534137878) (lf 925761) (lf 925761)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 96768029491236) (lf 1409359877)) (node (lf 29140078338053) (lf 1144024269602144328) (lf 29140078338053) (lf 29140078338053)) (node (lf 869299194305118384) (lf 7896161321232462676012) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986815079) (lf 1130534361642156102) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 95668451541038) (lf 9003056044246666379320) (lf 95118293049483)) (node (lf 103915728511117) (lf 900814493138354220) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285802504204) (lf 900825486107148352) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129856946257) (lf 135249057988616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 9371729699350954491928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 698140415009931276) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 974953) (lf 1098959680723746836) (lf 974953) (lf 974953))) (node (node (lf 48932092911641) (lf 1144008874291871788) (lf 48932092911641) (lf 48932092911641)) (node (lf 1564861) (lf 9298077833243826683932) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 2056224) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 127553416003606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 129753513033766) (lf 2617368583)) (node (lf 12282355879) (lf 117660831318102) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504384708614) (lf 7896071250339426730030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 666607513789169672) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 13087408240) (lf 135253889826896) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 1144013271063314484) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382927) (lf 9372081002112122585152) (lf 14027382927) (lf 14027382927)) (node (lf 62129454063665) (lf 1062926485121400844) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230218758660702340) (lf 85769423708188) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 7896107267041817853976) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 10403037198) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872483031964266987576) (lf 8707691946493453205524) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 972878684850667668) (lf 954862087988478004) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 7084360459103108497438) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 1062939679260966944) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3244397) (lf 134152230699056) (lf 1122313)) (node (lf 15637815461) (lf 783709907710230552) (lf 15637815461) (lf 15637815461)) (node (lf 12101532535098593321030) (lf 9298023803242437673012) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040943787) (lf 9002686722688942260232) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 810737553325326360) (lf 8560262142076933308496) (lf 96217938911367)) (node (lf 1369129474381430828) (lf 109960827371592) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712333) (lf 1135019264605814860) (lf 1712333) (lf 1712333)) (node (lf 139104664576181) (lf 666610812324053006) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985504407) (lf 900809546275553310) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 7895918118056491204636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 16845537300) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089087) (lf 9003056024455457079316) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 7896107270340352737310) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 1130517867491098672) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 1071953475719790624) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1107994367903711264) (lf 1138823)) (node (lf 104464276209806) (lf 1135014321366990912) (lf 104464276209806) (lf 104464276209806)) (node (lf 17114325167) (lf 7084369473998944649260) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 15973179502) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 89620399390744) (lf 127555697705016) (lf 9597722763)) (node (lf 26941055131685) (lf 774706006990356510) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925323) (lf 9298023804341949300790) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 1134990677303123992) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 9297861658262689251352) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230546) (lf 828747552714588168) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310192311) (lf 9002686729286012026900) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 18143619768329) (lf 900814494413422636) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 7379562406379015110684) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 1044920335768289302) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 8707655918795945803798) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 108862657576996) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 112163273179212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115490054320) (lf 1135001672419770412) (lf 106115490054320) (lf 106115490054320)) (node (lf 7449927719) (lf 1130538759688732742) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 100065222352950) (lf 9076897063737167347768) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 1144008873016803372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 918839884616663104) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 7969930263337716285448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626131) (lf 864776894858919964) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 810731503327019032) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364884) (lf 792718755963994124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986815033) (lf 9002758786880050085908) (lf 7986815033) (lf 7986815033))) (node (node (lf 84628054252200188107194376) (lf 918829992434565166) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2056381) (lf 9371900838335818137628) (lf 2056381) (lf 2056381)) (node (lf 1126020867216195738) (lf 129752774836256) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3277079) (lf 8560181045397803286550) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 9003074048749571244070) (lf 4765048839)) (node (lf 100617059360903) (lf 138549404860528) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9298059828740921819182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161895) (lf 7305577260705321746440) (lf 7584161895) (lf 7584161895))) (node (node (lf 1215988393071165446) (lf 139648916652158) (lf 134154915053656) (lf 1215988393071165446)) (node (lf 131403384938639) (lf 1135007171320184886) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 9298113886230101524552) (lf 16040681615) (lf 16040681615)) (node (lf 16443662515) (lf 9002749775282748817420) (lf 16443662515) (lf 16443662515))) (node (node (lf 17044108140551) (lf 1135014318951071772) (lf 17044108140551) (lf 17044108140551)) (node (lf 93696104703966975552176150) (lf 918817894384107544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 1044920335231418382) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 127553281785876) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 98966986162228) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 9297969747952281223198) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 891803990382395424) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 8781587024572645507120) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 900803498022076440) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035271) (lf 900818889037381684) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 9127067656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6420178585566483398790) (lf 864774695835664408) (lf 8781713142954398154832) (lf 6420178585566483398790)) (node (lf 1369155863667154988) (lf 1135019265948090444) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1712273) (lf 1135023662652325972) (lf 1712273) (lf 1712273)) (node (lf 139104664330421) (lf 972855590743441422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782161559) (lf 918821190502998046) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 1071941933398343700) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204511772862) (lf 792716001010778134) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 990878240020267148) (lf 1144014369366499382) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 918821192918990878) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130538758212337712) (lf 1990885) (lf 1990885)) (node (lf 3309873) (lf 936849882931986464) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1098992666072973344) (lf 1204363)) (node (lf 35736342732825) (lf 918844288233209928) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953509409) (lf 864785693971841068) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906709733) (lf 16510050422) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 85771571191836) (lf 9002902921859335503928) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 900806796556959774) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 9298059833138968330294) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 9002839845076273135624) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 734173611149213724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 9297870665461944008728) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 936833943771676680) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144050111280234678) (lf 792714901499150356) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 18143619751945) (lf 954857684640227372) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 864776897878818844) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 1130537656955863062) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 7305739397988488773654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 129753378816036) (lf 11074117765)) (node (lf 15369412773) (lf 1144026463994478659) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 810743597954924590) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1130531064315183192) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 109960827043907) (lf 129755660517446) (lf 95118293049477)) (node (lf 1433647) (lf 95667176210478) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 954868681635692608) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194665) (lf 9002947931467330224136) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108525703317) (lf 900827138327379996) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 819738702581776408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 972862741059141644) (lf 48934106488855) (lf 48934106488855)) (node (lf 958521) (lf 7674638249566820237332) (lf 958521) (lf 958521))) (node (node (lf 101715094462601) (lf 107214061568046) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 1144000075715706908) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 11007123492) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 9076734915458884042774) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8781478938181588418608) (lf 13355786375)) (node (lf 11208532105) (lf 139646433361987) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 1144009971320356910) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 9002677715489687502856) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365063) (lf 702645109250031640) (lf 130857722298476) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 954868683783176256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855844003982) (lf 9371909869724328706120) (lf 130855844003982) (lf 130855844003982)) (node (lf 2007157) (lf 101164465455116) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 878296495940796446) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 9298113859841822457880) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1107970730014720014) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 7674737328758622568468) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 1135006070465912884) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 9371765731446508404766) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 1130531060959739942) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 1098969576328445984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9731907719) (lf 3375485) (lf 8707836077074692112432) (lf 9731907719)) (node (lf 828759099600830600) (lf 1134990678645768216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107668971721) (lf 918833287546896436) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016824881924623227781164) (lf 1098953083653980168) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 97316511015049) (lf 900827138058944536) (lf 8707908156658962727000) (lf 97316511015049)) (node (lf 11879702673) (lf 1144030863249358932) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1144052852273938544) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 129751902421006) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532423) (lf 86868935335966) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 9297933718055750565916) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 82471626735638) (lf 5973286937) (lf 5973286937)) (node (lf 8523849841) (lf 936831191234117654) (lf 8523849841) (lf 8523849841))) (node (node (lf 1302559) (lf 918839882200670272) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9298113863140357341214) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 936849887965347896) (lf 1990887) (lf 1990887)) (node (lf 3473717) (lf 1098979471933243424) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 15838576672) (lf 90119)) (node (lf 86441664369572614550798358) (lf 963875879145463872) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 783720900679024684) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 13959913552) (lf 1925283) (lf 1925283))) (node (node (lf 10268778629) (lf 3539325) (lf 8781713125362212110384) (lf 10268778629)) (node (lf 1044936280432214152) (lf 810733704497758236) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044949476249747592) (lf 1135006070466281524) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 6789194527430081380360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 792713258540826760) (lf 954870333587488792) (lf 9076897081329353392216) (lf 792713258540826760)) (node (lf 12953460881) (lf 139647641436272) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 698140414741495816) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 8707908115977032499214) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026202252887867526) (lf 1144003926154002462) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 7527082315773431414812) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1130500273559961622) (lf 14564368585) (lf 14564368585)) (node (lf 1024113) (lf 7305658333195195957270) (lf 1024113) (lf 1024113)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 1099005860212703264) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1135017065582231619) (lf 1400995) (lf 1400995)) (node (lf 106115691389105) (lf 7822338316140471222316) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547813) (lf 1044943975603830854) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 94568939913260) (lf 8707836081472738623544) (lf 86321394720907)) (node (lf 97318390292621) (lf 783720902826508332) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094493458444) (lf 9371909859828724056118) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1144045712696983726) (lf 129751499767816) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 878296495806578716) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 9371720692151699734552) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 1130537656016338952) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913385) (lf 972858889278324756) (lf 7986913385) (lf 7986913385))) (node (node (lf 48932092846101) (lf 1135001675037114412) (lf 48932092846101) (lf 48932092846101)) (node (lf 1007679) (lf 9371846795140289593372) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 96767425511456) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 108861718052886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 114360350015526) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 1135023662652096579) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47833655336967) (lf 9297978763947629002798) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 117657408553027) (lf 129756331606096) (lf 7526974222789667537028)) (node (lf 61026184060943) (lf 954862086713409588) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730827) (lf 9371909865326282195008) (lf 16040730827) (lf 16040730827)) (node (lf 62129722499121) (lf 9002677717688710758412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6641530511650192507012) (lf 963856087936163868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 9298023787849274884120) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 698140415144149006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 860217) (lf 101165002326036) (lf 860217) (lf 860217))) (node (node (lf 119309428007061) (lf 900818892459933748) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 9371720695450234617886) (lf 2056363) (lf 2056363)) (node (lf 1810637) (lf 1062939682415673380) (lf 1810637) (lf 1810637)) (node (lf 3522845) (lf 9076870023447705403414) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 127555160834096) (lf 13355901063)) (node (lf 15637880999) (lf 702645114417414168) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852041) (lf 7822284277342989189172) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 82472499068936) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 774708756306296856) (lf 8560262136579375169606) (lf 96217938911371)) (node (lf 62125695688749) (lf 918844284810657864) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271052884082760) (lf 954875278705459276) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7852433461) (lf 135249326424076) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834835) (lf 819741998096760862) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 9372080980121890029592) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270018969750) (lf 747682760227078164) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1139548161054572732) (lf 9002947938064399990804) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85835946946058649289785356) (lf 900819985864613942) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 864777997390446622) (lf 12685058221) (lf 12685058221)) (node (lf 1802448) (lf 11812429872) (lf 1802448) (lf 1802448)) (node (lf 3440941) (lf 972874282441244704) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 936857579513495584) (lf 1204357)) (node (lf 855771350710796430) (lf 1135012667535654947) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 810742498443296812) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 16846225512) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 3441023) (lf 108863999754296) (lf 13490135177)) (node (lf 15772016811) (lf 85771571560476) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 7822284278442500816950) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930401964) (lf 8707655911099364409352) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 936845489248239752) (lf 83570400452632) (lf 9003083094431732973676) (lf 936845489248239752)) (node (lf 12282405043) (lf 7084252369413516525592) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 1130494775062216712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421687) (lf 7305586274501646270484) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 18143619768341) (lf 810742501865848876) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107974297) (lf 9371756723147742019612) (lf 101717107974297) (lf 101717107974297)) (node (lf 977398781112287384) (lf 891797948437413910) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162371) (lf 96767089967126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3440973) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 55528894341157) (lf 954875276826345539) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304824) (lf 954857686519414828) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 1098987168514752539) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 107214061830190) (lf 9076843020541638803512) (lf 112710479093899)) (node (lf 130304007577741) (lf 918828891647868972) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 9298059838636526469184) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946225) (lf 7674737322161552801800) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321931657363) (lf 810733699330375708) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 6715425574329711493144) (lf 134702322573461) (lf 134702322573461)) (node (lf 990910679573217428) (lf 85221546655756) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974937) (lf 8707601874500905631764) (lf 974937) (lf 974937))) (node (node (lf 48932092846089) (lf 810743601377476654) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 7896161312436369653788) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 108862053597216) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 129752439291926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 134151559610406) (lf 4764852231)) (node (lf 11745419399) (lf 1135024764781297750) (lf 11745419399) (lf 11745419399)) (node (lf 14430052551) (lf 864786793483468846) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 6493920521460625080328) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582788) (lf 138549405024380) (lf 127557845188696) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 864791193677463606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 918844282663174216) (lf 16040730767) (lf 16040730767)) (node (lf 7583965233) (lf 1098955282677235724) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957683957892) (lf 107212853608476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 900803495874592792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 891797947900542990) (lf 135804250415315) (lf 135804250415315)) (node (lf 1024123) (lf 9002839851673342902292) (lf 1024123) (lf 1024123))) (node (node (lf 972878684850667656) (lf 954862082686738484) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 7379508364282998194206) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 11141341222) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 1098968476816801824) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 135251742343216) (lf 40133852209159)) (node (lf 12416491657) (lf 810731505474502680) (lf 12416491657) (lf 12416491657)) (node (lf 12101460473106039095304) (lf 9371810779537410097204) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1941613) (lf 9076473698983914684424) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 810731500307120152) (lf 9002983999846767853648) (lf 10671480967)) (node (lf 11216124835161333678124) (lf 1135017066924834888) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432081) (lf 1144026463994773580) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 9002677718788222386190) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171548823) (lf 900806791725080606) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 711654510547943452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 936833944576983060) (lf 5973401685) (lf 5973401685)) (node (lf 115457101795695841518534718) (lf 9076843000750429503508) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663780156267462668) (lf 100063074869302) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 900806794409476126) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 972874286937866288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 1098975073886666784) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1044949469739221024) (lf 1204359)) (node (lf 18144022470681) (lf 1144019866924638272) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 7527091331768779194412) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 16375832692) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 83572547936280) (lf 129754720993336) (lf 11476770955)) (node (lf 24741897609229) (lf 783713206245113886) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 9371810780636921724982) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 7674674271766769500168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 1135014318682636312) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 9371648634557661675544) (lf 16308953267) (lf 16308953267)) (node (lf 12544200349672429731860) (lf 10402988040) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805189939383) (lf 9076473705580984451092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31338296188951) (lf 900814488306475052) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526453) (lf 7527136358968959959068) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 1130531059885998102) (lf 1007709) (lf 1007709)) (node (lf 3293443) (lf 9002803823975835500566) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 114360215797796) (lf 10000343173)) (node (lf 12148121765) (lf 1135019264605519939) (lf 12148121765) (lf 12148121765)) (node (lf 581699) (lf 1144008871808729132) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 105564056191040) (lf 114362497499206) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 864786795630952494) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 9298077853035035983936) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211025) (lf 8560226073697495678984) (lf 7584211025) (lf 7584211025))) (node (node (lf 117108525670547) (lf 878307490923020316) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460757) (lf 9297969744653746339864) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269854716052) (lf 10403020812) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7986683961) (lf 6789194534027151147028) (lf 7986683961) (lf 7986683961))) (node (node (lf 84122774184073) (lf 918841538044854318) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 963856089681149980) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 130852286480416) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 8560226081394077073430) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 101166881374256) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 138546787516483) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 954858786031042606) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 7674512142180183867400) (lf 7584161865) (lf 7584161865))) (node (node (lf 1215997189164187654) (lf 139647641436227) (lf 135254426697816) (lf 1215997189164187654)) (node (lf 7010555477762724118670) (lf 1144014370574942262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 9371900862525073948744) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 8560036924712169029644) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650343447) (lf 1144003926019784732) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 9298077831044803428376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 1071941932995690510) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 129752305074196) (lf 2089211) (lf 2089211))) (node (node (lf 253979) (lf 98963563241524) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 7084369466302363254814) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 936839992360697894) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 936839987327189024) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989885655097350) (lf 3449251) (lf 9002947953457562779696) (lf 1188989885655097350)) (node (lf 15637881009) (lf 918817896531591192) (lf 15637881009) (lf 15637881009)) (node (lf 128107668906183) (lf 9298059832039456702516) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 936823494652723208) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 878307490654584856) (lf 9003074071839315427408) (lf 79724190736521)) (node (lf 11879702701) (lf 1144026465202847820) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1144030862041284692) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 114358739402766) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 918841536971112478) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401625) (lf 1098963531162615828) (lf 5973401625) (lf 5973401625)) (node (lf 140204511707326) (lf 828744798566613014) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 990895282651873428) (lf 1144021519950659638) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 9298077834343338311710) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 12349300792) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 972878680487821344) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1044953867785797664) (lf 1335435)) (node (lf 303139) (lf 954873077803057219) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 9298023798844391161900) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 16846340214) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 107212853870620) (lf 8560226100085774745656) (lf 1155085)) (node (lf 59926403915789) (lf 954849992085504030) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 9371846809433940754486) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718439) (lf 108860778528776) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 711654507528044572) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 7084324427007554584600) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230484) (lf 1044920334828765192) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1112522164304265398) (lf 828743699054985236) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31338296188949) (lf 963864884029186092) (lf 31338296188949) (lf 31338296188949)) (node (lf 864792845495992472) (lf 9298023790048298139676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 1107970730551590934) (lf 680011) (lf 680011)) (node (lf 3383707) (lf 7674674279463350894614) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 135250937036836) (lf 11074183301)) (node (lf 15369281669) (lf 963886874261880899) (lf 15369281669) (lf 15369281669)) (node (lf 1663171) (lf 9297969756748374245422) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1071975468972752984) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 109964250185800) (lf 134153707094086) (lf 112710479093893)) (node (lf 26941189349415) (lf 1135002773273673774) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 9298113881832055013440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 8560262102494514708488) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190661) (lf 918820090991370268) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 9371765728147973521432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 1044920335097200652) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 8560081965106489327636) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507017) (lf 1135002774548742190) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 9372080982320913285148) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 891802896575283236) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 8707836062781040951318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 9002839867066505691184) (lf 10134610055)) (node (lf 15637733541) (lf 139651063988336) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 7084369478396991160372) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 9076464691784659927048) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956871) (lf 878287699444989976) (lf 134156257230956) (lf 9731956871)) (node (lf 8781505959783715618958) (lf 963875883037933632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855843971214) (lf 1135017065582559304) (lf 130855843971214) (lf 130855843971214)) (node (lf 7852679253) (lf 8707691942095406694412) (lf 7852679253) (lf 7852679253))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 9371900836136794882072) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 698140415546802196) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566573) (lf 9002902902068126203924) (lf 8389566573) (lf 8389566573))) (node (node (lf 1269899) (lf 1144013272338382900) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 7379562407478526738462) (lf 12953559221) (lf 12953559221)) (node (lf 14832836817) (lf 1071947981182058534) (lf 14832836817) (lf 14832836817)) (node (lf 3309863) (lf 828759092217905184) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 9002983982254581809200) (lf 110510650499207)) (node (lf 1044936280432230564) (lf 1143997877900525592) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 119311039013001) (lf 9298077846437966217268) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127639757) (lf 90169080578056) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697059465) (lf 918817891968114712) (lf 8781695132953935151192) (lf 114908697059465)) (node (lf 106114751783057) (lf 117657408766038) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 96767426125872) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 135249460641806) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782210711) (lf 107212987826206) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 9371720694350722990108) (lf 4362543159) (lf 4362543159)) (node (lf 14564384981) (lf 747682760361295894) (lf 14564384981) (lf 14564384981)) (node (lf 8523849793) (lf 972859988789952534) (lf 8523849793) (lf 8523849793))) (node (node (lf 18144022421519) (lf 918841539252813888) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341879) (lf 9371900839435329765406) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 1130534360702631992) (lf 1892547) (lf 1892547)) (node (lf 3506485) (lf 13288128544) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 15972810784) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 105564055928896) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575583) (lf 7084360466799689891884) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 14496784472) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3359103) (lf 9003074054247129382960) (lf 13490004101)) (node (lf 3154485291) (lf 864776900026302492) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 1144013269855240244) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135037413930598604) (lf 96766150443016) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936828446616682632) (lf 963859940656201752) (lf 8781713156148537688168) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 1144052853481914492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309215443) (lf 85221278220296) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 9003056021156922195982) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 1144001175226966046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 7822230220953321111580) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 1130504671606538262) (lf 14564368537) (lf 14564368537)) (node (lf 1024065) (lf 7674593214670058078230) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1089541) (lf 3424585) (lf 1099008059235991584) (lf 1089541)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 9298077842039919706156) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 1130531063107223622) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 94567664214060) (lf 9002983986652628320312) (lf 95117487743115)) (node (lf 130304007577771) (lf 810742500590780460) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124497688531386380) (lf 1135007169977909302) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856946281) (lf 130851011411976) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801155093) (lf 783715955829489692) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 783709905562746904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 1130538755527983112) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913369) (lf 1044916484389994516) (lf 7986913369) (lf 7986913369))) (node (node (lf 31338296188937) (lf 1135001672419401772) (lf 31338296188937) (lf 31338296188937)) (node (lf 417835) (lf 7822338307344378200092) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 101165472088096) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 114359276273686) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 118758396592166) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 1144030862041055299) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 9371765740242601426990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 1130538762775740532) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 10939924592) (lf 130855843250256) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 98965711093812) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027415695) (lf 1135012667536048192) (lf 14027415695) (lf 14027415695)) (node (lf 7584161873) (lf 9395503116) (lf 7584161873) (lf 7584161873))) (node (node (lf 7822122132367603810436) (lf 963877533110681628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 9371810764144247308312) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 738675560569667598) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 729145) (lf 7674674278363839266836) (lf 729145) (lf 729145))) (node (node (lf 119309428007049) (lf 900818886352986164) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227824150015983770) (lf 7895990176750040891422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2072797) (lf 1071946881670430756) (lf 2072797) (lf 2072797)) (node (lf 3359007) (lf 9076897045045469675542) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 129754184122416) (lf 13356032135)) (node (lf 15637733513) (lf 711652313672171544) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 7305586267904576503816) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 878296495538143256) (lf 9002983994349209714758) (lf 10671480971)) (node (lf 62126769446959) (lf 954873081829687368) (lf 62126769446959) (lf 62126769446959)) (node (lf 184725470322760) (lf 9298113888429124780108) (lf 184725470322760) (lf 184725470322760)) (node (lf 68727329169461) (lf 8707836057283482812428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879251) (lf 864777994370547742) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 7379409283991684235292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 828747553519894548) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548160517701820) (lf 9002983966861419020308) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85837127537679366701088780) (lf 954863182198366262) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058205) (lf 9298023791147809767454) (lf 12685058205) (lf 12685058205)) (node (lf 1769680) (lf 891809493645049904) (lf 1769680) (lf 1769680)) (node (lf 3457325) (lf 1044931877552914464) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 972886377069330464) (lf 1335429)) (node (lf 87421510402190) (lf 1135012670153392192) (lf 87421510402190) (lf 87421510402190)) (node (lf 17114325175) (lf 9297969755648862617644) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 15838961772) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 114361557975096) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 1134992877669023772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 7896071254737473241142) (lf 5167996939) (lf 5167996939)) (node (lf 9298226494919463764140) (lf 8781442887394336833544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 107212585173016) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 7379400274593406222360) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 792718755695558664) (lf 1744981) (lf 1744981)) (node (lf 140204310323415) (lf 8559964871516177481748) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13745439023113) (lf 819749701120606252) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 7084369465202851627036) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 936833944711200790) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 9002803831672416895012) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 963882476215304259) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115624304816) (lf 9371900847131911159852) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 1098987171132375110) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 98966986424372) (lf 8781713129760258621496) (lf 86321394720901)) (node (lf 130303739076749) (lf 94567664582700) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9371846814931498893376) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211049) (lf 7969885227341442498568) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516071190675) (lf 819744752848519196) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7084360455804573614104) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 738675560435449868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974905) (lf 9002749779680795328532) (lf 974905) (lf 974905))) (node (node (lf 84628054252200188107210772) (lf 819750800632234030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548459) (lf 954848890426392604) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 114359611818016) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 135249997512726) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 135251071254566) (lf 2617434119)) (node (lf 12282290311) (lf 1135024762163740739) (lf 12282290311) (lf 12282290311)) (node (lf 15503909063) (lf 9298023799943902789678) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 6789068426640514777096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 138548129792067) (lf 129756868477016) (lf 1171471)) (node (lf 97318524510351) (lf 900819990696493110) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040681671) (lf 9298077857433082495048) (lf 16040681671) (lf 16040681671)) (node (lf 16577896691) (lf 7969732107153134878732) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957885309060) (lf 1134996726765027356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 9298059816646293913624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 936833944174329870) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 114359142055956) (lf 1040507) (lf 1040507))) (node (node (lf 972878684850651272) (lf 963869287243235380) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 7822230222052832739358) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 16845684774) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 792724797103849504) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 8560226095687728234544) (lf 1188963496369373188)) (node (lf 15637880997) (lf 819738704729260056) (lf 15637880997) (lf 15637880997)) (node (lf 12101532535098593320968) (lf 7822320306140008218676) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727060930661) (lf 792708304429383688) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 8707908152260916215888) (lf 11745222791)) (node (lf 1369155862660497452) (lf 1144024266179592264) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1712329) (lf 9372081008709192351820) (lf 1712329) (lf 1712329)) (node (lf 139104664461525) (lf 9002686725987477143566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615582834823) (lf 900827138461597726) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 9297870667660967264284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 1044920335634071572) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310388927) (lf 9003074038853966594068) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386137229) (lf 1135007172595253302) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 9298059819944828796958) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1044931880975925296) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 1107982273275625504) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1062963868517138464) (lf 1335431)) (node (lf 35736342749213) (lf 1144021520621748288) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588483047582) (lf 7527136367765052981292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693605) (lf 16375570548) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 107212585435160) (lf 134152767569976) (lf 13624254603)) (node (lf 26941055082509) (lf 819742003264143390) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 7969822176946659196936) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 1144003925751349272) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 7379409281792660979736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 16845438984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365782) (lf 738671705165398036) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 31337759301641) (lf 918828892922937388) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 7822284264148849655836) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 1071941933532561430) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 9076590800270807924758) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 118758262374436) (lf 11074084997)) (node (lf 11611185285) (lf 1135019269370642508) (lf 11611185285) (lf 11611185285)) (node (lf 614467) (lf 9372080991117006307372) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1130533262801600592) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479126669) (lf 105562780491840) (lf 118760544075846) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 900815592649981998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298815690) (lf 9371864829330008408128) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7584210993) (lf 8707800026287440527368) (lf 7584210993) (lf 7584210993))) (node (node (lf 86321931657349) (lf 900809546141335580) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 9371756720948718764056) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 891797947766325260) (lf 1761367) (lf 1761367)) (node (lf 958569) (lf 96766955749396) (lf 958569) (lf 958569))) (node (node (lf 101715094462613) (lf 95665028186147) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 9298122869240100470812) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 138005084799008) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 8707800033984021921814) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 7674674293757002055728) (lf 10134560903)) (node (lf 11879637157) (lf 138551552344176) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 9371909855430677545006) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 7969660047360073564168) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365067) (lf 139651064135806) (lf 129757942218856) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 900825488254632000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855844004038) (lf 963880278936961096) (lf 130855844004038) (lf 130855844004038)) (node (lf 16577880243) (lf 7969786150348663422988) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836387863) (lf 1144000075715338268) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 9371864807339775852568) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1130534357884059662) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 134150351650836) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 107214464221236) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 819742001116659742) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 972868789379727398) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 972868784883023904) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989885655097348) (lf 3187075) (lf 9076734929752535203888) (lf 1188989885655097348)) (node (lf 15637815433) (lf 954846693550620696) (lf 15637815433) (lf 15637815433)) (node (lf 119310502125705) (lf 9371846808334429126708) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 972852292208558088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015053) (lf 900809545872900120) (lf 9003083079038570184784) (lf 97316511015053)) (node (lf 106114751783085) (lf 116557897138260) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 1135024762163953750) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513980628) (lf 118756785979406) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118208171532435) (lf 954849988058832926) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 7527046286976412385308) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 1130537656821645332) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443678910) (lf 10066591766) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990895282651873420) (lf 900825483422752832) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 7896161313535881281566) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 16845832248) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 1044936275599491104) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 1071975465952673824) (lf 1597579)) (node (lf 319523) (lf 963880277192015939) (lf 319523) (lf 319523)) (node (lf 4362543137) (lf 7896107278036934131756) (lf 4362543137) (lf 4362543137)) (node (lf 15638241445) (lf 936857584546742342) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 89620802043934) (lf 8707800052675719594040) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 86871083188254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59929625501773) (lf 918834387058524214) (lf 59929625501773) (lf 59929625501773)) (node (lf 140203773452463) (lf 114358336749576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 878288799225069596) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 7527046284777389129752) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 1130531058946473992) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050110474928310) (lf 9932374036) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 48930482233365) (lf 94568939651116) (lf 48930482233365) (lf 48930482233365)) (node (lf 516157) (lf 7822320292945868685340) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 1130538756467507222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 8560117995003019984918) (lf 3178761) (lf 3178761)))) (node (node (node (lf 738671712145571973) (lf 3539285) (lf 8707836070477622345764) (lf 738671712145571973)) (node (lf 8412526040113556504708) (lf 116555749425219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1071984265065775208) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 112159850332227) (lf 135253218738246) (lf 112711552835717)) (node (lf 26941189349391) (lf 1144009972528431150) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 9371900858127027437632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695729) (lf 9003074032256896827400) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235077) (lf 918841536836894748) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 7379562404179991855128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1062934733606715404) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 8707655917696434176020) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007063) (lf 1144009973803499566) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1130512369127571492) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 9076770944255903072278) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 108863462883376) (lf 11208351879)) (node (lf 11879637129) (lf 1144052854756982908) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 819754095744565300) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 675614713043927048) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 734173610880778264) (lf 135255768875116) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 105562780860480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855441318030) (lf 1144024264971518024) (lf 130855441318030) (lf 130855441318030)) (node (lf 8389566549) (lf 108861046964236) (lf 8389566549) (lf 8389566549))) (node (node (lf 84022336846697872777953286) (lf 810737553727979550) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418983) (lf 9298122867041077215256) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068102) (lf 85222083526676) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852565098911132447113276) (lf 8560226080294565445652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 1144013269854871604) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 14765719760) (lf 1130534359494672422) (lf 14765719760) (lf 14765719760)) (node (lf 3326247) (lf 11811553312) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778631) (lf 3441021) (lf 9076770958549554233392) (lf 10268778631)) (node (lf 1044931881714614408) (lf 711654512695427100) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035209) (lf 954862084565925940) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 9002749773083725561864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 918841536568459288) (lf 9003056061838852423768) (lf 114908697043081)) (node (lf 12953460909) (lf 1135024763506229334) (lf 12953460909) (lf 12953460909)) (node (lf 7718215763) (lf 1269883) (lf 7718215763) (lf 7718215763)) (node (lf 1135041811574325428) (lf 7969885230639977381902) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6715326495144419672198) (lf 1134996726899245086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 783712104586002460) (lf 3825655833) (lf 3825655833)) (node (lf 119311441764505) (lf 1130494776001740822) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040497) (lf 1044917583901622294) (lf 1040497) (lf 1040497))) (node (node (lf 52229017165847) (lf 954868679756505152) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228243487) (lf 963857189192777758) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1130538758749208632) (lf 1892515) (lf 1892515)) (node (lf 3522869) (lf 13959299104) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p28098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48843ef47af81aa1ebc40f524d8b9e07ca178c24705e246ce8d987d6a4970ebc16a47b190ee1ec2924c3450491491e2aa835d0305491619985290df9472e10f91caa48714dc38d52098c7e10ec23a9208a48317f42ff8024a437486c410523f8aae16ca91ec55503090b3e3188446854f0b3c1538099051d48ee2e38340a35b46b403a43638da60f1a1afc35f06c60f1a91cc5e9236148de00d80caa39718dc8e540778cc61a2a03ac075000201da91ac63f246711d4918c61b0cb948be31c91b0a42b4854343522d81c6042a915c7bd0f9148a60f7814ca44f087c31c8248a44b107417851bd843e065c1a291bd00e9488e1608246a443205441191c48557105410842a585560a941e3521f80120054436c5290666052a0afc21f032a0d140af886d0491487638d871d0c86461290dc8590fb9486630086a48a9f153c2d94861a336218290bc2c3048d485630086f6a42701140b0800300e5480e1a592028c6b18d429f84488f4b21643d2436f8c92016c229436d86da0ed41b75211806603d438f518d843a4632901c21f2405483e10f82c1048e0344906c7d90f5f21c43d7520b8c0e17ec904c55308a5481e006800902fd48160048180a40718bc027824890db1f6c3d9c86d0f650d0627985e0867f0d041d6833ea40311342af51618b8617827fac41322c13c960c38f1d03463fd20c3c1a1035a3c920c1c187002a060a8ffc49109b11bfe08881448df7170c2c285e08d231bfc2f986fa8d1b1a442f8868ca3fb22043f3c86f0fcd47ee37086e5197947e614382cca3ef198c35251f58126030a8f9c6cf0df1084e1d883ab042547c60738024a3df1a4c26b51ed88160d9a8f5c609004947a60888180a3cf17bc2f886a490cf205443351e5880e10b2118c21d005e0a7411851e38222052a8f0c09301e51c7e04980c68e371c6c2fd871ea3bf41c483986a720dd4776203842ea267076489985b2a3b7088c12ac64b04a947662d184d6a3af0ebc1db82ff085d224644888138752206c409480590ea201259ec7070e062cf2078c41101e107de0eb81f6a3ab024c06251d383ba075c06251d18a061b628e7c4d30b65468e8d1906ea36301248d851cd8f860e6c0a251cb868e09228e4c0dd021520763cf878f8f1e207422351c7802e182a8e2c639088f10d422350b3a1661cfc39e90a8a16742cc3a49104a38710d40298448a1471ca439390a2a3830ec41e182b0a37f088c323860aa37b09248ddd11f0f3d46e608c854f0a1946de8db8ac90dbe2b128dbc6e10dca2be28dac0710fa31f4443c87a08fe321c43f851b390ee1fb2419d19b106546c621a8447235f01c48d6c81d10ee1e7a8d5c28905a946a602a84d8a34f144c8d2c87f107721d441d51a3a0ea1c9483b51a18d4603cc26c519f95be2a3410b8a9ea33b182c3ab86d50b6521ce1c3837f19211e5e3cb8872a33721dc40e51998b4e16c425c5197843a08c25b3cb9316ce0864587519580ae023a785c19b0326069c7854a6794ce085c5384d5d80aa016c26c4d039aba34140c68d029abb066c0c98d5ca32718ec32e518f8eae463a8c8c4910971463e36885b2a31b0c7c30980310465462e3798764819b10543ba40c98192002c066416b881a05aa8c4c7550e261dca8c3c1d507f6055410247678dde1ba4305421183b20842255c75508121dcc32183e30b8e1d9c331814e894f129c2c984aaa30b1d5420487748f2715142e8c8490f9510ce2e88766829f1d4c3b287670d9e18843054149829200340a7443188660eac2184791800e1e4c3c844af812e12bc063513d85ee44f23dcc8750f71460e2098776a303184c1185173887645ca8bfc315078d45f621d84730c7e114a8bdc30d06d11dde3aa87768ab3130c2ac85b29aaf355c6aa85b2a2f321e43e851778d9e1c728bac319073945ce2a9847108a545c6088803d066e052a04dc1dd013545be2e2849109d612e28b6c237004945ae26584c905b545a63aa82550c8e192c3bb5167844609528b2c11102fd1e6627a85e0828317243cc413f828204d40124131826204fc012413b8b9e04ea8b1c5cb0a5903c60ec80f1042545560eb9154a2c31d543518774a2bf088c3268254a2bb0f8421747ab90e21eaa8adc3e3085d454e0eb915290d721c443547ff8d9e1bda3cdc79b0ffd45662e383e922af1d4c3b34841911221023f1c87d0fc521263cb8844900f212442d8806a29f075c8a751558ba6454e1f081f68183174c06051518ff221d43df514f8baa0fbc0fb514d8cc61a2289dc2f92275452e3fc887510fd452631e865ca28f187437c85fb0cb945162f78718a287450c39e873f1fe9450e7fb8741203945067fd90210e924092441c1f5110544fe3218718a27b0f7c214513b873610a216fc3bd05bd44e61128227078d44de3938725203944d640c87bd90fa1ef2899c11904211fde43e87f6a26310f421f85b2a25f15b427e8516a25b13f42a2512b83a617040f4512989f616ca893c3e70272444a3cec79d10821512892c30b06a1448e1c981cc82d707640b58210a2431f3c88fc8770fad1fae43787ea8fd322243f4511d8222009288dc1d90425446611c8280a22f205c3e3c8890f8d221e4448886a22b0eb41b447c3872a0f7421440c183ae03043ccc3eb03ed07d63cc87c28277075c09d81f4a227075c0fa5111811a073a887c49309ad) (q (ReplayFast.packedGroup 6 0x224206fc41101bd4c668c786fca62f048c0f4514ba2960ca298ac429076e0aca447c14322252046408888ea62720ec289489191221db2988c405085d147e28f85b2a61f1724943530d8616202a427c84f09454c2e1e885b7013e4c2609581ec81bf037c88d53078b0e4c162e185e2a6070e6c980c30508614bfe20485c907c207dc080842ea5fb15f42f152fb816a07da3dbc7bd0f6d4be63008686a5ef092c16a51538b92454a7c2c21517413a062e481f69ccf100c1c8842c9cc33e14733805300a23982733cf851d02013c7334f85808a011c0248f84a5eb06d48f4526188f24982979c61d21b94bc6021806ea54704440dc80392545447602e911ca5df18e412351b5a36a4aca406c05f25411fae01691b525b50b363178047241a092418583f9059a1fac40652ed8c5e184c3658656a5d700ec08652898a6e0d0c94452e98fea0ca2973c6010df90b26309802d0c5e010c3d0879f22f2447c10e823310b24834124830b07a20b1c164880b0fc20a82972c31f045d4b8e3ee84550f4a01c2970c619064a01bc3e882328da71b4c18b5229807248a296fc8430a814b7623091b0a5b7184c95952d98c5a118401692d78c264b3296ac40f0ee54b4e08a850c8be318042f886fca5a3184c31486b325564aca967c029008601c2966c86700e14b2e261854b8a9616ca964c865258f1e9403a528f8c524a3a427c82f109d4b1614b82eea58713442d952178c66485a960c63310ad489635b9224a57f18c495ec02923614aee2e39156a57311648c05195837a465295bc4030f8521864308446a56b012c06a52b3805e0a5c8cb52b18a6e112a06ac09101a94abe28b92ad90762142955d17910c6195a954c5010b654a9e02582c10c5e0bc2574c53b15d14a965748a7302ae2a6a951c529029504e609c83e70966444a260c80306a112ee25d85a309814a86169864722cd49ee088927b23d1142e28586d70235497e293925ea5370f1c154c2a90cce4a6a3d7c04d059e0b143d7428d851a182a94fc5b109b14a762fc86868cd719ac94dc095051d4a661f083dd0dfd4a5e203911aa52b103c1e352938b8e1d821abc357030949260279248a523170c296528f888e1ac4430528d86861c72945c5c5096d4a26124921b08910dc61d5837081ab0b0406a528787c2444a942cacf02ba2ba2941c63b24b1499e568815d15f9498602d88709b7f36f46df85b2a49f015c43c44e789ce4712907c04b24cd483631782469067191422944e79066139a8c5d21b244d460602688228fbf1f7c8e25169814a00928a1c5c903e545062e285e481ab035490682469047471431c82c10fbf208c3ef8246a1471634444c5c30bc921f620a911a90f306040c28877881a446a43ac64d08a521c631f845290df49bc2f0415f8c5e057a436c04b241d21a6307926090bf088c8b4485da286450242dc1c510d92166021926690af011c9114635886a18d242ac053249d206e39290a2843b08748c04187834e061a40ac753231512ae255918483d3074c0f4420383aa080a103c1d5040d1d7e3a6875e845f08741174233843a08ca0f5c1d303d507b60e981ec83cb074c0f241e783a6079a104c1d5041108160ea82048487087c1214449886a1122123c21f048d091610f82448edb1d3c3b6444b886a112a404c81b10111f3640d87cc8f8b206c3e2481190b620423d3c8150f4d1e5642c879490432164410482f90de20ba414c86f1051209e43a88268ff321d43fc480f90fa203a3c6c87d0f1919864448660909b222442648019112200241ac87110691ea643c87a8800f21dc003466190d219822f6c85f0bd9214e42e85ec8b3f215c2cf485190a2167a427c8530b3d2136426859e902321542cf480f909e167a1d4c80f0751203640883a88f1b20341d440078f1a001a3cac795000d49360eb924c859f0134167521f838a487a940c57d22c1482e032920aa44f014c913436f88760dba8e8c75723a108c630b8230a37310fc8dc51c580a64712219c753086544f6202913ca2e701948b9414183ae050208dc1db02351b663ab86d8851f089414747718eaa1dc23b9c7550ee51dd63aa877483e3075c0f841f383ae07ca0fcc1d703f108fe110823e8ecb1d4c3b247638ea61d8a3b0c7530ec1114e21d8452862f089c18b450d887e1432107c1d9041d08360ec820c8ed31d4c3b4525b8c92496a153c225054d46262079188819b1d54066515f80ce457a93fc5010abd49f60b18024a4f7035c0125279865a0f1a15cc4950b650ad615a83af057149de2d184daa4eb024406a527388ee10ec2a8836ea4e3198c343526f8b4613623efc8150fbd49b62d0855e90c3218432b526b8922135a41cc87d107144d689a84228493087c1245249843e18bc92442a78cce0a9a12ac06304460d9412a40738056068c03940e981d2009290bc21f242d49a62a088458b3e211443a8850a4cf18bc9115265812e16ca433c7a710ce195a931c8670f4d460e3519182a4c31afc32b520980ca482292fc5210b65497631f865ca4b710ec032855d08a5496630e865c8f5b21dc3d6467b8eba19ea923c1bf248d0bc610f82f08faf1f5c43b879f00dd495e22a865c9017222440583a8a4ab10242175223843e488a929c6cf0e2d494630d8076a49f0d1491352218386207e01a808e8a6b014c40f92268a6314c42d08534903f) (ReplayFast.packedGroup 6 0x384c49286ad007a00dc69a829b1a2a35a44348dcd058618cc02382ef2366091a434c25904ba37d470581a10c52256c964886892b70ee41df845508c2119c2348e011c0a381c8af88750c9a45cc2a8836a924b0ec41e182b703b60ee40ee899727ba08841148de5004a2494707829b27a2350c69882d70d5a0b0c4dd492587620f0c15b93dd03ba076c11080250bea08fc0eb83b903b2256c49293cf1b661f0c10b8990a79f0ec41e182b71bca265c9e753dd932e0ec41e182b71bca34fc70793cf83b607749e780251b8a267a9e7c9a31b8b1ab47094d3f9b8a4f3c69f4dc5852e0a6c6e24d579aae0b141608ddc9aaf16c42d385ad1a920b0c6ab53d383ba076427680f2932f37941d883c3056e0ee49e98e0f132e0b5469a829b13164f6e6e682c11a95265e70783b107860adc2d885a7099a12f426693db0536265a3c7c4550f1d4f6e2668d390d8a4f6c6978299132f4f644cb53db899a076c0ee8221004a4f64519499783b607744cb899900494f6670284a11a694f5e07e80f2a7a7076c0ee8223004a4f4c70753d58c5a46c29e9d3d105321b0c4d153d19a6a0a6c6dd825d1c161afc4d1498b83b607744c5898900494f3e14c8d2e902b17341f48814a79b027c0f553cb8c4214aa9e4c7590cd319a42d95351a29e00e49d8417b82ee05ec0124337866e4d429e3c43d096d4f1637586f10c154f0e206817d04214f062fd85ef0df94c6e0b6820e967f05b41084a9b881a05e410648f7a7822a6c98d88f7271a2cfa228c0dd08a213729e0c8f715362cfc2e4932f15ad4efe2a685b2a77713f42b78516a76317549d85319879a0b8c98c53818baa0fbc3b253798baa4e029a8c625047d093e1c9824f04f50b762ce851485b30b741db82d8953723dc9bc8a9b042e32aa98cc28705412a6e47b8a9b27764d449c69318a69b160c1a05319a76e17240eb934d07de453c9d893b30276455c3b281370c424c629a9c5c90bc94d469a993bf27664d429dfc8f7271a4eea9a9c4f326a54ef630f823ea7772e843c58b92a7731c0c9bd53b78b92449a9dac0b7229d4ece2e385e4a7630fbc88953af87de453c25a843299bb1e1c66e53a9816e07ca98fc6e10dca334a47bc8f7263e4ea29d6c409273d4d5e1859356a7571b9c19453a9a6062baa9d0c509023544ee202913aa68b11448ff531fa74223dc98f934526830f8c2e387650bc64e9c2c19340a63f4e8498f53a787c6399a9d2c4eb0bc14e8e1f19156a64317241f0911308124c8421653a1a60623da9cfc3dd072e10b29cec2e5050e19d404f82a0a73710242165399892a026a9cbc3d726161b9c3e2888527054e4e3b292e7a2ae3e1631092e70d1523de47b8a9b27263e1290cc5fb24314e562e48340a7271dfc1f081d70b92454c8898039271a2bbc3aa84090bca178c3b984af0b66497c2a69391822a4e3e36a850ca6871e1467052ff8b924bfc2f2493785260c9a47bcf850efe4de47c288f7042a24ec49b8ba509564d0a47dc3dd085923de47b88fb16a212ac3c28b4e9f0b4de49c78f8516994e3e575938d8b924cba9c5c78d10060d329c4c3dd1ccd4de69bc8beca70f4e0c44181eca5fb170c97e537992d61e145f7515587c210b25eec0b722a925be17c842e92d74de45ee896b12de12ac9b85385850e0b9415053838cee16f43af538187de455a98cc4af26314dfe24884b6a6fb0fbc09d537b89fa15b42a24b678c4201da54dca9b16ce4de63c58bec84a7094c8f64a9b96ce2a6c9b853778f0a2fb254dcb6717ba10241ef8a9b26eb0c0c2175373871e10a29b8cbf126df1dfc5f6536d85fe10c29b0c235061e0ce299ec43107be4cf25b3cb6726c232ae56b8cab195a4dae2e3932ea6d31dfc657534f8b8e0fb420791570ee61dd433f934ea6cf13dc2e285e0814f02c40535365846a0ce29b1c6410cb9029e0538024a6c3085c9a38fc726a51e6e3cd883ea6bf171c3b2535d8b860d029adc5c90bc54d662e48141222600e4055812d00494d5e1fd85d902ba1c1c104835126ab20143e553538f162baa9a8c78715d93f1e1f58fc6a69f190c0a7534d995a32ae3c28caaa697141408d53498f8a20fa9a3c78b17413f1e2e492fa96cf3f1c5b3830326630e6c2184fc79f8e2d9c1ef93310b8e1d94733932d0b062bbc9a0d18508121dcc3219176a6630f7c9a0925526624d163c28aeca6871e145d153419f8e4cfe670878519bd4cf68a785d5055a455a99dc23506754c461ef82f726214ce605a914ea66f113c3054fc796ce1dfc7e3533186062baa7e3d3311f8e4cd63bc8aec9f8f0f7c733830308620e5c7e3933389e6179a7e3c76b0b06161c0df871b0d221de47e34c978e0a325a7e3cc9b18ea3364669870502ba1b947e353318b8e2bac997c4f30bc94cb62e385e2a657160c2f153298b061782993c5c30b0e0d0297cc5f325f14c860e285e2a63b1de466e4d9b8dbe1b846374b6796ce366c1818a729b372d9c1ef8b4d24aa1dfc5a84b67831608545b38d9b26424c72991c403085d4c86991877f26422e82992c70506a14c7659f85c926394c8e1819255174a4c8605a91529b37086456b82ff03162d9c10c8ad726422baa692cd250326366a990d255263f1dfc577531d96ce2cfc97d8ad726372a6c10c8a7296cf0f7c1f58b3f96ce2cfc10d8217162d2cfe59f821517b922463a787090616))) (q (q (ReplayFast.packedGroup 6 0x34260148d3485df1e4405182ef09d2186c1e183b91a124d8c16b4d098f22028c17784e90c364f4c92e8d00937326e46028aa905ca2b7a602c2e305ce2aba4dccaa515760ba455a42ef83ba076c051861b0d16180c3028025004e26e43c88de507860ee4602845508f611cc6848d0b05760b5c12e82651bea34bc1778d129a5f371c6de8d218c6246c2689c07100ea01240d68e2285df1e8c3f882ef244a350a177c7a30fe20a5c17786b71c25342e0ee81d909e203ca684cc0508e61e44680c5b109bd30160518b1f8c361a2c2fc865c937337943c88d011a420f0c1dc89b904ba0b5c137825d1a160b0c68983b1077210ac35b841d189926e669089b91a120a5c1328d1307620ee421586b7163d26e668482971a420f0c1dc8d0b05ae0b0c35b8c048f23028c3c889b9136d3336700845f1c0d308601680291a5d26e630d80770c7613a432e49b7821e382a4adc03d066d1e4608787911c1522b61e183b90d4a133416a47918c76379405183b107860ac431181dd03b608841dc865d04de097411b8025099a13c416a88cb115a0b9c21588b886b711548c98e0a821f043c1ad879110c33454230865e8f2311c4087435b821e0d6c238c4711a29162608680f288e3119c702435b821e37941ad8d1508c234d47008e1309961acc6dd8d4b052e4b6c3f9895a86b7043c68a81dd03b608846f284611a6a384c70086b308760094265803d1ad200a470983c303ae0ee416d8d4b0122010c16289b916fe26dc11c8c3b023e048c3c887a100dd043e68a8d35005249044308d151bca1d0c2c4835b1a6a07740ed82210876009401e83c30772132c8b58c210f3e447c3d88e0708e233346aa804310b23774326887522e614dc0874ccd8d6631441628d4a821f35546b98d9710b2043c0c78ddd02c20d0c8b34c21805201d496780710316354402289251a8921862c4865f1a2a19e66ba8d3486b716246f28d1506b61acc6e28d2f1a8600b426493d51a6d0d6e2c48de51a2a1d0c33c92c906b6218471e8dc090c30ec41e182b103ae13242388d3f1742308404f84ed199919e669d8d2f0c2600b433c8d370c5a012443046798992350c314865724c636ca2c4cd351a2a4a0c2d885a703ba076c6e284b90146188c110843b004a162433186788b131d0c7038de51a2a371470286cb03ba076c110843b004a00f42d885a70972028c0eb8d691c2647ac31486570c2238548d992a10c4608e411b868b0c0217e437e85890afe114a950cb53162208dc04f8b20a367062c0c791b29b8b379468a87431aea0d6c6dd8dc51c790d6e32885b10b4e16b46df87eb25a2011c02180451c5237446a68d8d25420d6c14252cd9c024b266b38dbaa50700a4920d3d51c0138f63f592d1008638f426a8d50a40f180434751eb805221943d280750462062c8d9c9251b11371696d87eb25a21f5402180450f4a01d40c589251b2e13546a24db380ea01c40c58045124a34aa6bac02927a9359e02492d89a7f132c2388de507860ec41dc83bf05b62adc6ab864d22ce21d48b9855106d609641c782b115ae0b8c5554c278b62135a3d7c0910f5d30960248448982b076c0eb803d028d2dde0eb81d911ba238c10b88f4924b076c0ec8553030121ae0ed81dd0c0e47aa433c4b90d151eae0ed81dd248119ee2fc868e8cf308dc345460f8c3611ec32e4323a44e1f74410844a814737940518e0e846301140c7806e81470ec41e182b7124a028c68a8d350536075c01a8d691b5207840418a80814734d41188925004e028c191865f0cf2183c2668d528c1f012435f860f08c218b496646799c161afc30784610c5a219c967465f8992380225ec46709aa3892191c5b10b4e12f414d806b07620f0c15b93d9021a2ab2051c231124a009c19186170cbe028c02491b50213116c70240a38b62169c25e80a30c2e4acc3e9886b053601ac1d883c3056e19e408484d51c3e38bc36284a10cf519e69ec8aac8cbf0c8c118892509920ec4051861725661f3c88f829b07860adc7008e150092197c1328dcd0c72488c2668d4a8cbf169c1d88769045216c41df833b1bea0c8433c84bf1811028e30b92b30fa61eac14d80270cbe028c00291b508aa4a0a32fc0270c3a185c31d93d90cbe197258fc41d1835197e22a8473236a14b60248e00864708c431d829b124a009c1d883c3056e16c42d385ad0cbe36ec01e861f047209bc25f8323163e4f646fa8dcd1ad20684023806f0f3e447c8e58e1b0d9e1bf432e847b0a592c7e1d885a722ae075c5bb8c090b4e16b460a812b0246309458f85870a59305660483b9077e359c37c83790d9e0da460a43238b4e16c425f83b103ae16b43b48533064630245bb8c27184a1b9c0958d74864737d470a8d69064619e66068671181d197e12e8dba8463197c15d89250cf2384c1188d348fe745e43f742318d5a0a6c17787ef22f208c468a80371b7519e632f82bb124a009c33c8d3f1b76185c8cb87d30fe23714177467987860ee432f82d705b6249401e82bb004e076433c8e130d5a34d414d82ef0fe61e940378d690316063c0d08d891bea21a61ad92068cf301240028d351c261ab414d82ef0fde1ea40518e0109964f6232fc8691b7634d41d883c3056e21a4709865f1a7e1ab430b82310fa621ac33c93d909e62aba4ddc047242d265e0ee81d927ad256e16282ee90d3) (ReplayFast.packedGroup 6 0x11940038e390f3e0bbc1188d6e90cf018403280670082219c69e8d931aa637644d9892890cf0104033806500c2219c2d88d2b09b5219e6a78d8f1a723754533802901220b044334d2b802e383c331862300321914305806100ca019c02086cb1a5635246a28d290c5e00a4038879f0f4a447c43292030cae356c30886cf1ab134ae032806714ce1e7c88f920f1b99299e03a92cf14cd2a9e27484d8950734bc6e44a81855a12d40644a679a5a064c69549b5896a474a07dc0f501f6021a4cbca6714c90c7e0ed81dd063d264e02a929e932316c46ae808693171154038492980524b3c0488867800e1e7a2f5c3c30762075c0ee80c5019200ec159458983ae0774121c0c309da032a10fc1db03ba088c033802482b716c40eb85a7096e0322068c1db03ba1622003c21f0f5a447c123824301a217ac0ad80068fa7119c31792d6897b116c25e47a383261f5a215c4691c0d10a62b981571b21043e10a8da88147075c0ec889d1146085c45c4087814613ac04340d5885226e2051c0a3021e021c6f283c30762075c0ec80d5006e00d40418085056210ac03b8da90fa6265c3d18d431a520b145358a83042a2a523d1c1d703b2219c14b8a930f4629a2433c1d71b8e351c6b182c503c22a0a3e9cda901460ec41e1810f01aa00dc158842b00ee020c6f283b905ae098c21487d303ae07645548a93042e2a023d1c215150110ae051862107620f0c08780d5006e0ac42d387650d190d6e7008e0b08ba381a06ac1db03ba035418fc5f50bee009206ac0a3021e0f0c0ed83b103ba219c012860301aa09c41ad40d59a6a07740ed8867004a028c08780871bca0ec41dc80d500ee0c7c131825b08561f4c3d18990863f0f0c0eb83b905ae265c6ab89291316027c4da40d59a6a07740ed8867004a10ec08780871bca16c41e183b107720ac412d89931c0237343168053063e373426680d51a95264e21d8dd91c4a18e40298993099a03546a94993887616c41e183b9063d219e05183c307620884302835a863f0b5c4cb84de810f043c04382231aa2028c4c986630b62169c25c8de50786076c1d881dd04c6096c1588867063e00942fa868a863f40d46fd83b1077e00d40418d6d06720c7c5534d51821e021c1118de50786076c1d881d7077e077469a826704c6096c1588d510876009401a8083010a0ce43e98d69150229a40918aa69aa3382c3658d0b1c0236ec31692db0c264aaa685c4591c01264e69a8de5021e021c4c985b109ae096c11185b103b607740ec843b004a020c26d80f30576382c6dd8e131a161fcc96d4aab8876135a4c9c10f04ce021a433cd39052e40d23e9cdb31a691e8e210841d1b4d021e0878de507860ec41dc81dd03b2365c15889931556021c16b8c2701e610ec0ed81d703ba07643d18083004a2574493808911d208546e08d2c8f47219c4c54087932637947028d97010e1e8c3e94ae58b62169c2d68d37052e36fa555c993010e365c7028de515ca1e8c5558de495cb1f4c555cdcd0586384a3e9c5b10b4e16b426a8d371b7e38946d6829725b61b2c3e987f108420bca4c9cde527b6264a4d9cd53058237624c9cd3507720f0c16a83b11b2e0ac40eb89931312249c04f91991365264e6f28d3507720f0c16a80870762365c158810f03b607746a880251b66219e0418aa4810f219c22083b10786365c1588e05021e37942d885a71a6a309c3d184b9010e1164705408783ae264c043808315132b94544809f1555264e0ed81dd004a264c6e18297011622926e1cdc30d96022c463499383b223dc4c98dc1852e36823d1c0a307620f0c6cb82b10f45219e1d883c31b2e0ac405185b10b4e17d430188669b670a5c6dd4d979c0a043c6f281dd03b6088401b80251b2e232c36582711c15365e1368da90762075c1dc81d9085237d420d8969126a022410a8b769aa310ec7004589844200dc01244e587860ee40ee81d901e6135416b435b85621a2a11bc441184d043e11b835b1a36162470f80491a12379469c810f1c1616c426b84e5245e375412e8d51206913960878e0b0146115441a435b8146043c11b85891c16186c2d883c30762139424b8d151a12135c92882b106b609747008d75a45e3732272c4e51a2935ce1cc827a906b186c8c944e58146043c11b85891c16186c272845508b620d48c98e28906b16c48f744e59a6a043c11b85891c16028c2d883c30762169c2728229056212e47009251257e384a272c237021e162470580a30b620f0c1d885a70b5a13941588dbf257e371c3d1d19924a113960148de5021e16247058d7304ba374402380710f4620d436684e49ae700a402491af021e382c12e91c51b9935563d080709aa348e48da4589821e16247054d3f9c0e11947024589846e162423a89b78b4e177a2c4c589136e028a69dc8f71b5126de30d864d0cb91e4603891bb242d162621d89b7046e16c41e183b90b4e07740ec84b90f220b5c2c484da9a1738146dd86b925891f5e02387d7242d1e46051861b0786076c1d881dd0cc61a2c158822122d90bbe0ed81d7007a0cbc0e28144846f043c705823707861e441d882ef0562342c6804d2f9a6237746e887af1a91342e11081db03ba10ec8b6423787620f0c17782b10146186c6858455046e344e3d5865c9a170ec41e182ef05621e441dc81d91b5223dc685825d05ad)) (q (ReplayFast.packedGroup 6 0x34a0b0d22f0345034e6da92171b4502c62d886a501de1362039c61b24ad009e0138de480870aec0e840278086009c707800102c201cc2d881d909ae36a427788f680e71904666860f01a5009e00081610c82010c00480871c1e16c403982d309b2183c6668e0f0002058432085b10012021c03982d30086186c26c84b500ee02c425e829104ca00ec01c802705921e848bc8d691b764b946fa416182c237320d1cd211bb9058602180090002383c120804702c233340d18229017e355c164879f223e485c12386391c510b26013807084630ee43ba42298012021c331863b115a1a8c03941a3808605846668e0f0002186c03581a30906464a0e8c6390fbd05867078043000209040b08027245e38020d1c027008e01c43cf911f2336485c8e28e2882c300242d880d30c1e18ec084c0bf09bd034e0848e00817f0f0c1dc82d7010e07740ec8c2701f203ca021c009010e0004707863f02c2034c919863f007600e4013800f00120044707861b008501ce00780110c360ec42d386630d4a1eb434380bf0d11010e69f80471c1e35a46dd8e07008601cc3eb92e10f3e384c70a911f0cc6182c3678e1b0c6e215c26a8d4a82c3383c0008dcd246a099470387471be9047e08f8a6d024a2a1208fc12b024e2992069c63f0c3601be239865c8087068c8d98e06800f000422a863f2462383a000c06b1c1e0f0c0eb83b9000e000422a8de51c16118423384710856034c70081d10012009c01c803b10c235a46dd8e1309960b6c30986b31a96010c1628b7f236601bc3eb87a10f3e37348bc87b10c9a21d48af823322e614dc1a1811f02c236220e8c43b1c1e075c0ee821f136a032c6e680f905220abc3178d4b1b76215c016912104390106110803b00490006705800700d6383c000843b065e08a400080410882197c7024041800e000421d8041043e00e401d8de51c261acc1184041800e000411480411b9a0b3402380711bca355c19b40419c1e034c04e81d103ae0774004804100ce018406582af1b7601c467f8dcd0592352a19bc79f223e48346e642cd89ca03e470242298002001c19b8229007200ec1668de50d9614b426a823183b236ec6b486131c2618a432b886310ca45e43d2918d00ea08c46fa818b10d23622296c6cb007600e421d8e0f1b7635a46a58613008601c43d087a522f221941198657064a18ac3148e151c36384c33186cf0c4246fa166c007045200e4004833700020b340388075008e01140c58d651afa24940d18dd6859b001c114803b066e02746dd8dcd008e184c3d09179046608741e887a510ca1e7c88f81d125da1f4c9068cfd0d620a1c16482cc84530cdc000843b03b6077410f82290a5a01c43cf911f1bca36ec6e6822110b200940308d4a8a5b076c0ee8041008e00941108db88453000421d821f00d608a413f4337800210ec003806b1c1e0cbe013802d0056087c6dd8d690c460abc11f832f05050006003806b03b200046f28337004e00b430884e10a59184670781d703ba034c06582af1b750cde308833727aa383c0eb81dd1c3e12d44da80f90196353414882af008636f403887d104391846270806b03b214b62428d3a866f383c331803b0a5a0cdc70080d31b761b2c6b3452d807600242d885a70b5a0a44058852d22f208749ea8dbe8a5b355425ec1dd03b2012402380431ba2353416980f2866f00ec01c83370f4214b403843379c1e45e46b48dbb0c2608cc34583250c423852000c0071bca000492040d3896a3812000ce0f03ae077400080270056384c3598e01259a35a415783370196385425a8611251e3812014c2af0195001e043800701a6017c25e8929005234c46e892bf1bb900a604380d300be12f40038929005234243178087008201c43cf911f241a1e4416191b11bcd1e4631791b11c5100a604380411bde34f46ec8e3f00521e4233cc4611c0112f606984cd010e034c02f8007097a19e47128d3d1bb200a49174679800e034c25e8087008219e43ee87a51a1201c233cc00701a612f433c800701a612f47078663010e017402f8041002e00642d885a70b5a379c69b8dd11b1a1fac9018dbf1c62188c32188230c1512f625e8e3508c2387a411ce251a6e37446c68e1f0052119c038879f223e480c71887370d9e38ba069c00701a6380240ec663002e00643d7c3b10b4e1eb60a783b90ee5034e043804101a6118431687ad00c64af431684611a52207453347ad88c2021c02087ad005234cc69488231a611eb631692dc81a7021c0208def1a7a354c014886700e21e7c88f80d31b26018c6ec86358c72215a069ce0f1bde354c69e808710ce1ebc71f8663008200a4038879f0f5a466c04889b30c46001c00b801900d60ec42d381510c6a01a47208647237e2b9415d814f0cc616c4352868709b213a4386870b09da4a140694ae590ce010401480710f3e1eb493a49b3800e021c0208c21125201c43d09179136638946f38ae5043a36f24d9cc21000e24a49ea8e0a92533804433c4611c150bbe6a382cf1b8d001e043806b00ce09fc043806100ce01940358283000e13246f282ef1a96299c3cf911f1b9a21649608e3e85df34246a58e0b085637346c482ef10b235a43ee87a50461001e035808700ce0a0c03080650082379443380071aa6119c6a7400780d611c469e8d931bb226cc71a80290122) (ReplayFast.packedGroup 6 0x21d6019808e90db18f438c400b801603ca434c50d0b651f4e90c87d290cf20043dd47b184221ec488d486580ae0612431c64324321c62430c63b0d49217e17f87c290b30a1413e885780b2476a41ac25106d1208e2b7912c903b05541a846298b9e18a23f5c5db230d1c9620a87248fbf1c4c3bb47d7a26a07923e9c6430e411ec60b180ec8f5f44c40a747ad84720ce23d5c1bf04211e8e44180f881df05a493e40ed81da47c2075c23504f903a607780e881cb03ac0724793a6321e463f387c08ea31bdc19e472590be017c88d428d877a0ebc1e1828c81cb039401246d9825e0092369c2112266061234fc3110db1186638886188d0b444c34281f6851b44e414683c68d0b00e40634679846a09fa330c311078d197e2f985ef0e39195e21e8aaa8c63445c211462f80360612147c6d50c15026604c828e8c5710543bb4629828607e2311c69f0c151866386860a859f173c167435387ce0d4a308c15d0bb208122d6c3e72225164e01892e085bb164c16e415f809e057a2c4c40726e9001e30c8006849f01fc127452d8cf23452274c3d3262d13961f2933a86af045c1ab404b8096488a25ec7510cc111e61eb831e81f30f6c07c447782022a02238c065124910ae30d92f28853015c97a43a387b24e0a1aac3eb25f50d4e2e7888e865b42cc39287330e62429a09dc3e102750206311808080870cb4021421f8876087a19bc3e32575019e0338874865f101c59f431f8b7e4f32177c5bf226a4f3216dc5870bc50b4e0fb9351018d0b3e88981f7012604fa166c5b9024a0f6c0f442c9849647b211bc49109d6136a114c6490aae114a0f7c3eb26b107462e293a483471e4c10241618bb2055c102411381c2446a084c40b25ed03ee20a877281f317040f540d589d61792068c5d303ed02fe2048ad681631a14219408180760abc11f407386aa0e8c1a9406f807207bc91b92288087044c36940419e061cdc780402b83b6077402040298c424852003c3250465000600080071a29009e1cd827a800f383c013800700f603542d3808700de1782003c0d51c1e076c0ee802b010e01bc0038223004a10ec1338028800f00ac043800708aa076402191e109ca01ca021c00708aa383c06a802b010e01bc0ee8de503b6010c21d84791c16381401286cb118d00ae0408007804e16b4015808700b6015c2b080070162379c6c08ded06b62ba2058c0270056021c1dc80590786015416a80b1000e016c2d680570ac207641ad80bf00fe4a9205fcd7d05823512058c05b0b5a015c2b081d9156e2ae454a807f085229aa003c02b010e383c41a805b000d010e05f8de48057383c06a806f004e26da014c02706b637940588e0a804f009c21d802b01aa016c23b821f063e1eac06880430cba00a2048c0b90d0d010e2d3932e8053023c0e3827c804f000468a80270052076406a8043012203e447b8da501f603e404385b109b2038c05840fb83b216c40ee84d901f603ca07ccd0b1c0902464c9804381aa009c707806f010e03e46f2805700b202446e88d371b5a3634317804281f301546a5409180ae01646d4862d1a6a37346c48043812207f44364027804e382a014c0270b621154015847d01aa00a46f78e2501f2010c6ec84d90b6203ec0d184d6808703e40ee81d900a646046a980fb008603ca07cc05900aa37648c08d5281ab002401980868053264422a85b1005237948d480b0817f38046e691811a9502c60ee81db0162009470286cb119502c60ec8223253e4784039c2bb1c02373402981d0805316c407a84d8804f000401384811a29009e707861b26c6383c41a800107860ee416b8027005200ac02a8d5700e602c403d83c307622a9413882b081630ec41dc829100f609e406a40739c1e00a4004802b184e01be07f89b48057000468a40298002021c01480331a2900a6707861b1a25009e2d88d0f0212001e2d8805509bd0006707802b0002001c3208072800f383c000802b08aa20d40038c271c1e009c0038de50052340405f805d00dd01c66c781931b5d001e003802a80df37346d48e130f463622015ce0f0002186c038802b0c7e01ba038c071005700ac70040718002169c0ec8da911ee11d42f0402b80e23424038802d1b76383c000802700e200a401580490882379430d806b03b60ee40ee81d904420abc11f825d04de35a46e68df50c7246048de8d4b1b1201746d487c3004a23dc0d3848303722dda014c02d03ae07746848dbb096a00a2038c049004e383c0588161045226d407c80710f3e466c6a582cf1c2508a611b81618162110470780010c36198c0b086870d1212d405c91ff1aea068e0ee81d905a6017c0794161804e02c47078161009201c43d09179236217a49d98e0f03b216242788291055e23dc8cb8da082c3075c0ee80c50d0a030a069c019238d02c62208e0f0002021c00c801701a60584331863b0346017c11482c9115a02c2164c6630f5d08a670780010882034c0b081a30c36198c34384cd2331068e043861b0c76198c2d883c30772068c16a86a509b213a440e8686834716c412e91c1154e49420b0c04900e21e7c8cd911f1bca00040b081a3236217a43188d43236a09741774161810e017c0b040d39c1e000441a81d911ee0124038879f223e379430d80d326c6068e2208a831aae4bba069c04900e21e7c88f808700be)))) (q (q (ReplayFast.packedGroup 6 0x117470451fd8eaa1c6a8fac7191bc147c613691ef04e238328f7c7451bed47ae1f18764a3c30a648cb51dd9dbe11747704ecf85323b3a3f9d19705e71fcc17951dba3b62c0c33b8af0a3b719d43398af28c8f18ec323827e80a3014429f844a858f0fdc1e5830b08460b1c40b51d5824a340454251d1842223da8e3c155230e0ddc68451c5877e0ee41b351c380aa023a8e0c639238546fe84f841f202d425e84b875d212946f61d583ad24b6019c1b351bb985a19dc67251b596a62c8404f8b109a7f005469f51b387ba43ac2164d0f8b86343a8d8c991245608128d7c4ef0bc146a61e981e8a33b4194230905e9573176455c514b8432452a70dc3fb1c3546661f091e4800f00c4003458987be162215bc3c3000219b41d882b6a31b00b481a51738b8e4e4a8b6c05d24f50bbe1eb82eea2d703840854147828e032a3d6c4950f59051e00d8146a2a3136c24a80caa29b004c00480caa2970fdc0b0406380c647a2896c06508a544ae009800901854486326860aa22f3f64750476987d21da2875c3b507560cea870c01b001a031a816c221205942ce2ea87688c5316bc26b452587ce18a2188c3110a490bc616182f0a14f02740f5c3cf03d53f667ec90cca05b08941594fd988c242da39ec73d1fcd0b4e2ea914f01260b4a319c61d0c3e0cea178c63305e13f3e3838fbe9e0704940d74ed7880610148af430f861e3b5a778c5f3240d3b5e1e0831110d13ace12a855e847308e401f47ad8f5a032a059c0b300493906186840f06cd38a62fb86050d1d19ee2f7867a8ddb1bd419d45258dda474228fc5250a3d18ae315841524b6084236cc3991c5209ec11080390db138fe87090eb08c23aca71ec755061a4a5271cc65f0ffd38d622985fb0a1938c63e3918681d70e6407542c5858a0b047ec4e2f8bf617bc37b4d73846a35ca068c0b701a138a61cc81cf050648240e44e259dae0a748164bf788a6135a5f5cbeb0aee2fda67ec5a909bd1d4667e875094df0df45374e2386fe2b32317c0130c5d387e30385fd0e3904161808089020a133408642c787fe07541634e1b8bb205741044e15881a044a709c0e110f90c7e04f8675063d37ee2048dfa9c030ffc0b04dfb87be4dd26fac09f184d2d9e9c08b6726f11d9e2e687670ec936063728d809bdf20741858dad100537b62ba81571a1205826d7c3fd1b5d0d362038112858f1f1c400880b04060b1c1a64de7861636b26eec1d71bb937961f093729bbb17543d74db387f636ca6ecc40911f5375e20487729afb189437c40d39afa034c305400b80aa002c0474d15882a075c3aa83ef227234526eac0bb026e07c21b0c35d0739045e1b081169ba3006c00a80f2851f44c414785b281a7034c00f80f29b9b13248c2431784fa09ec046865c822f045c36b83169b930c2c6a5c3fb1a95371e1cd842c9b8b0f4c2dd93089b870e6c9b641f38ba604dc0f94891850e224247dc39511f5370620382109a570ff46954dbf852a0c9a0f9c0bd03e536f615683069b77452c6d142bd857a0d320b4c0ed02d200926dcc649233936d627e85129b5f36bc3f54db38f96201440e4daf8f962014382881c9b5b0a1c1e8878c9b4f0f848ee481d86160ddc40e4da588fa48826d1c3d50ebd3686249868a9b2f0ddc1944d93a7624d440a5431d88060e3c216429f8fc61e3418e829e9b2345343318d669b1f0fb41e34d8d823216ca6c4c6af1fcd36061e98d491aa135f600e801701e52a0620a875503b244e4540915686a30ddc1a84a818cfe2a026b2c4091ac935d61fc930c9adf0f7c17f92549adb454427440b187da02c2695c5d71a5535260958d489ad30f7c17f9322818b00cc0624d678bde1a926b2c3df085d0b4606682d110f925be202896e8fbf103c3ef4d638256357637283288f2318fc305431fa70a1e4418f4d019a021efa6adc2d1060d35661c7843091230fe434a85d71121355e17c84309aab187c15a4d5382564eaa6a8c3d30b7604ac0f44d4f806a0512308c3fb0c2135362f786f89a9705742ec835126aa08126a4d15106512ade2e083db156e03e2311c6990c45351e1e682a09a8b199426f4d439d121b1c7454d3f8012051a69ec0130012031a69dc01f0022030a69cc5db0802081269bc3dd1a6b0e242164d3387e6108a698c61f0c3a0cfa697c6010bf21c72696c64b0e3934ae384876c8d371a6c350860a82f317e4344417582f205d40124d2981924e62330c7570cc11eb601c87ac9a4310243e14d158baa075c9bc8a810cc60332689c6cf228a1bda687c5010a65342e28485b29a131f2c680c7b9035d33fe26d84dd09264cda67ec3390c4a0cf2666c59d0a25309e1ec82a123fa1d7a494c5d90ade24a2610c5bd0ce21d7a02cc27d050a01648b34b77a3c200248fa4ae98b7604942bc851c95cb192438c4ab98e0e13f42b6815d0a892ade3e288ac8eef18ec3bb49b38e0e13f40d1c5d903451ede34b89b283671edc0d94a858b762a12555d1e100124752553d3b106664e020b4c169041d2a962dd83cf150b04940f44a8380aa016416a425382de094a540c75301f6033432187ae94db0e549b64a67824a4eea4dbc0110046051a4dac7750ee61a5c30c49b38d3a4f124c9c3b5085926461ed912a925313f40d14925861a0d9a456c8850ebd223e108805d2235220e7e78ef105963faa3bbc63d0eed) (q (ReplayFast.packedGroup 6 0x163128f7c8007006400884551042000c06380a105da11741ad8139011e040c07e80ff252e1e4480190651df23b8c218826d04c640e4824829705820014175413986b6208409c8277047e10c209cc00306b60e6c3a3813886b7031c00185e30b8615dc50042ed8f22000c21d87432171096e20291aa8143000c05080c7104209e413b8ae51042022421d825b104209e48468277018e000c7fe81ab086223d212dc00308ae208413c8747211d08fe13c8820843b087420f842120a908767f8841d1fbd031e0018821018e09cc13c843b043a117482f84211ff9087683284212005057e44e82171145031e0018821018e04e413b905508423fc209cc13908ba424a09cc43b2119031e20e841f018e04e421d8ffc8273117480140c784ee3f7a050c43b014242e423190b48143117422b90c2809b0a5c55b400393ea000c3c888a880071e4435389f5104211542fa843b0032004400f80a1011e43343168ef700060a44026903704d2096c11f9063208e4ad48ee80c7027234ea026c003052212c486690cf0142309421d835b002210f421f801f053a477406384b30b65000e4fa86a7219a3bdc02684b1219e18b4008845500322084050808f05da40dc001821d0f9e466c22589f5104214dc39090d50a7e3ea40dd87332121000e77b800300623d440da81c11f52083c800909103fa057c4be90470d7e097c83142ed93ea18b4008845500322084047826d04d2096c8489063208e1afc160804b13461f6407587f105da275a390c721208e098c62347218f9e447c2fe8607251a489a050c4b113ea208407f810313d643344fa88210876477486780a105361afc15a89a28d4f1a9c39084cd21f91c8635384b121f61aa441080fd11951a9e41080fd0962433c26690d10d4e232a176c38305d912c63f684b10e41311e3a29090984b10ec9018e3a95cb10c445c49f5887642da4f5c8a90206418a460c2971dcd22a686084592199208621d88210f2221b67ec845f08d242e242ac45d1d45208621d84550bfa17d474e8ea108ba197475147ed8c0617d43f647ef9196234433988a8896b12d415680c68fdb178c2e386868fbb055c78447db8dbe409a24cc49910991ece2e293c68f5310ec7fe845920051e4622a85fd0bea197239fc30d07ca4d92390ce091c0e44c2327c43b087a193a38fc7bf10761452327c0e109b117a62509004848f1d5489842458bde17e434540a184b609a4823906301423b8407a80ff1dee4ae486040a184d2418c12d90470c5a028422c90c101fa4ad477b40a184b6411c13490630116460477b900101c223da027c1bb10c900be8ce8e86800b0a5c01787ef0fda1ea48bc911f256617a41238245000a013c1a180a11f5607848b28f528c4b18947bc853d2025189629d85391f05144678f85112011111e30b91e08693198c6b38686868b171c8f5425d8b4a179212cc8d10ce223020d6c3451a2d01460d6805104b209741108e031bee383422386250691111e3ac8757087644821a4c73f1c3106b61a4805104ba383402882591bee1cdc70c8447031606b40d081971c1235ac6c5852922e1111e230862d009246b4223464b8eae1d5432587168c4f020408643318eae1d54572405180a20cc431387371c310cc63ab8753066235f2313c05104de38322d5c3430e3d01468f78e0d1bee014431e872f1c390146110861f0b56189c6fb805123e2193c701471fa3164702327c7570eaa373c31c872f1c3a1c5c38c85370aaa0d0c906922724363092313d1ef1bee01448f882211a3e09ac30f85ab1a32189c686863900a634441e283bb0eaa0f0431e863b06d2349c16b8d2323960d1c16187dd1882208495846278b56346468687570eaa1cbc6938627241a155438b46278c72014c3ab87550e2e4a2438c45ab8eb21d5c21d8790889303dc38f4249822206e40c24075887636e2028cdf70e5e014413583c107760d9c03a82490c923872124c43b0eb21d5c3aa82210c1618947068e470e4215443ab87550b561c642b1407580a209ac1e083bb06ce47c403a82491c1a0d241a2c4611c0509263ab875504921c64693424988920d1412444498eae1d5438c8d9e868b0d140cb844910aa492471344498eae1d543ed87dd0f661e9490985370e423872124c7570eaa47d203ad1f11cc2014413583c107760d9c3aa86270492376c6868d7f1ba6378423080750f3e466c921844880eb065c2308074849347c4028826b0492190c7218d271b3e38cc2309249032e4b1c3ee4249a3e23984028826b07820eec1b3864f04920d146c542498c4e09ac12487dd104247f429b8e0308920d242308e0c869347c468b405187820eec1b391f1078a1d4c3aa85ab050621b44f586270c7618fc16b856700a237fc6f08df31b3e39141a282c3188a1de462340519cc20eec1e0836713ea01441e283bb05ae1d546f48dd31c560d1c1618c4080a30f141dd82d70eaa01446bf8ddf069214fc6208ca50d2a328a028c75523960d1c3ee882100a2366462082c31b0931066208703188d27d61e283bb05ae0f041b38de31b96361c6fc8dfd069614fc90349eb84420f041dd836723e20a0c30f886d0eb21d5c30585ab0876159c1e083bb06ce373c70e875513d60d1c1a58d8693d727d438189eaa41b382468b845f1c0521b63ab875510d9391e39f8e46a40f0b0c62052039c06) (ReplayFast.packedGroup 6 0xc67f461980061ec2305c003136903a600180e881db000c07640e580060392146c0030519181e0018618859f000c16741ef800607ba0bdc00302f504c600181308c07000c9e2413f800604fa053c003014d17f6001934e8beb000c8b644ab800612aa0a7c003029d14b6001860a804b000c0124449855a1122295c52b0a5a30243388c0c8a5b19dc3398c7a8a5731f46078675190903060608e36897f098c16a43238c72014c19144b9806a015c0da808e88fb4c7c6cd8c74887f045489983ab222510f6280857d0a55079e09281e6848f0f6c04f9386847f0ef41d783388167000c05480b2818f000c05791688147028c7ba8e71031e3c72051cf0b1c9e0634731402b800600ac04340a1801a4812011c72921e9004629f900e8007004411f8003087e008c3c58a5c80471e0400140118142008c2c180c70879000e0118011018e091c4fc80030b0610f400880a3142d0bae41d882c848f008c2c580a0814700443bf8a0a8047028425c80230bba091a011c47d04ba0bac00880a3004644c225cc2eb087e235c3bf82eb119511f623e85c70ea636a48984247847e031c1188246887f031c11887ee85d7004421f82eb13f21e2c51142eb814217f421f85f50cba0bac6d589991b52177489842eb802211f417587330c5911f6008864f14161e1c52b443f818e13e432b443d8eea1dc42078e1e8877103c3ba42c5819e0b121e0c7ab23c90b161628882816b02d41584357823a07a2164c3d7150906b6200816081e70d5c1e340c180a240d414c8dea803f0f141644011818e028421d843d003e0042011c0c7087a10ec050801f8bba135a00cc45908ce3a72008c0c70cae030419b866d068a0f8c1758753003e02842fa860722620ee421692451b52028401180190022162c2c084f908fa06040798d0311b9004600082750032004447b81ad0206071c04741ad887614b470540f3912e085445140c1818e461411f401f8c0617d400f873301821a1a00fc3e112de0cdc99783e12226075c05080c70876006421e801f0cae137c27584ef226203cc21f92212332369c13a81ac85db103410842dd876610ba12cc6df1dd1090e27e812505ba21320afc6312295031e12c80c709c2057c050802300320bb41e082430972253449f84e31276162c2c086a703023dda121c7b32766090a25cc3c102be096406380a1097225a427093b304861b04366864f060a3fa225cc5fd0bea12e4511865d0f5112e64be82ed004600642c585850b0226dc4878a410302292c09287dc8783057c20a811305d60f0212cc0c709c2057c05093b304b2105408983c18782232a12cc4e12766090c1768259048e170c25c84bf104213849d987f10f0a260a3f8c2ed0c5a13843d993b30bea0044303801f042a245447f8897120a19c46fd86df0196239c04f86f71dd112fe4a6897d042a243a25cc4e104b2091c2e193b304861ecc17686070b1623dc25c8409275a1dcc3f883df097e253452b89a3146629049cb89d6897f138c3c28a36897312e4271893f12ea085c4fe44b9929a282c10b897c84b3169c2f242438c0617d433686870b8a12e40008246818f057c0508259123e1d541768947048617142ee80c72189090e008801f097e090c2f249478b8e1fbc1d89156923f096430185f511a31a2434588b989d64eca410c78512a512fe30185f50d1210f489884bf1c1e031e0638a57135219d451b47218b864cba12cc15f05da0962258d3810a524ec212cc2590962057c2798dfb2766193a316c62d0e42247a12cc4b102be02846b782588fe3160c733921c84b3180c2fa88d101461fbc12385c50bba1a1c4a3841501f608443f88821117209648df48d18f1623443c28a1291a336a43f7c5c7048d193e3c2878b142512c60af84b109e6232a258c94d0962193c46544b1928e25f47ff82171bf6282a0afc5fd0c061a940af84b10fde038c46547ef887610f426c44b18bfa180c352815f087610f425880e309b112c63bf88d6847f12c411f877f14c512c652e877914ad0f063c288d085930144159415f8bfa180c35280a10bea13cc27785dd09d603c40af875322620ec4258915705ea01da0afc5dd0bfa17d421d843f0fde44c40af865d0359057e1d983c10bfa00640088607011e071c0e181bd0b0644ec88982c90e2e36ac0af8a1713c61c1470e47ef9b52180c2fa86871c1e028c98887ee835b06b4706431f87ae0c7a12dc2f704b526663d48ffe92d313844a3c43b003210f400f91a109ad24d62308e9e83672a1409281b28fe303ec0b587f091eb048c0d748e38b761b9489748bd9aa24d2428b47918f22424a454c305113b0e54218433d87ba0cf2410c02300320d7491e47f18bfa181c38e87190fdb105459f47d98ba64ea2080c10104391e46749846121191d2618583790e0e352a399c75303ae1754898433d861a0e2419e47218c5a25a410d88e28d4f23744a38157123d12e630185f5087a12dc25c82ad0d1118b631688f5042a24d2316c219042e2372259c4ef0bcd10fe50d8a230c0617d451386870ce2383c123877b14550bae2e38753087a10fc17544b1803200448e98086883f171c2f0435ba30a13342f342ed83ae172412340c181821a22175c1d90b6508fe3c2877914b904e685891090e92440a063c0c7146619dc4d140c78ce219cc4cc40a18bce000c27784f31179))) (q (q (ReplayFast.packedGroup 6 0x200c3bf8705103a242a07ec0fd01ff1b6c1a240fd8db6007420284030812101c1f889f901f203f471481e314be27644bf89ef137a1d3c18581d51b5a200c4ba80ff1499078e20486e10ef2277207fc5cb087903f63048409080617fc38c8a3701fe19cc07e40ff8efe297a07ed0df0dc2277438289c0809b16148d7401d85ba003c1128017044e007402683e314020f1c00080870cda10cc065404d8bee1824026825908620b5407f83dd07c24cc437c831b0832003c110801d01fa0a4c06180f504f2088c4eb81e313fa048c511894883c726dc7a140fd863627d407c875d044227644a781230b86078c10a88cd12fe4a5c07e85e481ff0964026866d001e089400b8227003a0f1c2d381d70b62021c52080cb01fe12da30bced903c23d0a18dc00f004207040a242d593c6267a149c293053a0a6c81742939da60a6476c4259809a10bc21883e107ba17dc00780210c12009c1c791cd0df210641108259052627ac16a8fed05323f3216ac22106360b5473f431b85323a4416ac19b13ad0a4e7978f431cb6185c3618299005a1fca12cc017004208844fc89f50eba27644a786e50246290c0f1821512fe4bf40c28dc083c73c6c14c8f1681f326d437089a8809b000489c80f9004e01341f083dd0c0a17dc00780210c12051437c81e31256226446c8a4b0e661a3c7b7819b1d7d078e1ee802107c2003c0a2804d08620dcc1e48017071e078c12c829305aa24444fa88ef0b821d7c185887b10fe20043fc8d5312024bf40c289071b8225d446f42d594ae048c2fb86090df2003c00e8f6f1e7e28cc399829705a909662fb86090df2008400781450c0a005c00e88af13b22634475821512be370439981850d1e032c4e48d0f013e09644e541e38042003c0a286050bee088400e831b03c622bc4c687330d1e032c4e4809f1da10c6e11085f70c121be430289f50635078e2fb86090df208840918f2f1e5a28cc3998e2881f310c413c800122720f741f0804d086203e41b98419001e0084044838f239a078c49588eb042a0d344af41e38bee182437c800122720f2430282210526078c3d189f514961ccc091868f1e591e8e30285f704420c6e3449040852724844d289eb131e170418586e11b75078e30285f7001e00740f1832505260a5c399868f05ab032c76142938e6e3cf20f1c5f70c121be40009139079218140f18689210d078e2fb86090df2088c1128293052e1e8c07a82d5136e0c6c47288d9122223bc47481d303c61d341fc8813115926de7b58f331dda1b2495348e58246249c17289488f4718142fb86891dd103e62fb800f00421824110801d0186226445788a50736473444986f91466048c7628f2f052e3d0a026c7a307c210c4531806b07c20f741e484190bee003c010860904420dcc13c839b071e473437c88e5115e27644c688eb1382022c4e2857b0366272c02689b701f21efc3dc81b102b21cdc4e7857d203901367f6804d1f9923962fb86090df208844728a5d1fda3cac7e68123052e2adc4884a5d8446088451989f502463c6c78c8f171e4e0a5c3648ec1254e03d477548e593d63cac39b8f268f470f841ee8223001e008411087a3131a248413d8027239a297447247a387c20f741e48223001e0084110827b004e0e3c8e68a63136e1e8a531c94f0f0a25223d1caad0f46298a556c91114ba27624dbc6050bee08844db4a638b8217fc304875f13ea29743bc86df13ba272c6eb92fd0e39297630285f702461a2479449b78d1226da013c2230442009a52bc6050bee1a22525c6e1129d29060078017003a075c0618086946f274c3708a529467233437088ae9457101c1f19138944f289c47540d58b8a0352513c12b11b106a60ce8e48830f061c0cf81a90356393a0c3c1871d2e067472b4187830e066c7a4494182462502511c94f0ce6248250dc70906a1285e09281271255235e2ec815711ad284e27d851494170b0c3b64a0183ae1d4c1f7913893fb276433989d293f3263437089a493eb23ac370891093d7263447281231241278e3c289a493af242c3398910936f26dc7e582971fd126de14e829b1f9126d64ec86e5148526ce1d5836693531b7c4e5435186160d424d1c70f0ee126664cc90a50e4e42c24ccc7290e6a440a4c1c05d00ca49ba4bed1db155a2abc3388ab090ab215474e42a79a022642079c407111e370494b81d90ea60f8c19b915b085a0a9c079497582ba0de438383fb224925a62b689b29277004c004893a92a71d342dc880e929b104488d494781c2083a49fd38d15a112a62db84a8927703bc06d820e8fff18743ff4929880a0be43e1491f89c21792482c3e10b923a044829112922b1b9428b470b8e1e1c2c296490f90ca00348ca49059b821f7494b48ff90fa239e26680cc91bb15e41c391d491af08641fb88cb9a12081245ec3e90ec9228e2e387730f521dd2441c5bb1105225e27c85e6910704ac45e482182ae24a23f8c69d0d2e14b23f7c63d0dae14b23eec0930072000a3dbd11b075607da3d9c05501ea48823d8c5c707de444c74093512236084404980028f53190c8ab8663029d1d9e33186450a591cce2e284f70bc91b660b2816f01651a9e38e8e3d0e2d000e001911c8d37000c36c465780061d9a0bac00302e905a6001816881df000c077464f80061a6a311c0030c4518c600187b68c5b) (ReplayFast.packedGroup 6 0x10e421b874d0dbe4c4c42847a9887210d40ab85428a3b10e421a89091206176428e88430a822ae4380870311e24b5448c451d83aa10e421b8953122614742db85bb11fa236c9da88948a3b10dc21c89531226171c41c85130db61b9445e88ec8a3314642c8851c8ecf13a443383508e1710dc21c880e8db313ac8ff46638b22163c38185408caf19f4013464f86fa0dfc1bc8b2e8c630184438462da1d624922f4c5e91d8d188e09680c68c3305d410840038922174c076843f07760ecc1088003222510fe0eb843f0b650b4e1f782d285bf0ed416f460ba6724ed412293788c1313ac93546078c0e1824587812b169118260918127173d181e5c18b31024a31ba302c6631a89180e3108665004d003e00788988bff003c3ee45fd801e24ea2fbc00f0db117d600787668a5b003c3f844ab801e1c2a219c00f0f510d8e00788a285e7003c48240c7801e031a059c00f0165000e0078002851f003c14742cf801e195a14bc00f115901d6007807482eb003c0ba4169801e05a2077c00f01dd0966007864e844b003c3114223801e18c2110c00f0c59081e007861883df003c30540e9801e03a2076c00f01d9039600780e483c7003c303417f801e1eba0bdc00f059d053e007817a8263003c098413f801e180a087c00f027d029e00780a681fb003c2fe40f9801e07ba069c00f0be902d600784aa8123003c0a74027801e14b2012c00f004900861b18764803b0a5c1794017a4be1632007c00f0866202c08785f70c120074442843312160e6c1c783950df2369c9888027002e00840bf86090bee043c1128221003a02d430285ff01a61be44428223115628cc12c80f9012224443bc89168123234c0aa809081f33bbc1608f8881231de44bf4027804e27c2007c43301fa043c2fb800f0042182404888b5121e0e6c1ca8207028a1be407c85850a6103e62fb86090df2003c010814503c603e47ab490f81fa024445a890b821e10c2048c80b021e00741ef809081fb10cc07e490787d21bf2480c3e701a123be10c9186821f10cc087830510151e4e04f879308f117a62f48ffe910b075c1f08884919b104c3ba48c78b1646ba087c8c7021e1e1446648eb8b021782474c1bd121d239626582d891c74ec49c085292659237e1f790b291b3187430d876091630e4438d4185801a00240c2434787f60d1a0f3c5bb03cd091e2df82468fdf04ac471404d8b860132113c2270fdd1ec650087b0915f086c552443d8b8610f2146c3b70519223e49f8b90803f0ecc00f429f87a20a7a369c88f0da51ebe3a987ae915b1d4c6ee48a587c645ca448c3d111210c3e1df830e913f100c6f2481d87f6207244ec3ed1501182e207860a851b0f1414648998e161dca449c31302ca47b2443c5832665221611282270eaa10241e3487b8ea6363a409c413078d02d61f580b4812318142fb822504420ac4048902c9017202c07e8785141d202e07e8a068fe713e43d1c58b0bcd1a96182842e8d1f138c7ff4433a6d6043e463810f0f1622d2087c433113e0f8c3478899118e1d4c3bf88d326821024449810f22711a3e4638a010d1e10243bf88d28d1f22d43c588c68b9719b49bc45b18b52133c2af459b8b0246ba199c333073912de2c1932902da4c6c2658564886707643a98a2a87e30f9419c43d589fa220a1bbc5810bcd0d3e1718422868f05744b4431b82a2150a16ec2e305dd0b562ba88d6852715e48ea42078bfe17dc111800f002e0884047865d04fd078e0f18a271201078e50b8941139503f63c5878714a5007644e801c804f1de41a289ee803b00742018027081203f44f84027804e03f63bc81e2804f081c0ea81e30e9a03f400e840508120fc44ee89ab137e0f54185828706f2204c1d488d3110a1fe401383a30652245c51c812317ba255212cc5ff0bee182438c86f92116088c821801700420d2c1a38f9520ba0e6c0bf420783c61d6c07e801d080a100c204840707e225644af898512c625741038963130a17fc2fb86090e321be4382908a840f0c2c14383d9113e009c46f8377040e1c14149420787b21fd443d83290746048c4b88bdd1235078e07e801d080a100c204840707e2005c01081e312b225fc4af898512c62574143830b07a209640bf88df06ee081c38282930fea0ca408e81232762246a149c74f110e2004405834f0b36282a103c4070806258c1bb8409130a1d3c18583f10bfe182438c87051be23fbc7cb880b031a4ba20f1c01d0812078c52f8207004e234a103c01d081210144df89ab050e27741e880fd040e0b9452c42078812100c4f8891706ee05540108017080e05fc18581d507e2360c40587f51ee60ca410a811d276225520f1c0fd003a101412c81e31312081c4de41e384b2078c00e840307e222c43a781d5115e229444987051bdd09662ff85f7044608841cd831683c703f400e840503c626244de8027040f100c20289af135a0c2c1f888e902aa0ddc10388032649081e2018405135e0ddc18583d10fee0ca408e81232762249a0f1c74f03aa007420183f104b2078a013c089004d078e00e83f10bb6078c3e48207080a102430285ff04461a9416241e383c61d3c0ea801d08060fc412cc29326d60962149d36b13b109664d28de713dd078e0f1877f13a5078e00e840307e218142fb930303c627bc4778337042a24bc5ee868a83c7)) (q (ReplayFast.packedGroup 6 0x2c445349ab92fe263c21a8dc12786154c2aa88b31bae235438290be934b263c39989a513530d344b949a5910a25fc2be8733145a16ec2b484390b0623f40928515107e1f1410a82cd26d628d2442c9a513522214399893c910b221427093529353269444284e1228222fa4d2c88509c24d4c44283d91272138c4a5488592fe15f42b483d9110a26a44a1893912b2269441e88291176252a4d4c98f12fe15f42b48439086e17248a99287013a04749c688c3125716dc25282eb0a2922ee21a892a910b221441e88291352172445d932f117d22ee4c7897f0ad20f6421a8bdd117611ac32a88c8910b22144d4c93d0e66226a442c98f12fe15f44428a2d17ba230a442c98f0b924a1c08e897f0ad210e428a85190b721b6c1a2888514692696433895092b316dc4c7897f0ad210e421b8337068a19b436d895892a7254c51048678872219a4d0ca110f0a28224c7c101131e259c4bf858311e615f44ff8569134228444d48215134926a608084390b721b7c289883f0f8a0b344d2c8b7271a24ca4d0c101133f4dac45b498f820225fc4c78555131203ec50a4989820226224c7c101128e22da4c6c2ab0aaa03ea4c4c77f1411213e21c84370b7a213a4c2c7c508f125fe4c2897f266604044828785119d26163bf897fa6662322427c671109d258e0e981d5113624cc1a6891c924710e421a892282030354080878b14611dde3bb865c8c5721f426a862a92ab4ebc9d9493b81ae043c3ec41018f160404996896282031e043c5810114b520c638092d483ff1c2c96f410183fe4ecc270810083ff1e2c4b1410192761e2c4a585bf020229242b48439086a10dc4aa89ed01fa4b544d08701013e1294415883110821f142a3854103d605440ff82ab12f525563c583d91276252c2df8101149225544868587147e239c4bd8971842e0d1a4aaca490e0e0fcc0c5821b02b21d9c2c6881513a924ee49d8587020215a43c5890d149225544bd84150f62258a49dc5c902021e2c24b83d90b1a4edc4b188c907de4e047e392e6820304043c588c8820315f42c187810ad21e2c20c8a5b12c624ec8c485c707de4e0488981f7066604049d9493b9276252a4b4c5db109924863b583431241258e3c38a5492bf4ab428a493b921a24ec51f495d887210dc2db856b12b3128c175851292ab17643d485d12295239e473887c92a7138c45d4949825a05a2473c8e7276524ae32a846a922f0ee41d883628967104c1b143d989661e2c1ec44b38966245c709892a896712cc4bd491787b2252448b878714c1253e0e9880e9293171c49584f90bc924ae277892a928317241f581410bfe444a495c5e707b215a42c2858b128224aa441c6e5110524ee21c893a928310e44618895127716ec092871f115d24ae9a9889a92431c6c384900a922f1e041ec490b8b4215821ecc439086a24ac1ec89171b82242c0a8893b119e250446a8dd70e0213bc37d85e7118615a42c08921118925064958917121624ec3bc88ce9277245c1a6892a925f17042dd8a4492471c2c4218542924324844878546922f0f6425988a109f2245c4c083db0e661bec2f3897312ee15a436f8921107621fc48dcc2112f5245e25988a109f24eca1ecc92b09660f6448b88a126d6260248bc2f3121625421ecc92b0872245c179889b0e6613e42f38589127a246c2b489230b7a19dc36f83d9234e1d7a48bc92b0966228448e92ff122d24ae45b84f912564ecc508492b92561de450a492b916e12cc7098966924f4d2454249218b8210e436f8512922f1de448b491b85e61bec4a14917930e0bcc4ab491189de0dda487c841106d242e1f185c7080e370421685e3037e16040794905916e02d446a48f187de0d8a2a4c439086a1c0c2a448d38bb610043a781d5087210dc2df884d040a1eec0ab84e913a122662ec81d5087210dc2b78953113122b621c84350e121522102c1d5087210dc2cf87cd040922ae0ea8439086e17642ba880f1133210c3d448518b9217823ccc5c50f311f7638985648a3b125401244b3896615a42c085850b161f7428e47af8b721eba3eec5850b0215a421c87dd107221442ec87a910961f348a58899115622b446980b511de24cc2dd81250a2923be05a85d90f52212c3e6914b0872077c9c086db0a2616dc45a48d3942a0d1436d851915d204749878956915b17643d4884b0f9a452c0ab883903aa10e421b874f1a72203c10a85b7116a1dfc45648b593f622dc9da8932915b0d1436d8519023a4c3c4a548ab913216042c287dd107221442b485d90f52212c3e6914b13fe02d452388a38efe28fa44cc5810b0a1f7441c88510ad217643d4884b0f9a452c1d285b5113229142de8a2d09ea179244cc1d5087210dc4a985b70b76284451a8951110b2f7446743a58bb21ea442587cd229620e40ea84390e161d341d28a451422058428a8215023a4c3c4a848518ad210e451e8851149e219e36f85b90a2521464288a050f1629223eec5850b0215a43e488430fba163c3d48a3d0b7216ec527894507de214450288ef13d21fc43c08a5090a302d4528880b8efe29223eec5850b021f742ec84ef2766293c3c28a488fbb210c3e4856903aa10e421b87a9147a1ebc52787dd106e20fc42687c50e9e294405a8a05115e23bc4a289e907de1fc620783628fbb15a421c8515023a04949d889448f5f) (ReplayFast.packedGroup 6 0x1b6c28c88371082198a3e2c3410b7216dc1ec85690ad6179c5128939275e2862080c1010b6a247a080c4e107b204043e28a290bca0f642e3877914491f1610283d90202287c27085e70ad21ea405a8dd70bca289438085c90b8a1d3449c8a1903a607fc2ec896d069a254a080c4e1020217923d7c7a9068210e421a928707c204747338515106e21043d5854103aa1c244b24101840a171c3d787c509c2179c2b487af020217244b188948f9b1d3438081fe8f5f17143e681010b92258c2e384e10bce15a43d487af147628d46eb874d0e0207fc45f85d913511ebe2e287cd020217244b185c709c2179c2b484e30f520d044058a6111aa0d343d7898690171ea46eb84090e02295446481130e9a25ec2ec81fe8f9b081451784e314911ea61a0820502020f6421c8435086e27dc502856b0f5223cc3e68a150e9e175c405896702d627843848541108620fc27093530bca24cc2da894e907f08140808a050f9a28542eb87a911e6202c4b3816b13c21c241a083d913ee15ac21c84350a8221244468d2b108e20a423586af1411202e0ea81010f9a28541a080d513f616dc45047cd82021f344cf8a108f9b04043d488f306820f6428784350eb61f340e981d51266259c9db862b13861b9c3488e2c8f9b040441f8341040a040450283d913ee15ac3d7c5d90f5d1ea60808205140a1ea449981d3068216ec09283d913ee15ac21c8515106e1eac50a87cd1422226441f47cd840a0d041ec818b0a1e163499647ab887210dc3a785d710991ea61a08205020228141ec89f70ad610e40ef87cd0f52210c41c85150b6e16e445a8a108f5308140808a050f5628542eb834107b227dc2b58439086a1ea42a1896702a2056440547ab8f9a0d041028101140a0f644fb856b087210d43d58967082a0aac3d88151142216e428a88371082151c38080fa8f9b17241a08101023a049c2d689c28f570d041028101140a0f644fb856b0bb222643d48a11108620e4477434182021eac1a0893313fe238c4d0434182021eac4ff85c306820b6c479434182021eac1a08a150f9a20fe4b38e13116d1f3610281010f5628142ec8341142a0f644fb85730f52212c3e6816107fe3fd44d847ab868220fc3d5889b0b86228c2f248a781aa28ea451c4f311a9226e2e18205016a375c38085e50bc615a42c388851136075448488db122617642e0874d03fd226e2e185e5110a13cc6e688a3042a226a451c4351ff922168c280b5110a21144c04885a30a21143c2897a83ff10e421a81fe8f570d0452380b51bae1c0441f8943125e10240e98885275a2734522874d07b228741028a3d087210d434885710dc21eac4bb85d903fd1eae1028a3d07b228742b88341148e10d4315816b21ce279c3d58379213522161a08a47016a29143a6883f128624bc8c283d9040a28f4481858d1156179c4bb8845899a4a5a41fc341040a0f6441f8a47264216349ad483f8b92178c2e484b10bca1724943852906a6075c21a880f13be29843708e19217a130c92f480f8b924a1c0eb8755230a2026262925e86830d04451877911c61dfc52a4341907e0d044c4880f040a0f6421c8435128624e44a2891d0ae21c0c2a0884b0ef220244a883e3102a24b44ba831d126120fe1a08989040a0bcc4a18779260e03cc4a8480f840a175c2ed894505e625e2405c2ed13c10d061a080d50efe28c20b0c21502c1167e102880a8a93100c69b434183a61d3c1028439086e16fc450859f108a0f7c2a48a3d0b8620fc4bc88850bb60c0c40783410f92161c484821511a6461c95b89e8907f08140e985bf1142167c42283df0a9228f42e1883f0bc50d061a088848a93228410283d9112a15242b8857502a223e46e088f71242399c4f24845840a0f644ce884513292286102810107b227dc50288458ae222522cfc5bf03a60814450859f1b824cb40a885490f8b1de452745498e9e10e421b85d7108a15222cfc8a10b7e074c3a783d9087210dc45385d7112a167c2b887c511ee11e2453c205147a4d7444248a18b7e074c3a78205087210dc2b4883f112a28f44bc85870bb624242cf8215130922563a78439086a10dc2eb870324d1221610288c4907f15a42df81d3040a37040a883a1069a23121d0c74f0bae248a102c98f040a0d3444a4205931e2254442897f0b060e841028125025622a447642058742263c44a8885114e16fc0e9897f0b0615f421c8437120625dc0918215107e2734523874f0bb6100442682050f76055423c89e713360c0c95b43a1931e221445385bf03a625fc2c1857d087210dc1d0890312ee085441f8a470e9e176c200884d040a1eec0aa91a903d2279c4e683c9080634d241fc97f0afa160c4818885042a263c21a8dd7231215542a889e702aa3de21d0c885114e16fc4bf85830ad210e428a8837107e20ec3e2887f118622841d0898107b61b7c48d48a19142244a461c8a70b8e247c4ac48a18b7e10e428a883b10fe0f6c36f8c2112190e864c78895110a229c2df81d3087210dc10a82cd05922a141d0884d0bb622844d38dfb14c122869b58895910a229c2df81d312fe160c2be8569020210e421b88c3112a26ac09288a10a2a085441b883f0f8a0b3454288cf074225a448248a7910a25fc2c1857d0ad210e44d288bf118622542dd81250a2a20fc3e289ab1142085416682c9119e))))) (q (q (q (ReplayFast.packedGroup 6 0x157a467c32d21fd164e022818f0b2523268af8eb287b30f6432e40218ea64de42ea802086970d2c621402180421eba236c40908d923161ef932291870f7c8eb82b2917f1de467645eb8cda17aa45dc6e517f504c609881ce8fbb05cc3ee48b78c36355245ac5f32289095612a856082ef08440bb80ec9167065c72541a59e4a392c73881a51ced22b62f7929c8d67477c45590ef0d6643ca455c6ad0d7e43c2453c55324dd228e5438acd15b61c2c56048a18616048c6cb489b88d23a7a34ec69d134510ce219938126f2268c33f813e905b0fb42d085070eca20b48ab4899899e152a44acffd20061184739488d83b6342a08fc11f151629dc0918ac490271d541448812910b29bc5384867870e388a429c2cb1fad10ce2ea83eb04461a7446f87af086610e2327c8530c9e0e1c1c18b2c90a7193c59c838518b9213e8fd8c6b0dbe3192426c5a10ac5212e280856085630a2417a82b090931b7c28b40bba18624d485a40ab815602ea41fc0ed0a124b0c2b040bb8176053a04dc5a30135059e0b881668f9b02ac3e6482d8d061bf20b3c167004920ae00a80090295209e9c08f8526f1203e9d785e68faf0e0409187d6882310443d8480b802a114a3e6c0bb00491f163de90a68dab1b5408c850c8f5f1a0c33f802680eb197c69780748f570b8499847a9998a1c14647479599f21c14651470b86160de46c0435f86be1b5c69646a780ae0622331c58722c107ce0e88cb082d30fac6ea40ff815616840b480ef023502b633180fe800707cc2e98003041e02b43db469f98ae1c1462046698eae45fa07fc0ff10a517b607f85ec8cc703fc3ca466187ee0fd45e3462b992e336a30cc5b90dce368a2cfc491142616ca2a3c5c109d1150e33086a682c74c3c2e481d70eaa46146eb85e526b6131440793910b650396208894d0422058c07245418b923a048898039081a1864049911a894b2bf425287850f162bfc05a8adc857b1f243e5878d100a0af228dc3ed06c51296580877f15f90f066d9918681e7101c1f180f307824cb2056c0ad01dd003e1d583b10eea4f2400744a38a0217343a9876122ae1bbc1d583b1001e19a43ba446d8d2e003a21cc5070d3d05fe3aa877504620eac0bf85b30cca455a21bc53d217d10d60a7820c817b02b405e802487b3187430d88de874b469428d43a38ffe400a102c7d9016e174c0f9812d04090e8628085cf03ae083c88d87b7029e0eec932400381ce000a052c5d501c2083c3db9351014a053a1a0c16502de031a18dc513234a0e8a102c7b701b6035c012420181b62a6a0ffc10f2499058606d893a8203054415540ff8f520d04287820507b2058407f810114a225141d281fe82030c6c07f816102021ea41a0820112ae17248a99287013a04744538439086e24aa100c7a90682143c10283d904020e841d2d3210b190e863d481010636375c38080b501fe0d041ec8439086a10dc49c89510b72035449e894b0ce2128c4ae882b105a1b9c4208827107624b42a3846d0a2a4eb40c788da84031ea405a9185063603fc08084350bce4d6c2f189510b8a1d342668dcd127a252c43e8eff1c42403c427820112390c6e07f834107b215a40ff856b26b624e20ffc0ff040a4d6c4a240ff868208141ec80ff143e15dc07f82050f52058452880b5149e0d042dd8101087210dc06a8a2f149219c4251882d1bb220ec4e8812b0a2903fe0b0831b0bb20e840ff80ff074a055c48c43a58f52058418d83a103fe176407f815d13e6100c0a883410b76074c1c88e67274e0eb453087cd06d503fe1a085bb03a61ea421c84350a86248c421874d1072298407f851283ff17641a085bb03a61ea42878439086a02d46eb87010a8207fc421874d10720e944898515275a04ac4ed43a18ada0d0218dc3d906360e844b6431b868216ec0b081010f5210e421a84370ad60c6c1d08987016a375c4c0870101aa25cc4bd86710946257441586e7108225842a393ad02b223821d0c16107421ea494b83d9230a18ac2668101086a42d218dc7a9063612941a688b2894b05843d483410a1e08141ec816b074222142c685e687431ea41a688d486370d042b5816102021ea44c380b51302219c41e8829117625ea0b0c7a9068210e43a7859f0bae0c6c0e985bb0f5620dc0b084a50ad60e840ff85150a260544384811d02561b6c6e08965067a2582252c5d70e9e1c2c42187a906820f644b68dc102a20e84456856f13ca05ac47c41618b3e175c3a78341063616ec0e9870b0f921eac3dd87a907b207ec2008161094a23dc47c86111aa227949c489c6894b0c6c2cf83410b76074c2b5889486370354331859f0bae04043d4834107b21f14405831b143224f42b585c905e61ebc4b9889911f90c6e331859f0bae1ea41a083d9087221240ea84a5105620b4420883b06361724179928712da04742b5851486371ea41a083d9087210d449c891d0ad60c6c6e044a582021ea421b84a3094a19c441f48498cc6167c2eb874f02021ea421b87ab109e20ac252883f813a454c4a5480b8f5210dc51a895122a60bcc04e8981094a07543d5882a8f8b167c08085c70f8a15a42f147c58f520d1436d83370cda175c1a08439086a10dc2898837107a21043d5882f0a86075425181511b8225ca331c59f0f520d0421a85b50b6e16e43e280d5127a28d49438345023a) (q (ReplayFast.packedGroup 6 0x4f627184a6825f04bc09e80248b9b1754893937d104d16f62bf85010b99096e2bf927e80f713f42b6888280b3016403d825a8b573704181929683fb13bc0fe44338ea6171c1a4d3b312ae4cb2181d1851bae13342aa85e684b729e412d878514f5096e05a8a7d0efe29e212ac74f0e0613f4408876c847b1fbc9a4930a80f701ec11e936b060508f63bf807a83fb11348ec88ea80f707f402c8939069a4dac279928100f63f1c6fd825b16ae2d8c5b28b5d162a16f433886df07b6308443f8881107620bc11e88f70aee10cc0f08518847b4a0429b84550b02113447591d90b42479c90c83492402095437b913f20a616ac874407b89e64a049b5807b16a62d8c5b081631fea46d4341407ba6d619fc9b5868d09e64a04481877b00f610147fa87c312bd01ee9b5890309e64a0418287831bae0ddc23685e524aa10c42f388f70b460eb41ee92470aa2138c0a4869100f64e8426c8f611f6e43d406c8025047a020c81a85931d6d1e0e4818b65164a2cac17285bd16ba2c945958b150dbe0a1c6fa477b8b92058c4758b5109c64312181c77916c1096e2798303227a038c12d8263021507f60fe936b0ef21dfc5b041fd80b207f46fd8b6326d61e145b241fd80b20d3449c805926d607f45a9867f8f0a2d520fed38d03fa19fc3c28b628cff1c849b58ff50cfe1a0e341878516b11a0e2de86df0d061e145908b270cee0a1c9cb8c2716660b846904683961616f45888b091206246233fc785236907f69b58b6116262d7c5b28b231636240c04f83d7230a375c7fa85d90d261c043908b2916b60ffc17293850fc21fa442091f903fa4dea254c4fd109110ce2bb8ccd095105064a380e1130649dc419926e80b324e402c867f1686050449e8b43082a146c219467f8cfe252449e867f927201640a0841502261e0a0a0c77b14f224f443b877b132e29e40a084338f0a2d120a0c7550b920fac889814103ae4cb49d9938111c613bc9bc858d0d0619fc219882d259612ac951856690ef1dec3c1c78b14f11dee7e3877b12ce2c623bdc78510ed016602c88db0ef61e0c4738a708ef7016446d875b1c261dea473c78911b7236c4a68b6091b721dc53d878b11ce25145a348778f164dac5a247e58196041a02cc0590f061e1402c47838f0e2d0a02cc93900b21e0c53d8945132e0fbc53584b314f91e0e49c936b168a2c6c10b938d1625016602c8b5526d629d202cc87714f60164538878314f101664cb914f0b920fbc342809721c24ec49a882bb060e236c3f28b4727024cb49d987f112b6216c9bc82450c1e01623f2c7530b92075c53c8a6922520a1c33a93b1023a453c04e8d470fca4e04471932d10761b6c53b85690b6e145a46dc96911b62d0a4b4c2e705ca2c724a2c76b127a25124b3cb43042e2c424b2c54d02fd1bbe28f86ef1b41258e1f4836290ef4dac43b407b81ba01ea4b0d3c301e5257e5928b65166e2c549cb8b5c92b30ebc145868492770f9c2d68133018e07da49cc939127625644a6495d8bca255c2f14959a6d602d43bf8a7c92af131c2a7495392a61adc6c449539fd61b24811495185f604224a7c5bf03d524ee49c893b129b4dac53c494b898648fa4a4c78116c525163c08b4290db047c78e46a18d4219344724855a22e21b442a4943961a2d040958b2e927b1e2c3bf8b46927724e49b5878b14e124e649a8939128a24d449d868d127a24e23edc6910fb524f63c28b210cee24f44a18948927b24f42798b210cee058c2f28b11236a170c55b86df16b125260648ecb14ca027c53449458f0a2d4a4a1c163127924ee4a1893b14f1250e6fd8939127624f63bc8b6292771e1449ccb6112721dfc5b2493996c22d5449c8a7a82c7375c8c2875503ae17240b1935b0bca13149df4939a5fe2c4c6fd8b23063e3fd4594493590ee1e1c3c28b4290ef2d843c58b448ef71dec5a38b630f122d923bdc8770ef61e0c5a2487796861df45b0479d82ae043e08784e88b2316443ce449b89362e140938ba68937048c0928c7883ff07fc3dd434f881a32a20a3c039028d090e1e683f5069d080624d895e83ff2104411417b8f76090c3df41759fea313a087c1231a01035e0ac815717a902be100887701ae05ec0ff810f075a02bc06381752695201e4038822848720ec0e9824292670dec039492587162492498c2e716f124be0ac8157152d0a8e8dd8cf2847f0a8c11f492d870a2b022a1c6430a8524ae9a891e32761248e0ac81570e062f6a03ec0dd00f917362e693cb0945248633a8cc6923f0dfc1e8830b024e357203ec07d021524764468d9292372f0433b8c0092330a1c1728c26922719dc67d490d82aa0dfc4654909810609fa482c3051ab101ee03d810a90a73bcc429901e920719c433a8b2291fb19c433a8bc28f870c143e1425584aa157a47ac38511e923e6548809f156520b6280882c915704dc4a4427da43209f20d2c6c51155061e0c381a488db11b48c248a187a62282479c3e526c123b629b892087fb0ff447648c78b92231a477c3950d210b1e1ba82c691db056450d429787de0a5a470c3f507ee2f2246dc2e316411ede04f8aa88b9f049463243a18b9e0e8405787b691ab30d43388c368beb1a54624409ba2360edc04d87b68bd734f48b2427da3ce17d201bc27d050600dc04742b7800217ac15b48c9a2be23242b048d38c7e) (ReplayFast.packedGroup 6 0x1724001932b0949000e9db800300d2008409b816301361de43c28c868137321403bc77f1911008606a802080871e1c127402180d2231c0218021013603e42e4853703ae1d4c1f7937d2762453c1698685025a34f404b85b31c6a143467e85f30da201dc3b1409b804201a4103404380d2026c021820681f30e843be8168808701a402140d18b720342034c00300d20f84202930f085a07149ad40bd8e6e4402034c5c905b604ec010800301e20204034816881031e1c2ea4069a29e4e049bc93c101024ec40969381229e01a42e6880f017a162c90f9259038620b2034d38126f218849d8812d26a2077c07c82f500fe093418b827f06e6216c0db83d90bce11cc03480cf027a1dfc3c0888f26ae2f9209ec25326ae04f45f44253927e1e2c64a413b82761de43c287870042332209dc003027600840b4c1690efe1e0466341698d3e332a09dc40b0b92075c1f7937d27624d449c09379025a188437e83150cd20a241458959004a203c90f8252826f4c3c0968137080a04ec19b834522aa4c447c2885b101d03a63c08c028137000c29b81d707d603e40b48813002a03a2010cff500074edc001802102c6026c3bc8aca813700849db80031592035417540218042026a127c7811911081e636877f18d1026e9db80031582010e3c08aca804300843c3802100064edc3c28c6880434edc3e6800318d61e2c642400380861e1c01080430006026c17993070939026e010816b05e614dc021800311d61c6c12783190eb6143c34886e705e6026c4dc908a81370bcc183400385e605ac3ad831910fa1054392809b060e26e400188c7040e04dc8a1921100761e2434886e120d51e262c38531228e09fa34fc78b19f5093e04d80208087010c34f9353275e093a34fc0430042026c2e6824e808700841798ae11a2a1e24571402180421e1c02146198e061a7a24ec779197d0e962dc86e7093a0e9430c48918f0a2f922eac785082f1de466442a98ce619c460b40438042010c0b187790f0a2c12021c0210f0a2b7a010c0210086093e3c58b028087010c010413d8f16300a021c78127620fbc740875308320c640eb813d27024de43e68042827b0fbc3f8878b1609008606a813d004217541f08aa116062af40ea8e6715a622446e18ab08043035409e80210efe331a010d37d229e4de418c8081055236f49c0876b0b9a4f0407c8021049e105a3c4c77f15bd04f606a813d0f1204f42eac31905d74ec409693512702175409d85e310b64cf4452413d95c24de4336831926fa453c9d8809d023a1f3465f8cb71992231c27e85b7195e15ac09e82eb12291f369be938126f218842ea81d727664f042f886fd052e463c26287708f13058c58346a38ea624721d0cc870f123222057c3a1015d07c60938123176503a607491830d4607c21afd137201507c61af82de81ff19041b6409b81fe04b4455809b00261f3207fc169040e0ed41f581f101fe444a04dc137025a22ac076809a86eb0dd44814931a25621d2490c3e30639246657b870b15a1240e1e58d328cfb1a0433e84aa8087105c02148f9837234c2479c07b16b1173e4a1877b0b9d23ae381870719291c7e095871f26151dee0918127172d1d369da877a86371d3437392ae81a31b9c18d40af81a20eac3ec80b7015d1ea600d8399025e23ca325c76b0f5112a62dc84a880430fac010435f8c960d7a473c5bb14cd236e2eb93b8907f13cc8b5420d81ba08321dec1d9107d00860eb802086bf0ef41af417f82fe1dc237cc5030df123564cc90de918303a416f48b39166389414d8ece916740fc460907a9007200c0e7489b8dca339a441c2fd2459188e31181c891031b946da48778cee2482432c1732245174e3398cee89db13b42e9480d82ca00923d3c8f915e919fe40691d8864f027c18583790cfd0afe1858379064d058615f81608bdb1e9c2f6484991aa30a2417c34719210cd619a9278905b0934140482788b64392408c19111650c461888026900f435429f8fa882bb05747e748038bfe07322e9c5d3016e46423fdc09300490836276934482c32dcc1748b7e826b17ec6a640af815e058409a820d10ca041a376c23b0dd91ea638187a88d3f1c1c56a457f880e23ea19ec33d0da50b0638d900b18821c1c34f42bf85c624c215ec1d502aa0af410182c1057e4e2a0afc3f702bd04c62bf813089830c2c1fc8dad0981057e10c815e874305841d047f78f863a821b8c3ad06e11fbe006800903111fa674c8ff903363d2a3e1c7c31136430a3e1c46308ca3a8a3daceb51c7e1174756479b8c86009a0a2c00902890966071825905b11e360b78165014d1e0e20087031041010e021929a8b2b0eb44d943fd8bae0ff43848159100d0f461e887f7126e1e321e0c123035e0f04087459187ae4e721e0c5910f690ea68c383c1238e1f2439383a88873130c2b343f382aa0dfc14943a98fee22820f2c1d307e60f34185812301f61c041a88767100620142ca87bd0fee0ea46df81e4852b0fcc1e684231032074c091830b05290c9e3f7879b0d050a7e3758438852b1fdc3de81e903ca0c9c1948595053a0a5414f45d18cfa1a040f142d5870e0b5221ac4950869172e55c85d11c350a8614382e30ff61f9c2e582a08ef74ce42e6468387a6358a33fc3d31b8a1b946a444f19b8a4d243f744a78732444203ec4f100f9))) (q (q (ReplayFast.packedGroup 6 0x33f2153c611094a02d40b193ad16062a3453c83db02aa0dfc1498af708da01342e185010afa1bd4575852f0af6047415345bd8c9623ac66241418b7a05022e9c78b26d1173684486c521f1172e99693b309f216322dec4f30172179a2d6c3cf043647522cfc21b079e23722b7c5c70b1a17822a5c4c70da50dd61ba8b7516f2152c5be80b50f0a2dea2a5c77f16f10dd63c58b78858f055410c8375058e205c2cc8e308a830ffc41044ab893a30cc3bc8c34893b1dfc3c28c3688d7127418282f9157a0c1417c80b508d62afa13ec49109d609f2235c77f08d509f636c827d09b5129e275848e893b1e1423541798bde05e2247c5c526fd12360918815014911ae17c83051575110e7da909d03223d7a0d4c0a3088606a472f444383423c2c78443f590920fd433a85d287eb244c67643c391fa2efc3398bf48713246c5f942dd866e25f2167c15702b22f5a159cd031abe341c0c78d7882b71b3c90e402b810e00ac1e183b1000219b4159815a84b73cfc7f4819b1d1909363f4824d1cf2067472c424d8342069c79441a5834a1acc35c86cb220d06de5e08c2d068e30c2080c30d08060e2438a8834814b06dc5e8825b190a02941af8c68814b096c64280a5166604045c4874d004104060528b3304b632142e381012656320a080c1df014a2ccc29b8207158d02961678c7f036e2f442bc8387014a320c12682dd17120f3c3c091d50202321a16ec25b190a06dc5e883ef1a2a150464388ed18bd093612d8c85036e2f4410d8b891a2a0932052c3870832096c64281b717a20b7410d8b89014a2b1a16ec18b036e2f449e1839d1fe10b3e56382cf0e6631ea167c1b717a2037c61d83f5260e2ccc12d8c85070e171c3c085e3190e12c420a851b1712303410d82dc84b72b1c0db8bd10ef2384c64341b788862e240db82151666085c6349303158d003e28085c70ea6245c25185bd0b66199400784ab059e1dc4322825a836f2b1c23581b718d111ae2358ac7091a321c9b587791909123627980b50bca1ccc64285c30d1a14ac3ed8c7e88d712342358c84891b4dac563446b958e37ec3bc8c86888b15a448644438b924cbc5634433916a45221f5c57d03a10d7e0ec80f31b8210cc94b409b86be026a1f0c8cd01e90f66032805709090e863c38ade841b2e6c10c8b6c8403428c2f341e78f0e1e2c5dc40f5810205a2062c09301ea03120bdc0ad0432086c5b7417595c202b605681688173251c07088a70bc902b60ba9333015a330c2c18b4509e64e345ce8e1317ce085410087e7198e1d540f387bf107605ec1068c1d01720e82106d333015a330c2be8cbd271a2e742dd8583168a04942b48591196a171410680b303b6167a100c7c10402079e99980ad198615f465e938d173a160c5a28215025202740bdc4f322de0e82056c17b0a6e02b45f3814189e605042f240ad815a331a082c385078102b629b83d909e6041405681e7071a03540bd8cad0caa4ccc65a84e3216a430c03392090c7e197430f92590c59079e056817b195a4ccc1ec86550b0e32f42b48c931572211c4148733196a138c23540ada6660f642c38cbd09e6110405681e71926172c067926f0bc902b60bd8cad088a110c22084f326660f642c38cbd0bb2075466584010e6617940568cb483cf0f64082838d09e605ec65693330caa4b5438683eb0a5a1ccc0f38cb51c82138c0dc83e087d70e34279817b195a195430484dd221e32d406c80dd03c6138c09783e19a62430a0f3c4f32666161c65e817b195a1ccc2f28cb524de022427181e704c202ea082d33307b2161c9c68b9d197a13f463582bf09e21dfc649809d19964ccc2c38cbd271a2e742dd85690e6610ec65a81050e3e30721eccb4502f632b427980d5271a32d45ce84e3042a3ffa1abc6f5061a0e2c11d86ed067e0f241ab43a1996a05ec656868f198d05ee12a87f3168a13e466188970b0a32f41d08be702ae1ccc65a83d907c22e7469f821523d235ec0bd8f7a87c313e49a943d98fe62d1466188970b0a32f41d08be70e6632d427c83d926a62e721ecc215024a3c8c6b0817a8743384c0b442019c262f9a0bdc1250b7615bc27e85d903aa05ec1008128868315e4486425589f20dda104c12d0bfa031a0f3c10d01ba08240f38c6b118e2e742c5809d090611342788cc2841303845f380e3189e0ffc06e810d0126033c12a93b7025e0e645ce88030392160c0a88cc30bb2172c1048c93198e1f242fb878d0fc632d42c88c1c84ab03845f380dd013a033c63582550b06330c2e584f119262e741c983410c450956656850f0d22213c2bb90d283cf024c097858b094d04a610a81e68243186c93840ad8b6e15b427e8703141a17248ec8b9d0d261db412a888b091a123c41c85150a2604a409086dd0dc602b2196c7570eb2009a18bc3cf226a22ba18acf671eba11747b542f580b6114a175c4d10a950b4e0a4886c851717242d6425387ee2ffa127c781177509363c08c86840f1e2c10340118c4a00448054207a6d6081c3c38cf6840f1e1c103878126d62ee41268e1319f50936600821700f64c9c67942078f1606de9b58787190904f609e8bcf0dbe2f4a09ec6e1117504ee39e8fe4826f04dc467832d21561cd488541378db6206c19691010e8242b207cc5832659026e81090250e62402a034c7f70f86433423390c08043) (ReplayFast.packedGroup 6 0x2bac3d9843f02661424268839d0ace10cc3c842478ca219e2101c3cf03ea033c57b800f153e086c149878102a20aac58241f9801e2a7c9e180911606171c3a985830fda4ca40b6931b235e0ef425b84cb15d610cc042885483eb003c54f837d070e07b6568816b14f107963c08ade819f033c048932d1605033e0078a9f0b0e15f453c84a503ca033c0a8815905da2b420f2c00f153e0244581857d01e62b7c2c38a79043612c454640cf8b0e29e40078a9f01222c0c2be80f315be0e1c2528569019e2b4420687b1151a1e04582877312c61c04052815d8782163c08740cf8afa12940488b03001e2a7c0678a8d1a2a23b458240cf8b0e29e40078a9f01222c0c2be80f315be0e1c2e38781160a227440a8aaf03ca0292048c3a1019e0294370809114f2003c54f82f3151a048c1ed85c11b824a5c02e81510eb6057456888a10ef21fd43fe87f9160a20040fa887f230a375c2a381ed0ebe190c380809d06a20fe455d82d126222abc4be829b0b8a178c2aa824922ee185a0aec0cf014a1b840488a79001e2a7c1798a8d0246101c6e08779160a375c1ae842d07be2abc12382a6819f37641014091801e2a7c2038091273e0292048c00f153e05ac568832f094a0bcc54682bf260e2bda007c09114f2003c0ae809114f2003c067829716060ab42e285c315e207e457b4297852e12940488a79001e4e9c1f19267055e2abc15e896f15750af600780b5160a1d3c0488a79274e2b4438480cf03aa0de426042af801e02446e18a78855b170414b84a50bb2024453c80cf03aa178c2b4858715ee04ac27e84f106360e94153c0d515e10a5e0488a790b06178c06785c3001e024453c80f916062bdc2e28af103f34e5c6e18aae82bb2a340b18003160a11b4252400f95be0ab40ae84a515be024453c80cf03f60084546919f0f0e2c0c8c4800f1231057656f809114f2033c0fd8003151a467c3c3807b16062bdc2e382da8123024458183a102ba12940ab85d9019e07e458281631bae2a343808215048715d408241f981220aba0aec0911606057456f81f9151a058c10141f983f22b440aa83fb02ba2b7c0488b03019e08542e081230ece46c438085db1bae2c120fcc09116064624101415d8a5e02460c580cf0632024456f82190702090c0ae932d073a15f40fc82d282bb090c5688155019e0c2c14b809115be0e0410c83f70796062c0ea81fb094a060c8a5815f02ba35ec3e483ed07a22aba121c0cf052e024456f838104320fdc1218ded0949090e0488adf0f02462458241f987de033c0488adf070208641fb83cb03f22bdc09385790f022c1425987f10bee2aec56888cb058e0c2c2cc82bc83f3024456f82ad07de0574252809115be033c25993810fe2128c55d86e915a20b1c0fc8c0482bb024456f80cf22961f2c40289750f022b443f88b048123024425280cf048615d41c280b5160a10040c581fb052e37b4490821515a21c6c0c18a8d0962057214bc11d02464ec45464243816a2c141f18af707fa0c745684091868a171c9d186210316033c18c8091042a4ecc97e8a8d0be21bf49e086a312560a5c283843881230d142e393a30c42062c067831901222a34987935b27664d4497e858127821a8c4158aeb011e197426188948123033c05a8b051b5e2b442fe8403070a0f4c1a285c707c60c642878d81052617c49e0830902a202441c7836a819f02940678b050bb61004153844915be1464568824316060d14379844515ee2a341a384a501f229e40928340888b0a9c28c8ad108922b7c05285c7019e2c1420085db224e4c3c9ad8a79023a111228cc44915be12d62a480a48893033c156c78116090a9e05281fb054e106410c85d4854f033c5828adf054e0d1415742a795be0ab415380cf160a10042ed80a50a922b4438287790eda2c0c34987530b8e4e8c99693b30b0629e410a8a8d03ae454c5539351275e10c425a8449092a4b2c26f42ad854e1b6c0678b05111620e497e8af7055a2a3410a8a7908db160c99682af8ef22c0a156d30f26b604742b48518854f033c58284a50e061b6c05281fb0a922b44933871b04862c0c3798af711b6210c41c82a714f2060c10a837f151a2a9c7d142a78ada13f405293b7151a16ec2894243819e080e3bc8b04819f02940fd85f3019e0a9c1018adf1bae15240ad42038832080a067c0a5019e29e49d68adf0a5e02940678a79275a2b7c1fb93b7151a17cc2e383e90966455c37986eb0fe22bdc568834706fa12942c181f9155e26e4177855683f31a743d740cf8be602942368a8d0b92058c1f38adf070e17dc3c38b0309664de437986eb0fe22aec57b8ad10af20d1c06784a50f961f1c3dc8817035e06c4121811d00d62abc0fc82ad055e1ebc32389a28bef055456887f10a5d11b623685f702aa462456845f788da02942fb859f0bfb4bf457b446d8be60294252846d15a20d1c6ec8af715be1bcc297446d88da02922f9c0a50be617de6ec8ade8be702942d5852e8407080c2ead19f276e29e22d5c5c71179155e0e88af088db103c4b18b031bb20e82153c2a715be058c9d68a8d14f208542d58a9e854f10641018a79276e1fb48cf4203843608645468a9f07ce3a04145887d0bfe0aaa067c2a715be184425283fb276e29e40aa8203019e11b4297c787160511b62e493810d3a088c0bf87710aae)) (q (ReplayFast.packedGroup 6 0x7f42d085c90b8e157c31e80f507ba0b8c16dc14906290b1e0ec80e70766084488d84c705a603349e182bd058e16842e38d130abd0b1e07383b306110af607383b303b20b6c88d84c72501037e052812301bd039e06680998422039c1e2911b01320af407a417d872a0ce204cc2c703b2039c1e282112236131c16980f102fa475c04c4315823e46dc18a4099813218042fc871905a10b6e2e192a8858f084407383c509ba47641764117801e1e2c3bf8ae281cf182408b85af0c52137c07384f30ea61d54145821101ea4bf416d842f085a0bfc346839502920b7408f8d70822f084416381d9078e0c242d191d905a610b41688395022d0c2688d821105db07644ae42e395da1de457742db8b92250434242c7819a0b1c07a42d5a3b21792169c5dd0a9d0b4693685e2858f084488d82bd8b8e07641a442af84360c5a156c1490c9e0e7408f8f34854f1e2c00742a18f0a003a14dc77f001d0a2e2c1828a852f2e943bf8ba08517179c98d816d09961584127c5a1265509263408656848f0e2c39f42438482116475e424183ea083423184571d6108362338465104d08263aa80f483eb1ed471f846908be438a0eac1f516d2086c5ef40bb831a3e7a00cc1d5003202ea102cf811cf2063c794420382ae33120fdc20d043608545f241f5843207d20fcd36b01e907d610a8b9483db01ec67841e98f0a02ba0eac0bb1d46116c85c414f8f16053a0dbc5a30bc906c6103884e82d3213499441618b0602ae5cd80ab176902be057936b001d036e1c28dec815f33ac45f80db196602bc1a6800e81d3243c41140af81b632cc0b18ba91bae1c0405a8ceb015e01645f9821501d202942a387bb1002207464f918919d217640ab824281d302bc02c80db1966058c5d48bf3042a02d467583db001e13cc2f285490b86327c1f98ce481b7003c057805901d215a406d816919ca15f4674838703622fcc0b088d683631e047098cec82d3036c3c08ced015e016445787bb0f8e05a4674914b1c262fca0b4c0db015e01641e7821b0f0233b4709918917e60fcc64f40db8f0233b407480af00b22ea406d8ce90f0e3f1c2e48ceb16ce182c4b2877081d34cb407441618f0e123467540af815e058467540af815e003c659930700f603e46744161815e1e1c65940af82c202bc0524161863205846599303001d0586007816117521724055934d19d105860ef82070b061e1c91d8cea82670f3c3eb40e98f0e33aa068c4f3001d02be00793ad19da1de49b58cea815701ec06d80ab01d2016427b93b5015e075458c40aba64e01ee9b5816126d604cc068807b031602ac0f68971042e14dc1038787194e0e3496a8ff10e761d141d1900882674dac099407b80f6115406880ab0a6e163407481e902d204943c3923b19e505a603d84550a6e16349b3805880f702ac0b4807b01d3036c588407b81a205a40fd8537042e0f3c0f4807b16b215d41c381572296057c09187870f960b840528cf30f7220143cb89630b5606c420784130db601ac6508c550e0e0b8c499874b036e0904123407b842e25c403d812516760294207896301d107a61e7821705aa2d6447989710ada16ec0528b3b03d2103c3df8963107612a45b0416981a202ac29b818b040e07b43f98cd112e23264207896319b903460688e1308321e1c9b5816881a31e1c9b58c00812302ac0488b1917f22db42ba859f0f02086c4578125059e300c03d87bf081e029441d896309523002048c0d103ea02442cf878102a20564155834f042107d602c84f7276603a63c38b60815707d49ca856903be036c0fc80ab17f203463c08e1319e902ae0ef80db03ca02ac8a793b10f9a082407440ab89fa077c06d81e5014a3f1c10180ab178230040688bf2840708140a741f98e6601620fac1df01b607b627993b303ab17640ea878716c22ee49db8fc7014a07b4679869109e607d42768cea83eb1b942b684fd092e16dc34688811c2e43748648499106d07b65dc8587272907969db890100b1036e048818b0a6e106400780db111e060c167837b0e0e07945b681ed06a602941ce8fa30cbe238c60091f30dc23e820f6c18b0a6e1e1c2e58c0083cb086416a8749068e0474052828b03ce20545d740db8122003c9c680da82c3106407a414f8f0e3002099c78719e5036e5b682d50aea0e1c3c08bbb081e079c4b180db01bf02940938bae81b7170c20787550432055c1fb891706c6146c3b9843b07920ebc380815f0346058427d85b309a62542048c00f1c2a003c0558e130122223c127837b001e062c709857501b61e0467a40db8e0e003c29b8e130e3610641a9839d096242a2055c7871c261e0467d40919c2a037c3c0850f031614dc44787871c262eec62d8cfb0b923f1c8a78c35013a0f34150891f014a24ec06d820f00ca13cc2b784d909ba0f642498860801f02ac0768b05001e2a7c0488b030a6e03cc0f240ed81222c0c0078a9f1a2a2a3420a8963014a02ac29b80f315be033c57b807b057e086c0f640ab81222c0c0078a9f01560d7c56f40ab801e2a7c25293c315a2024458185c7019e2bdc3a981d9083207e453c857904062a3420893511a2a453c582870501da053c055809713720c1c2a785b30ab641fa076c0911606171c252800f153e4f0c0fc8a7904062a349d8914f1a2a4d440fa84190ea6083c2cd83bd01da) (ReplayFast.packedGroup 6 0xffc1f58ded19b103ce1ea88a901e602641978113016a29cc57784010bb60d14375833700e602fc14b8213024a0b24094878306820d2418180b10492040460f4303a56e02fc17f8a8884271dfc668411381e60cbc53980bf052e01cc57682cd15cd03ce2a48dd925fa0c2204cc32f162e01cc05f829712d62fbc2a38bcd26de37645f8407380e602d404c835f26e1026603983450db602d43df883b0f761f1c19780bf052e026440a80f316a2335408981250b76145c2cb9187060503ce04c87bb0f8e0cbc3bf854906921fac5a6409980e602d40798c770efe0292039c09907221eec3e3807304260c2c3c28bed0f761f1c1c880730426026418587851fea314470083a086172fbc7fa8c531c020e8a181c5490691084e10983c700e702641c880f30f7e1ee4181840900e631d466983dd0a9215e4216834906e60c2a039c073060602649bb83290f0a3342194c0bf052e0f6c1c887bf107604942bc83f309520d242799189094901ce181809907221efc3dc832f0bce15a42c6918906920dfc039830b817e0a5c5f78cd302aa3c0a039c391065e179c2c6830323120d241bf8dd70aaa154438080990f0a2fb43dd880102aa3de47bd84e700e50c0e04c839101e602fc14b821317e2338463b8cd507b615241f98348842702641c880f30f761f1c3bc8c7517de15241e041af878a4cfa04cc3910f7e1ee410980990bca179c2e181ae813303cc1c882130f7e1ee404c81af25fa06a418485490ef231d20d7c5691b82054419780bf052e16349e185550692402c1bf8705035e049466a409989e61eec07982131b82054442085e30b8602640d48309094a236c2a48c6e81334a5c04c84cb05a102669e185e30b8607442798dc1080e496c689830307be4c444318098860702fc54480c91d921ce47664213a52e37041818201a30a0cbc4228200835b1e145a640f386161efc3fc87b9065e02fc14b83d1065202d41a281a90db606b4079834904264dbc1bc88a11b922d2a0d6c7bf0f720c2c1e88329016a06a419781ad0efe2d320d6c30b0f7e1ee41e88329016a06a44b0936f0f761f1c0d6877f19ad0f4618587bf0f720cbc05f82970b821e145a68cd7070a15d447a879d02a237045f64329865e02fc14b8b4f19b215d447a815102ae37045f7430b817e0a5c1e987bf0ff20cbc1e8834906160de438583f907b222841948b49023a15f4280916287b302fc14b870b07b10fe61a4832f017e0a5c02c88a107b31b6c370834525fa334a1e8c319065e02fc97e836b02920f443998059070a0e3c78e43d1a3120f2e14d8aee87230cbc1de434788fa3caa197c34725fa03e42c1832f11ee0e441a483cb072e4eb41e88d1320161c1499f43d1886246cc135885c87970d1c19788f70b0603e497e869108fa40843a3839b1ff50e4620183911cce15240b983ad0d2207341b3826710b90d1e1e593a7068e06a41e2c3c526390d1e1e5816b11ee0e4421893a71cce0d0c1a38319260e375c348847d237a3fec8088745204a098429a8fda87970d1c05f829706920f2c98380b507b21c2c1e843d9816a02fc14b88f707920afc1e8ccd10f0a334a1e5c347069202fc14b830911ee03cc98383c9057e0f14668434787b223dc1e58c73068e4e9c1e8434798e20f645e688f706920d1c9838c6e87b3101c079939f07ab31cc1e8c78518e90f2e2a493ad06110f260a084a4878f4bf40d440bfa71a2bac9c680bf078a03b40b18ad6817f4e3407683c7017e23c21e3c77f271a2bba1e2c77f268503b63c583c50f0203b45774317870e0c5a1e2d36b19b90f063f58348877b035402c40bd877a1ce439180bc877b0ef4885872d21fd0ef6395874322090e961d287230e6e3db21d2cf6b0e563dc21d1d2fd19b10e8697e8cd68703314c65680e315d90dae08e930f0c0d06a60d48aef09e608020d4c1a9070223dc1b5438181e64cfa1b5c309274e4cfa0d4c5d319bd028e05181a9032a20421a8cadb07aa2b021a7cbe3042a2e6214bd34717260d3c5d180b5052d0d3e3c28ba082d31c4c3ef858302e61f74264816886930d3c1a48c9a869f4dac56743498f0a326218dc219043629fa18ac57915b50c2638d900b042718ac3818707193901562e49143222621d402a8212855b0ab405242439ada2282120c385014908364918b3c83eb07d4120820d04863aba041c08325d50bf686f85cd0d5a1aac83b4285850a4d8c13d40e389e6101417e842f075e10c407184bf1105063e1848193031e3c82184cf7903363c32176c13d042a1b8416dc6e517610b4e78981931cb507c6091812703e21de45d842c78326396215ec14924be4c1209ac13524a50ab637086e519e5084684086ab2105082e10a879c84131de45fe41fd8b8a12442d941778ea60822089c57919a900fe01f820b01e315842d085e2807f00fc0bb803f086a137a073c5cf0ef62e0201fc2d502264f0c07882bd01ce0ebc1d6828b03b200fc1af83e907de21ec4dc8307055900fe07381fd02260af41458609007e0bb417983dd07be0524303868d01920b745448ec2807f4f0c16381d901ce0ecc108911b098e0b4c06681fd02260af4145860905da0bcc1ee83df01921a340a4869105b6197430f88b5007e09e418a42ed819a03d2163c1d901ce0ecc108911b098e0b4c0668113057a0a2c163830905d90c564be88d48613)))) (q (q (q (ReplayFast.packedGroup 6 0x13e42c59111039a04443f78189002601749ca87e4830f117402c8187271a0cb21f5c69106021a3418282c7109e4372196c089060a0c049b584f303620cb4229864904d71dc407a41b1801203742314187a6d64e3402c845d0112061c279801904d610d400c83010d1a161c18280f50ee61dc41da83ab0c76496419d83eb03620b1c22f90f4830f117402c808908b607340c3811103120174279886e88cf3a94867837b21751196103830506021a340d88691058e4422122c5fb0bde09141844463820e0cb48a84461a31a3a7a22fd0bd06d63aa222ec88700b10afe2c185e683bf077c10380a51922330415f8cba881b10343ca41858c5e0614065445b9c260c140fc42c7860a0c04154c0ad0552116c60d4205840a0b1c0cd818d1cd10b1e1638f1088b719cc43b80ae87970f2c3b943cd879e0f341ba41239762048c22ccc81024a2e2a080c10106e9115e2a49189079111567ff900306b63ff2111c30d0dda088a166c0610599112627b85c50216043402e80b30922076c6c643c187824192222c3ab24950a262058289150510fe7718ee106f23b7a21cce2f026d000e00184a487df0fbc73944358cbe4522219cbe5105e32ea209c28300ce0062208d0d506f24362206c7070e0632a21f7d00307023ff21b1c06706d9036e10a80da865b191426a8453064f45340834315842a0c7a188cb7722dd08265fc82090f162f82104c20917f202d43c28bfa841308249b58bfa847b1914896422383c60c420bfc6cf0f3502c605888b915b102c605884a502fe0fbc1f483ed150e2b0411e8aa882ff16dc05884a509fa15b420683630fe210545668a991572210c41c8512816310442e3850f23122b340588a87065a34549bc88f114e2033c0078a990c42104c18a815512aa2b6434e82230d9e1dbc3d7817f13720c1c2a6855b1f21088e34e9189122e171c3b8852d0446463c1ce84c50b62160492c833d035e4272058d189159a171c19380b115520f5c2f1932b131a29c41978a98864f462420885c715b20c9c07d8a990bc6160c02c80cf024a08547f883331e3d0c9e8c48acd0822171c28786cf08660c248ab86f107da2b041938aa888671b3c38789170b8e1d5430185b30a9a178a208c5c70ec216ac9c0876515822a1c1d583ed0ee62aa420884a5231219f4566832715b110462e3876507da2aa41d5877327022a1c2d58ac10ec213c415f809f159a174456c440d8db61b9436f8ac10b5605d21fed0c3163e43121fdcb9d0f0a2e6a1fcc4ef0f450fce1ef8e6686370aac06680fb10fa0c6c8e743eb8b06081a1ecc8d922910f5619e800e87a7213499543d18a22400209dc13b1fd90f2e2a187748793171c07a43c7a00640041bc8ffc878b407429e8f7e86070c0c54e43c387222faa1e0d06306f2417a1d4c807216d00fe237803e874715dc01f43a18af600fa036c06d007d0e7e2b9803e872315c401f43898ad600fa1c0c461007d0dee22f803e86f3117401f436b88b600fa1adc459007d0d2622b803e868f119c01f434188c600fa19ec655007d0c5e10d831685bb19b416e4133843604ca197c21507e502e627980b8852b086c14a417d87ba05f2196d3b70f990ca600a87a88447088c2d5431b8ab61b52185c5c70ed10a561bd8294851f0cb41474145802a0512121c0a10dfd043e10a812307f60554087858f0751043e1c28243021e1c9c3b34309a2ae241c3b043039516085c56d40119522085c571400580220012171c4ef24de46ba108c3c3071106960d286b304221acc35886bd21090b3631f829785d6114a12dc387125909260eb81d904270c6c54c8215150d080e0ce81951e1d061e0e7818700b1080601f855f229221520ffc6cd0d6a416a0fac6c50d7242ba0ccc1991f4d07c63268641003101a6034848b007d07b63c5877f04062fa20d7c4e3007d06b60d686c90d8e415a0d6d09d0d9a41620d4cbe502ae330203dc5bd00f61e520aec1ed197505465f28cc1073e37b20a0ceb92032066c7b1412984b604a43558fe31d12066c79d41299fd63a3c0cd8f4082271af435f8fe280f301e48e4402f805e00fa073c18b01cd04060918125181503ce7a68ffb03363a6a039c3db00e503b630c84a4808707c402140cf90ce221205fc48903ea00fa00cc485003200fa04cc855007d01ce149872f03fe2a1201fc03f01da32aa01fc03f11ee0d34039803f11ee026410081a8813300fc47b835f266901ce01f88f706be101c8e880730aaa375c0a082e280e74ccc01f88f706be4a5c1ad82e2807f026494b80f300e615f494084cb099a00fa039c0f30b8602641af8073065e02fc14b80cf03a2044c4c8811d02020544248812882a31d540d74129880e076428f833c820304a40808ac2825302fc14b80730226264419781230359044e04c80cf03a215a41af83c91b82054419780bf052e2d3c0898c75070a057438087031bae3382089c57f0131033e04c835f080e01cc19780bf052e01640678ccf0b7e11e42748c2310be31d2067c0f302021e140674101869a0262079c09900e602fc14b80f307220b340a08ae681e703cc04c835f080e01cc19780bf052e2d3c66982c910be308a079c09906be0cbc05f869106d605241a34099813202d41e5936b0131036e09180da81330e4403980bf052e03cc2a384e90b7e333c6a88cd3070a048c04c80ed0702) (ReplayFast.packedGroup 6 0x54c2e385c902920e54361875d0102331a00bc1c500b2482405f827903e609d430d865b059a005c0858153001e1ab486341f384ea02fc0f99060802f133c44c801683e7187c13a861b03e613ac27988c305ba419a0f9c4f30c36187494981ed801e057e3c2815e83d7003c0af867103d1057e0af800e83cf0a8455841e5801e1e1457c415f8f1605d20a0c1410d5a04a20a9cfb7202e064c75b413f820e33ca088ce7306d63ff2082c0db02071b14355906881ef079c5cd40bf8c36187494984e10cb6123c0818111027e02bc0078013271a03dc0828bb918022d842df821502a6331c07a8ff518b21e4c05f8c330f921f1445b4153a52622a439082ad204d04fe270848f035e1b345798013271a03dc0828bab17ea016410a8fe882231e1432d861d0c36040c949800f271a04141de811111521c840a480df02670ab47b741118cb6186c30e810309c2003c082929301ee10ac08886df020d04461de843d22c21e1c391873b0352437c84b92471f59041e3c38cba820b004c270808900f24ccc08880da8207138424792930d8202bc250849f001e004c07b81030eba041408383bd011201e499981b10223160c43841078d821d74007938d03f64022082d38d002610c41cd88a90e420ef40a480df1ead040e00780f7271a004c5dc8c01020610c41cd838f11522d84653810f0149040e00780f718024e345dc8013198e03d410b81eb1fea1eec62c87c7017e0ef4331821d20120e6415640f7869a384c07a40bf9802380467b843d231202fa06dd0bb06d63a9205fc175180233cc6538bb9079e0cba056c44b0c724112048cf230d9a3c6a028c051277a4b0c00c40819ffe1084830407389aa0062009c721271a0bec009845b017e01cc330809101b5004e22d801300e602fc1828103173201cc18080bf060a306465c801305921efc3cb883b0ff21eec1eb85bb024a280c22d8be301ee15a40c58cc10b1a0204149832f0f0a06cc0a98c8f015a07b496a840f08761c044b1869318ce044448a8683065608b4115874b0b3a13fc1d3898b0ca61aec25e85ec81ef4e5407b4103869e086410d8b6a81ef004c05f807308b60c14180810305f603da081c105017e01cc009845b05c2041c0818b6a820f04140098081017e01cc17083f7055e1e1c91d8bb681b71e2c06d4105810202fc039801308b60c1418082e1185632e4104821907ee4e545d682ef01aa338a081c3170f16094a07bcbe3183233045cc8c4b062a07ca06dc0bf00e6004c18282e119e20abc05540bfa66613cc06a8081060202fc9d9868c817f4d4c099810701b602fc009845b060a04140fd80bf04ea00642a985510b8e1d4c2be85810026062c1828103073a0c2c14f83330de217a415980f711320882081c18b0716052406f8102820b041c08280bf08b60c0417085e9013a0bec09f82c7200904fe1e688e1084620643de894f03cd041605f8104826709cc06d4107817e02ba082c01308b60c140fd41039e463c9c1a38e4a81b73fc405f801308b60c149a981fa817f1e2c18282da810301cc009845b060a0c041c3838505f602045e580a5180e30e463384f301aa07946318315170217242cd833d035e0ff2040c2fb00260e1c04080d500e60c146608c4b0602306422d8be3002632c418a938d1731020617d808109e6004c1bf8305070e30fc1bb830519220cf41808c13017e2e3c4808c8b035e19d41fe40bf860a0c04609845b17aa004c10a831f01aa322a040c0810206115c2f24081a66613cc2c0808108ae103c1dd83b905f602fc8f388992326006205fc58101020eac186837300260e1c22b840f07760ee417d845b060a0c0422880db017e041407b82eb22de006458f81070bd207ec0d381af1d3d041e65b85f5015d041622880db0602041c26d82370f5902fe0098ea7034e401a040c30d06e60c148c48081124a45ec07a85550b8e02fc08185e0817f0fa42ae85550ab602fc319914909f2120a05fc281017e08ec27c8200810346241868013070e0dcc182825104ae098404080ad07d20cec19c813f0ea61d148ac86671c160cd2040c3050101036e2e4893a81230e1c009407388b60c14039832700e64e34009818b08b60c1418082e1070e1e2c0a7878101222f040fd8c0316da2054052829517ae4b5406d82fb11c1036e00982e105de04cc057809d09ee174425d4073a71a004c18082e102be0c1416d80db0026055c2ec938d0a6e116c18281fb0156332408280a5065a05d4039872119750cb61f488150fe210ca082c1570bb215d408781051062324206dd38d0a6e004c22d83050ed61dfc20080f503f602ac06d8783014a205465d415f870e0f340af432797ca0b6e9b58785015907261c681c88027035400941e5814a19d463141b188be43220c4c36f06c5004e0098059060202241c9818903ca4ccc2c581b109e600641308b1f064e456416d43278b16390420788f90eed0b6e18280f48363162c04481870726019c0d8911909e6019c18082db08a6118c32480d9101a0db216dc061064d06c6180887109e606c20efc2171759062600980590112061c0c4938d040d06262798059260e4ecc1f541878b062192088cc670dca32e2009d36b271a016400993330b06161c2c5830502220fec18282750732119419e81de82230e64103405d85b62e2a009c05908b60c04044845d030e)) (q (ReplayFast.packedGroup 6 0x3fda09dc00f05de0cf486640f180820cac2c1809b05920c9c060c08d0b064ccc99682ff0d1a25f4060409b8b060742020c32b057e02340b48583266603c426492fd029a4cc4010809b0aba0cc414581cb03a2130c1cc8263053e059c265813b13720adc91f85c700820c5c4a982c507a231520b3d32d0d2104ee0b383030275059e1d190628137160c999814d2662008497e808d02ce0e64145932d0d220c5c04d41678b06132404281cb02ce07740bb855902db171c135414d849e06d40e092fd011a01fc0b480850b064ccc14585630662130c157814d004a04bc44685c708621a4418b885c829b02340b481b50b06158c19882af0986074426581c125fa132404293330036077491f84310b8e03d41f0877511920edc0a68d2881e3160c164832f04da03c40b6832c81e3160c078414d804203ac0a6432f865e0e6c193c28b064d0cbe1958583011a0f04197856502da1eac193432f865602340b4885901ca0cb62188327865602342c183c726660c9c1ea90e4865709e400b808d0b061974130863f217e423439a90b6864f008417743178d220bbc8db90d2861718fc141430186160d04180430ba1860d2485c4305a1220de48464301859a0de485a42fb8476005c14042f391222f9a178c28304c2234a020c0410e721d0c783401180222a8a09bc55d026d0bbe1d1830283bf0f0c1c883a303be32e2175d0690d52419a16bc64908710b3686090b706b64332164c84b0a0206d494842c7a6d622b214acfe902263f9a13ac0131fbd05e624884eb22de129c8958d9102f22fda0fbce13082e4dac66340e78b4a178c021c3bb0086371c0bb4043877a010c2be817709d60eec21780130eae1d4c3aa831d05fe4874076822a808707dc13a8149052a0eec3a98755023e010c35280e6852b1d4c3488d7709e646da13ac3bb11f605da0fbc275052a4edc0fb83bc84eb0eec009915d02ed07de3a9875501ea0a5416381f7077610b4217827304ea0f546d88d950326347a163c7530eaa13d410e80f483ef0a549db85a5222607dc1dd87530eaa17fc88d82c70b02060c2a480f4858f1d4c3aa80f507760b1a14ac3bb09e60a542c28177058f10b4217827507aa383214ac5a503ee444c01c84f30042478c4158da5077a1d4c34891b705290abe2e481d712950a7e26488e485333eac86c853f217105ce0b982568133121c04c42959a4a36da149c18d1ec10a0e00b865c84ff19bc339919684f70cfc214862c843f004c313827e82ff1bd40bf418784f60a0c01e93bc82e706bc0074169a5fa05cc1c9818702d2399c218825f0b2905a62c185e7052a061c042839302d205cc07f817705260f2410f4293910e00842c1828b078e0c0c14983a32199087e261923f043e471214ac58302e60f4a149c88707a903fe1c9801704c203fc32e4261802e452212bc2a715b20a6c57a80b505422bca129c2a703ce2aa2128c0170eed08de20a896283cf079c05a829b156508ce38d80ed2015027e5798a8f013e2ac2116c21300b108ae16e868d21bd088629192d2843b003c3bf821c81030f741ca885f046a43ac0148080843b4c3c0b182f315464edc02c91530a922b541bf8155072a3e6453685ea81b7036c86242179d2642341c090928413004c41f42018402069c0ce8e4c84033a140cd8f3481cb021407241f3802604320ccc02d1315030686790d706f242ea05fc73b2129005e0cc842b018202fc00b84f309d607ca0ccc0bf0182005c27584f30e7606640f9c43105fe0b720ccc0170c364252060c61b0c3a4a4c05f84f309d607ac060873b0855030600b861b212a186c30e9293017e13ac27981ea817f02fc00b908f0c3a02fc39d90c8815b1ab4830408185fe4c52038c27704ce0ebc1d582d7099a111200fc1bd0142465200bc01f002e01c40f9826504f2186c752904b200a011c210806d0992436a038c1f304ea09e430f861b0c3a4a4c0568081206642f485d82990d861d7461980711ff902b69498e7d1d523a9414c86c30eba30cc0388e728103196c30e861b0c3e07cc00b808100a64a4c306837b003e40ec867842b005a4014210806d21b613cc05687cf223e18d42668efa815b3844707800704663d5418c8809236d007e00b801f03e5020613282752096413481482990d861d749498c331fa201c64618421198d01b635b82f0803f1b0c068401783e6099413c80bf0c3e186c81a8461002e431422387cf223e466c74f9045216a011c9138343015a14dc32f87072195005e00f80170c3e02fc81a82790c3a482474f90c91e9e164c7d3404b808e01147c3401f8c3e02fc13c8461206a07cc132861b0cb6007c86090c51d3e411422387cf0faa447c3d289bb218e135477a804b25e218dc865925b0331007e8608e9f06f642d200bc1c5002e01c4036861f017e40d40f9827908c2186c86284470f9e447c13a801f04ca381474f9045216a26ec31a90c71dea134c92f406d8c3e02fc81a81f304f2118432d861b218a111c3e7919b00b2163429b826504f202fc0368ead1d06014c056406d8a6e196c05f826500da02b485a40718c36123a00bc1f304ea09e405f861b0c3a482400b85a32516020200bc61b26fe0714904861b017e09d400f805900e2005a00fc7550ea6007c06084aa80e302fc13c80711a3502060e2805901023aec7dc8193203502060e280590a4e) (ReplayFast.packedGroup 6 0x19c10f8023271a017203dc39b0b0e162c27980d5038e160c10c82cd086a0a0c17382c700461dc403d405d8b06081c2c3815d02c202942788cc080a34e3400380bf0b1a020c9e180510e66016427985e50222171c34881b10eba04f410a805c8107001c2c680510e66016405f84f301060e7419b88ef0bca06c42e4875d00ba044410a80b90279020e00984310c9e014e749836b21190146003830a805b3a1c1b5905e8047008c2798013005a0694039810a805b001c01184f300260b34141863f0159008e00384f3005a0144023827904c20a0c84f90df2782008a028c02d00a21b1c0254051805a001c009827904c20b3414190df2782419c35c81f50e524432025c0130d9a4202023c4f3002641c436490ee805b1b04003936b0d2200b4018c6c3006100e602d8899106500c627980130d7641ba016c4f3002609e413082cd05fa040c01686ad211e1ca483a402da1421ca487b40078116067c2c5858501b6001c01c801309e6042c1de804700963a2481a81411caa00b4028803109aa09942238ead1d061f3c31c80530f1d012e00986c51d0d011e2c583bd0b0a4e3405b4039802613cc1de80830072011c9c6804b00a202de06f8e5080a31afc3628eb4809713cc0098e4d1d123a2c35e80de808f13cc009826f26d61a4407982ad005a1b141008e6e805b3a541658e74800f162c1de80db0b0a13cc0098007010600e4016804b04de4ef410d936b1f8e1b14023404b8b16161400384f30026020c01c810b271a00642c583bd0b0a13cc00984d5034a4dac023c0df0d2201161568f568073004c279810b0292052c08a8c150b923f1c028402d800e162c1de858509e6004c0168f1b03423f741378295271a037a016c58b077a004c0cd8f36800f162c1de8007033e004c016819b1fbd00b60098f36800f001c0cf858b077a036c2c2802d26d616143488f56805b00b405280df024e4ec47e387d9054500b60cd801309e6042c36286bf040a40d40a090150332099426a804700923f4a003c01309e6042c0f9858b077a036c2c085850072001c016819b008a1b1481a814103321354024900c808b0ab49d880de805b0ef402282ad066e00b2022c01309e6042c36290350282066426a80491eb500b605286e502b9001e2c583bd0b021614009902b000e02941568325066e4ec41088f1a800f00b400984f3021604a426a80450092262c3d09179000e3cda022cfe103363ce201cc6db0026052401c80d3029604540eb85c91f8e02dc46f852b055a012c815802d049a1f543d2898b008a01247c78d852585093630a919704fe19d444d404b89e61b1435f903506420664022804b1f3a09947da4199805a111c3e88198843708147a381a71e4508160cd81a11fe503ce73d80f3033a396a06dc5850b1613cc06d93530291067e2c58585271a052206dc0db011613cc0f9819f04364dac045858b049a08141ce836106b21dcc07a421b811616042c584f300260d34987810b040a0974224809303062314065419f811616042c582090142081206dc58b077902fe05f82bf01b502fe15f819f057e119c2ee84f30436160c2528587200a0b3414182610ee217ec2f790df053e0c241cd8e2f017e437210dc2bf08ce1774279832d059a16341418261043617ec2f790df066e1bdc39190dc865b15f4166828304c2190486f877101da045c1c781dc856f131c43440658bba0194149832b03160ada15fc2bf0616435a15fc2bf1d490cae2618104864f202c28642bf868e431427983d48527177490584c309d6041402c85872371067e86b8ea5070242ea099c68d200a01640a48293040a04cc788819f01be0afc7de84811f82047c36580131f2504ce02c818d032a3d2c13c8f690d8e1a440994293a02e0a4c7db4317a71e218c3aa85b2860309cc3a28f4484c7436400e90cb06b642fa00ec30521b2402c279818b003a42640ca819d06010076279827304c609b4836904f207a1b242108613254e3bf48e180331dca00749594305a1b242fc1c08eaa86033ebc25c8f5884930ee41d8842d04910b8e31d84c90c1e0b3426682e285d7432c173ceab06d642fa168c2eb0d861adc86d42cd8c760a0a10dc5ef0bf6268c18480f48423086c0fd41d584223f1c0ea81fb0ce205ea082c5b30bc6010e1d98042815b041486380db020a02b214bc297089e4b0c282858c8597067472a421b83ee086c055429f800603b40b5829e85934184832835b20bd0b160cd818d1cd50a5e0308296857f037c0d7849a85730ab406f8f64856f046415b41df853e077c86a414d829a423215bc4cb0ab221e2157c3a9055e14e429d8fae855f10dc7d242a986020b3210cc01324c218c40854211842225f410c82a88427084c4cb429f8e0600420e0c1c10c76178c2e3863d04d5070631e82d105fe09dc31e8dd7038218ec0098609265a22b425284670e060fd20eec31d080644520e0c1c10c7a09dc75541c1838218f41bd90be838318f486a416985ce2a5209cc691236e04e20b3c58308fe179a0a6d09308820c12078c1dd0571010619582bf011a160c999804104be03c426492fd029a4cb417f846b230a132c0e8802107aa03240b383a315ee070434a81690f4e3b520e0c68d12fa441a0b4c68d05961a541fa8f0482cf414487e82cb1e01053613985832666008497e808d051604ec1ea901d0e8e))) (q (q (ReplayFast.packedGroup 6 0x71c01f871b04961c6c20591ed1126063c460403f811201c4020803f094a0f5414c403f8082001403f8ff500ce0bd402d883309961a8416f8269011a17bc2fd807f0b0e070c0e385dd007e09141f6935f07e21bf2046c0690792178a038c005011201fc01082cd04ee09c4133807105b203141588b1f05a2003a03fc00500d23fd41e485e4800b022400240118022003a01fc06901e9001603480050556045a002c07f038e161c2b48041000a023403484a5004201ac00783d5060613f406a817304ae16dc01f88251072144c069808300231dfc00840d38e76424a041c261059a1dc203fc5e300820234041836f00fd020e04685c30bce01040028069094a008404184c909961dc410781de8107010415784a480ff010425282af011a170c02080050042020c1c9807e810701a402084a5011a170c2da85e709c20014010806b03960474041816b0606003c1c484fd0a2a20f4414833d007d020e04685c300820014010807f80d21c6c21a82ab027501062c18041265611044854005811a00141c98189000a023407f8083078d001604185e7094a023403f8005086a0dbc1e340058bce1dc4264800480ff129403f808d05821c6c805800500ce13248be84cb078a1cc44294083838e020c04dd00b0e5e3fc2041c0c7011a020c04d85dd00d2071c0e1858700fe021401080d30cbe215c6978ff101ce0c1c13480eb022a08c409486fd025b1cec80441298bf6142c28e828e822b190c38e84c50a1621ac18b40eb87e208fc1f283b5077e0f2a073c58700d23f7c20e89b901d6228a069c0c70106071c0e185870ad201a42528021081e10ec38680d31fe23f7c20e89b9150e091c39d835081a717740e3858704be47141b383130a1a131408240c780d2045a041c08d0106115404dc261059a03fc3b88232810701fc046806906de20cc0b685e48103044418580d280d304541cd930300d2162c2c3808108124eb4128939b0d2246dc1ef808309d61a344be91090e8a42c2041c5e50b8a05cc346897d21e9020609683f3025204b408a839b2606031c07380690b160204218809b04be05e40414129822a4c0c06380e700d2162c040812f02f204bc03480810b1604b408a839b260607cc4be80bf037a04a2097c3f3025b045498180c701ce01a42c5808101da1c6c6e181790d1a25f486f411587364c0c07380690b16161c0408345022a1bac3a985c706be0f8c21683b9025e0d1419b862108620bfc096412f9ba20adc2f2412d8b8e1d4c06a868b048a199430283270b6504561cd8345066e188403484310b0e17c417f88d081f303540b940c780d202042e48003276e4c3c8a98355025a004c27981c3038a031c085805f030d039e20280690b0e039c988939f01aa2292073c0d501c601a42c593110d1a25f405f81c71aad02f61d6899280d302f4998808100d24ccc1cd81d1265a039c8c28dd70bc64eb49cd869704ee197c2e183df0d120b7409c40e7a65a074405e808126664cc438d80ed05fe08aa05ec081266612949988003274e039c0e880bd05fe1a3406482dd1dce027c3bc87a681cf4e9c0409333094a178c9d683f30b86171434891b70d1a0b7407340f18f0a1dfc58340bd8722093408a409b88060da41d68e6680d30fe407885e301024cb404d85c300d213248c280bd039a0b5c89640bd81364cb40408397116202f2078c0990137026c99885e709de070414140e7822a440a060c4ef04c1026e18584730bcd02062c180810136093c178409b8102059c2c1844d09de120a040c39b08620204020844101360302040c39b010102f634880bc8103026c2c181cf039a05c4073812f260e4edc99980f900d202649cf84cb076e4e6404080c881cf160c0e680f901ce1a4409b809881cf160c0e6817101ce170c28080f10261039e2d280e7265109362e191ae80ab015401a84b92386083a10cd1c3011e083c00a924e81cf0ecc07342118a0e140c2c64207800e16320b7c5c702de455a102c193031a3972100ce6d03363c520fac5810afa13cc2c68553003107ce33d8ef10e2d07963db8a86833f0ad40cf41a1882242fa0cfc8b304a506669db933305de43343a283992121065e0ec831a822304447ff418f8e36190c38b86d706cd05be1d5877281a7034c739416182c2063c7d2818d1ca5058629f8fab07023992051cff11e3e028c49a414b859e328c0aa8bfe81733eac05c81a71cc902e67cd83811cc5028e0c88f7680970fbc051819d042d011e0cb80b91f660d1c7d8403180621b1c360804a806300c402341419f4e39941b58fa4825310c412f8128827b101c0c141298b2a0c72051c0a302523d141f781a71ca104a6021847100c9048e0918458824f3d7c3648f3a82470c640938122822b15b40f24103827a0bb410a8b870dbe2e2a079ce651f560d1c7d340db9522085455140d39ffe0d1c80140b986d60e047da40b783b24a5c263810481071a344be80be805b13cc009802d20c101ee27980130591014e2c584f30b06020c10c80b700f610d404480530e5e0b9a05bc07b0b1613cc009808301fe005c044816f02ca0a140f9810b00761fea041c07b0112160c2c584f30026104a03dc5870b06162c2798013038e06fc0f9810b013a03541cd807b01fe0e3400c806108a64e34163802300b901ee1cd85870b1613cc0e381f3013a160c1cc807b0032) (ReplayFast.packedGroup 6 0x6447bb88e9003e077447f835f026a04b200ec07700220bfc02185dd006e09cc2128395071e00f400e854b252d007600883bd00ee17742c684f3030600742d4853302b61dcc039401d802201dc1de804b0086177427985b3094a08440b0921d0039012e0ec8183056500f600883bd00ee010c2ee858d09e6129401e925f0da6075c121807f1a0a3e941c08faa807b01dc27980110b1a14a41a28063017e12444be403780ee00441de85dd0b1a00dc02585210079018e256868c807b085c03b83bd032a02e4031803d253210b418e813c80c70a0405b8062806f01dc2798011077a092417f858d04d200d401b8085003e0d7c275897d0d1a42540ce8f68810b080c05d8f44806f01dc008858d05fe13cc1de824904d200d401b819d060100de03b84f3002216341de8249006a4c3c4988f451db640c40c681e11f320dd400f829d06be4254275868c806b010c00884f31b4a00d4294925f236612bc8a98144805f00442c68077001200dc1f7802f010a0344279815e810b177400884f30962084c066887d113a356a01bc07709e617740088009006e021c02a821900663b1c06a8084810f01dc2798273006e3fc425280110b1a007c0438f77077a004427981570322020478f8815028a3692043cff1008600440eb83530962193c07a80a3101210ea01bc0110b1a13cc01b8213096207b201bc8ff005f13cc08b400980ee13cc1e0802f002216347ef80870862002443a881f006e49341098117055603ec1b288e8801301dc1e084f3010e10c42528fdf00221634017800900ae08647c6821309620ef40ab8080810f0f0400883bd005e021c04480571f1902260438077078200bc7c6801109e6023c47480a1071e0d7407d8116810f0f047ef818d20ca00442c68f370a521cdc8354081829e0bca03fc15700fe056405a8080810b003c12b80850f160792042c77f0f161e14571889d02e902060a5878517b101fe008871b041a098a03bc2a90022428a039c0ed00fd01c60ae80ab0b5a4754092815080df003c25280ed125e1ad47e2405f87b6331a015c1db010e02cc015405189e62b22011c88900de02940348149166a048c5c5805115921a44795802300bd01460348051166901be052816300ed014610a8bd3069a2b22011c4f3002601a459a8c810af2008c0a4805102460242011c01317ba3f1c346852b181e008c172907a80bf30f43bf8ff519110146081834d236d00ee2f285c900a200ec1d683b5085e004c064931115550146980843101920bdc555403b8bca172406285c30bce01a402c93b3012600ec1ee842707be01bc348914d019600340288071030101469d985e50b861a442e4806900b202040288f2b01220ab2028c5e50b861724034805927660404091849b0cee04ca01dc05f0bca172406285c300d24ecc04980730192032c0a3803b0d1a0142040c103058a0b4a028c069002617942e185c90bce01649d988ef072a24240288023057101fe102820080e717942e480c526222aac06e80a7002610bc20185e50b8617242d385a100d201642f381b704ba4ecc03488ef072a0af408d818300e30ddc2a981b10206044202fc5e50b9203142d3825d00be01c403983df054a10ba039c0c901c607c4482916680e3100c76b867e80cf0484039406580ca004c12b4065815e019c0388257086209e403280311bf61a32038c257010a02bc033806900b201c439093330b1a0194041808103ea01fc0c980f2810b02bc033806904ae225c39080650b02359492a868d07ba081a03fcd430d9a1b2475a40799a7e207a03ac06700d201641ca88ef0292126c1d2405380a601c6279825680cf02bc3c581e9196901963bf878519dd01760dd800480b706d400240538022179a020c0410d6a1b1c8414041a0de1abc839402da6660046020936b0082171c2f28011005a01042e3858b00d205dc03a85870b06062c029805b03b205ac0cb829301da1c6c182405387de36a403240118b0600b40dc80412762171c0df80750b16161c1418261002e17ec32080830612014c06a824507da1d949e082351ae60fc423b830f0472125407780110135014e9d980418b1601a40bb80750b0e010402984f30bba03d4041819700b60fba029c1b7008201d42c584d7059a0062020c02d0b16160c034823d24b609aa016c0750b16010407f8283059a098400b830b0bf61904304805d002613cc02982c7005a096405682eb0282411486382c3069501762c580410106031a020c58b00f2017403f8da900d2160c27984a50bba161c020832b00e2402c03388eb0f161032033c58300fe017403c8da9008201a407a805d0bba160c2c3858b00fe019c8ab87650c42130c03a918f065608840e486fc80cf019c2ee83b106e201c419540418992010203fc07900ea162c1f7407980d2160c02e84f3094a01d42c5805b02d60aac107829f0e36132c182405d80ea006403f858b07aa02142c5858300ce01d40348013021a01e4085809d08a620cc06c82c7034a4e3434d805c810b01fc2c583d50b8a162c2c19191094e019c03a8013015201e434d821e80ff430c029858b01f101d60de800480e308a400a938e80b7161c0348021001e0044181878b0f0a02c40ba40418876177426184c90ee208c403a403f87221292002c07f09de01fc2758004802301a40084005810a00147fa8041011a)) (q (ReplayFast.packedGroup 6 0x17fc10d4027a5c6489a011c023004b00b41de4023832613cc7ff401d89e600047568013005a042c806810d077a064c0cd8fb10bfe3d6a00ac001002a004c279810b00c2043412e9333005a00742e2802b052e02ca00ed32f002613cc08580e1002a13540869333005a170c2c6803b0aa21dc40fc4015801a0b3427982d4801b13cc00c80018e420034000802d077a022c999800300d613cc2c6938d276615a407a80f7027e00540d9898d03f500561e7805e801b000401683bd09e64c0439088a9271a4ecc0a480df11de0112000c02d077a022c2798013001a00c43368001002a1c8445481b704ba4e349d98733057a01940d781270f0a048a00ac0132666022c00680310cda00042798003035a05dc9c6801500821c8403d92730072171c2e28075005206bc8d1401589e61b2436690c2801b000c279801304f20b340ff90570d6e4282005c0690779000e1b98003001a4624005802d26020ef41c3837f05b63242005c00325fa002a008c0112659002e0058011265a1d1439d8747001601a40088003001a244404190ff0d220a2c0cc901c80170ef4001800d23121d1c3a2837f070a007405a80150576008c0b18dd70eaa0dcc2f385810aa215542a68083008e370401281fd23fe002c68e402582e6006403c84428047375c2049185231214dc1b984ef01063734262802321ca0c8c04c885720a1008e2a685dd085a0ec40824015802a1e1405289291885005600a8c60803b000c0069189019d00564948c44801b003400e877f002a007e1b9806926020ef41bf8ad4803b000c1b9800d0efe005498093c3154600541b9840322aa00343bf8069077a0e1400193c3260203c45488acb1ad20cdc95b8929156611ac18a8af5062209f2006c01506e64c040074003801a000c00a400d80061cec397837300d24c041de837f070a00742019155096a1dfc3c2800d06be1524644400d8f0a1dfc03483bd01b612940068b8d16e22ef495b881508d615045d9400d8efe35a400f849d18222f1440a85d902ae0034617401f8efe0f5c01180f115f62054565401d80d20ef400e8ca9014a328c44787790bae329c1af8815059e0034650401d8efe2b52001c01d000601a41de80b506fe0e1400f87851bb2318200fcdd90149000e00e8003003e0df41c3878b1675007e00e80030c9e007c40a82370e761cbc1de837f191e2f5464680d70bb200345c7938d019d007e1de838706fe324c3c28c90800700743a3873b0e5e1d141b98ff50022007c20f80030ee205bc1719100800700442e3802521fe1b3c38e8649235e000a012c5c7235e0f6200fc01f0022440487f8d2f0cbe38e436785c30e3a177c324802509ea000a012c02d00221a1c0f590fa803f00b400880830f32007c3b8812103d6437a00fc0110f32014c01684a5004234bc32f863d004e1a1c11386cf22060134277803509ca177c87685c3006d00763a3873b0e8a4b5421d801d005e3fd400f8011005a008425280250066177c2e185c50d22014c87f90ed0242440c01bc6c10942029409f84f101ed00ce06090ff0d2201342648002804b00b400892d50b8e03f418389b920f246bc130401f9fea00bc012801d081e4b543a2801f01fa23c4996936b04260c1c4dc93b31fce11ec130402f803a4b5420787470e761d144b1830d005e004401680331fea00d41b984e50ffe433201ac307137241e43ff907c80674c1c017c025003a103c4b18081061a10ec96a870d0e8e1cec3978373077a0e1c019802f007e1c343888035081e258c6638cc103522e6c0fd8c4d0b8200dc1d8803c807f1c3434c8225049605fc11d827b05f500f62e183ff1c02068c3e484fb0f7a4f241ab81e2806f1c4434b8222806b0c340eb83e70286149471e86ed048e0a343354033810205d43c28107198206a427e85b90bb215140068843173620e41f393bb023a1d42012c01d02d6009411b83bd070e00bc0fb800e805f1e140ba402582d600747098025070a0e0c5384025803a384c052878b1581008e49388e6803f0ef41c3838504821e14635401d80d20ef405a83850a9202943c2801b80a2008a00ac1f9022d003607488e680134dac0ea400582260a543629014800701dc27984a5078e0e4400680151ea2006c1de8009013201740a6841b00ee13cc034800302d600140b28057002a0b8454381e1087e00cc0128093012a04244dc8247003e4c14181401b801a005404c800900ee13cc1de806900060174002814d0836007435387ef003604649488303150e007c0f08329018610fa00fca8702562b0200ec009013201dc279800d077a01740a6841b000a000c0348acd150e078421f803301ca03bc049809710fa137c57187d30e120682006c01501320024170807709e6062c00e839f029a3d440c68fa900ae023c006804f073e3d4404c818b031a3ea402b8875228600740a6826d0716047c0cf853125224cb431086f8802b026400482e100ee13cc02d881f09720054252839f003e01547d48157001e24bc44f8a9902d20ba41448a92803f026402d807709e6207c9828d3e802b016c1de40098012005404c8273029a00543a290cd00ee13cc01f401d835606747a84015801201dc27980110b1a00bc17f801d07de09cc134801f1b4a14a401a80152366075c6a7401f803a01dc27983ef04e63fc405e825f04d200441de8f1f02fa) (ReplayFast.packedGroup 5 0x1a0004001800900262c1c1f1831d0002000c0048013160e0d7c55180d500d2016456a8155000a003c00f8345265a4bf42c0833d00162b2c9e0810f05062a440038faa8017000400180d5001201a402c821d01b60e547f840038012002c6b480010012002c0b180b5001e1e1400080d501921a344be809f00060e3c76e400b800200240b180b50812035412b800f0016079c4be868d01923fd40098a8f157a2b4c04f81d307ae16441438d410fc235d447d801a801735bc004c00100162b8c00a80110002005400580b115b6013440a8ff5156a035402c83a104b64bf4252800911c64ecc47f822c8013000400580b115b6205456080d504ae003c00b8a870b7e082c18f8a9900122aa200bc001001602c456d8815158234544788a99081e1d245664015800207b2009c00105410036000829a801700041534005800203b40024007800e24aa004c5c71139001e0008020800b0014000800b125e000425240058002001c38d80690306367c6ce800b000a13bc27583a11f7e163417f822b066e1bbc1a2400581aa000438d806903063eec00780050d8e3f0a003c00901aa001a004c06903061c6c2778f97083210c40048279059a0c2c1328e611f8a01b47c5400980023f0c364800e800f000403481830e363e5c7dd80051f861b2c00740058e3601a40c18fbb000205cc32c8001001e01a40c1800b0e3601bc36686c11f2e437c17c91f6800313cc01280010026042c002843b09aa07bc00b8018800b004c27980010216009c01293b30e66001445692f900ce1c743b84005803a005427986fb005a1ccc02c80272766001c2f3856900260004085810d0076008c0c18029005a016400e801509e6004c006815308ea0024002402383f621cc01140298e6613cc9d98007003a004c000810b021a00ec016805900521e140bd40298d9a09d2013c2550029009639984f3003a004c000810b021a00ec0fc40078e660054009807d09e617247e3885112761a340034023829601c200ec01501160822006c4f30bce007400684f3002a120474f401d89e6179c012802900460074024806b002a00b427980130b0200ac01a93530e66042c086802f04de40d48c68031131617fc3d0803322f2009c1a18185052216248ba822e806b00ac0128029004600740178034804f01240138014806b00542c28581009200b4279826f231a262c3cf911f006202840c183430716489c8f180339e62066c7ea403189e63e9a017c02b04ca00a2015c06b09e60062014c02d077a008c279802b034e00a47bd402b89e6008c7ce802980d613cc009810b021a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28098 : (runProg 6 (evenMask 217) (s28098,get4 s28098 0) p28098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h34 h60 h64 h80 h84 h98 h103 h112 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R (R Z7446 u34 34) u80 80) u98 98),(R u1 Z3 1)⟩,⟨Z733,Z4528,Z733,Z733⟩,⟨(R u29 Z1569 29),(R Z5308 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3877,Z7673,(R u84 Z177 84)⟩,⟨(R u84 Z1039 84),(R Z4753 u8 8),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1864,Z5636,Z1864,Z1864⟩,⟨Z2777,Z6809,Z2777,Z2777⟩⟩,⟨⟨Z395,Z4094,Z7821,Z395⟩,⟨(R u84 Z1239 84),(R Z4893 u8 8),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2110 109),Z5954,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z7152,Z2999,Z2999⟩⟩,⟨⟨Z560,Z4247,Z560,Z560⟩,⟨Z1425,Z5116,Z1425,Z1425⟩,⟨(R u112 Z2273 112),Z6246,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7302 u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7471 u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4575 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1626 64),(R Z5469 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2553 113),Z6573,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z268 u8 8),(R Z3983 u8 8),Z7708,(R Z268 u8 8)⟩,⟨Z1119,(R Z4782 u8 8),Z1119,Z1119⟩,⟨Z1940,(R Z5689 u120 120),Z1940,Z1940⟩,⟨(R u103 Z2832 103),(R (R Z6841 u34 34) u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z466,Z4130,Z466,Z466⟩,⟨Z1322,(R Z4962 u120 120),Z1322,Z1322⟩,⟨Z2166,Z6014,Z2166,Z2166⟩,⟨Z3051,(R Z7193 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z579,(R Z4355 u120 120),Z579,Z579⟩,⟨(R u29 Z1472 29),(R Z5153 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R Z6294 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z7350,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7558,Z88⟩,⟨Z936,(R Z4660 u120 120),Z936,Z936⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6666,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,(R Z4016 u8 8),(R (R Z7741 u34 34) u98 98),Z293⟩,⟨Z1154,(R Z4827 u8 8),Z1154,Z1154⟩,⟨(R Z1976 u98 98),(R Z5739 u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u64 Z2854 64),(R Z6902 u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z503,Z4162,Z503,Z503⟩,⟨Z1359,Z5005,Z1359,Z1359⟩,⟨Z2210,Z6083,Z2210,Z2210⟩,⟨(R u60 Z3068 60),Z7234,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z605,Z4422,Z605,Z605⟩,⟨(R u93 Z1495 93),(R Z5218 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6374,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3455,Z7383,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R (R Z7644 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u84 Z1022 84),Z4731,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1828,Z5596,Z1828,Z1828⟩,⟨Z2705,Z6766,Z2705,Z2705⟩⟩,⟨⟨(R u103 Z335 103),Z4055,Z7769,(R u103 Z335 103)⟩,⟨Z1201,(R Z4857 u8 8),Z1201,Z1201⟩,⟨Z2030,Z5788,Z2030,Z2030⟩,⟨(R u60 Z2959 60),(R (R Z6994 u34 34) u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z536,Z4203,Z536,Z536⟩,⟨Z1402,(R Z5052 u120 120),Z1402,Z1402⟩,⟨(R Z2237 u111 111),(R Z6175 u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3205 u128 128),Z7267,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z682,Z4471,Z682,Z682⟩,⟨(R u93 Z1529 93),Z5261,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z6444,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨Z3527,(R Z7425 u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R (R (R Z7450 u34 34) u80 80) u98 98),(R u65 Z19 65)⟩,⟨Z750,(R Z4539 u120 120),Z750,Z750⟩,⟨(R u93 Z1583 93),Z5434,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3881,Z7683,(R u84 Z184 84)⟩,⟨(R u93 Z1070 93),(R Z4758 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1869,Z5652,Z1869,Z1869⟩,⟨(R Z2782 u120 120),Z6821,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z402,Z4099,Z7834,Z402⟩,⟨Z1254,Z4906,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,(R Z7173 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨Z1440,(R Z5123 u120 120),Z1440,Z1440⟩,⟨Z2283,(R (R Z6254 u34 34) u98 98),Z2283,Z2283⟩,⟨(R u64 Z3279 64),Z7329,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R (R Z7491 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z883,Z4587,Z883,Z883⟩,⟨(R Z1653 u80 80),Z5480,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),Z6586,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,(R Z3992 u8 8),Z7716,Z277⟩,⟨Z1131,(R Z4802 u8 8),Z1131,Z1131⟩,⟨(R Z1949 u34 34),(R Z5704 u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u64 Z2842 64),(R (R Z6845 u34 34) u98 98),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z477,Z4136,Z477,Z477⟩,⟨Z1330,Z4977,Z1330,Z1330⟩,⟨Z2178,Z6030,Z2178,Z2178⟩,⟨(R u60 Z3056 60),(R Z7197 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z583,Z4364,Z583,Z583⟩,⟨(R u29 Z1483 29),(R Z5161 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z6310 u34 34) u80 80) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,(R (R Z7355 u34 34) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R (R Z7591 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R Z960 u20 20),(R Z4679 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6748,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z297,(R (R Z4035 u8 8) u120 120),(R (R Z7745 u34 34) u98 98),Z297⟩,⟨Z1165,(R Z4836 u8 8),Z1165,Z1165⟩,⟨(R u103 Z2009 103),(R Z5749 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u64 Z2858 64),(R Z6939 u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z508,(R Z4174 u120 120),Z508,Z508⟩,⟨Z1370,Z5014,Z1370,Z1370⟩,⟨Z2215,Z6118,Z2215,Z2215⟩,⟨(R u60 Z3072 60),Z7241,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4434,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R Z5231 u120 120),Z1500,Z1500⟩,⟨(R u112 (R u109 Z2359 109) 112),Z6402,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3462,(R Z7399 u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3801,(R (R Z7648 u34 34) u98 98),Z139⟩,⟨(R u84 Z1027 84),(R Z4736 u8 8),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1838,(R Z5604 u120 120),Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z6774,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4066,Z7788,(R u103 Z342 103)⟩,⟨Z1216,(R Z4862 u8 8),Z1216,Z1216⟩,⟨(R u103 Z2057 103),(R Z5803 u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2978,Z7028,Z2978,Z2978⟩⟩,⟨⟨Z543,Z4212,Z543,Z543⟩,⟨Z1408,Z5064,Z1408,Z1408⟩,⟨Z2242,(R (R Z6194 u34 34) u98 98),Z2242,Z2242⟩,⟨Z3209,Z7278,Z3209,Z3209⟩⟩,⟨⟨Z694,Z4491,Z694,Z694⟩,⟨(R u93 Z1533 93),Z5267,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6460,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R Z7429 u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7458 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4547,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1593 93),Z5442,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z6552 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R (R Z7690 u34 34) u98 98),(R u1 Z195 1)⟩,⟨Z1095,(R Z4767 u8 8),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5659 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2786 u120 120),Z6826,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R Z4917 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z5984,Z2152,Z2152⟩,⟨Z3043,Z7183,Z3043,Z3043⟩⟩,⟨⟨Z568,Z4328,Z568,Z568⟩,⟨Z1445,(R Z5134 u120 120),Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z6266,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z7336,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R (R Z7512 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),(R Z4607 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5495 u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2587 49),Z6594,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,(R Z4002 u8 8),Z7724,Z285⟩,⟨Z1142,(R Z4811 u8 8),Z1142,Z1142⟩,⟨Z1964,Z5719,Z1964,Z1964⟩,⟨Z2846,Z6850,Z2846,Z2846⟩⟩,⟨⟨Z489,Z4143,Z489,Z489⟩,⟨Z1348,Z4981,Z1348,Z1348⟩,⟨(R Z2186 u98 98),Z6050,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u60 Z3060 60),Z7219,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z590,Z4379,Z590,Z590⟩,⟨(R u93 Z1487 93),Z5176,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z6328 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,Z7362,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,Z7612,(R u1 Z103 1)⟩,⟨(R u84 Z971 84),Z4691,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1809 103),(R Z5547 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R (R Z6754 u34 34) u98 98),Z2628,Z2628⟩⟩,⟨⟨(R Z321 u8 8),(R Z4044 u8 8),(R (R Z7750 u34 34) u98 98),(R Z321 u8 8)⟩,⟨Z1184,(R (R Z4845 u8 8) u120 120),Z1184,Z1184⟩,⟨(R u103 Z2016 103),(R Z5770 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2927 113),Z6954,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4183,Z512,Z512⟩,⟨Z1383,Z5020,Z1383,Z1383⟩,⟨Z2223,Z6142,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7250 u34 34) u98 98),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z618,Z4447,Z618,Z618⟩,⟨(R u29 Z1505 29),(R Z5243 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6414,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,(R (R (R Z7413 u34 34) u80 80) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3854,Z7662,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1031 84),(R Z4740 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,Z5611,Z1849,Z1849⟩,⟨Z2748,(R Z6782 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z346 103),Z4075,Z7804,(R u103 Z346 103)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4872 u8 8) u120 120),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2063 103),(R Z5839 u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2990,(R Z7070 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z547,Z4218,Z547,Z547⟩,⟨Z1412,Z5072,Z1412,Z1412⟩,⟨(R u60 Z2250 60),Z6216,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7290,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z718 u80 80),Z4510,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6485,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,(R (R (R Z7434 u34 34) u80 80) u98 98),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7464 u80 80),(R u65 Z27 65)⟩,⟨Z783,Z4555,Z783,Z783⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z6560 u34 34) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3978 u8 8),(R (R Z7695 u34 34) u98 98),(R u65 Z232 65)⟩,⟨Z1108,(R Z4773 u8 8),Z1108,Z1108⟩,⟨Z1927,(R Z5668 u120 120),Z1927,Z1927⟩,⟨Z2828,Z6834,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R Z4933 u120 120),Z1307,Z1307⟩,⟨(R Z2160 u34 34),Z5996,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z3047 u124 124),(R Z7189 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z574,Z4336,Z574,Z574⟩,⟨(R u84 Z1453 84),Z5142,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2304 45),Z6280,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3337,(R (R Z7343 u34 34) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R (R Z7525 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),Z4618,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5510,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6630,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,(R Z4008 u8 8),(R (R Z7735 u34 34) u98 98),Z289⟩,⟨Z1147,(R Z4820 u8 8),Z1147,Z1147⟩,⟨(R Z1972 u98 98),Z5732,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2850,Z6859,Z2850,Z2850⟩⟩,⟨⟨Z497,Z4151,Z497,Z497⟩,⟨Z1354,Z4991,Z1354,Z1354⟩,⟨Z2197,Z6070,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7229,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z595,(R Z4407 u120 120),Z595,Z595⟩,⟨(R u93 Z1491 93),(R Z5188 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6350,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3434,Z7374,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7637,(R u65 Z117 65)⟩,⟨(R u84 Z1017 84),(R Z4718 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,(R Z5582 u120 120),Z1824,Z1824⟩,⟨(R u84 Z2664 84),Z6759,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u103 Z330 103),Z4050,(R (R Z7757 u34 34) u98 98),(R u103 Z330 103)⟩,⟨Z1197,(R Z4850 u8 8),Z1197,Z1197⟩,⟨(R (R u103 Z2025 103) u111 111),Z5777,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2942,Z6979,Z2942,Z2942⟩⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨Z1392,(R Z5038 u120 120),Z1392,Z1392⟩,⟨Z2230,Z6158,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7255 u34 34) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5256,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6426,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R Z7419 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z172,Z3868,Z7667,Z172⟩,⟨(R u84 Z1035 84),(R (R Z4747 u8 8) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,Z5618,Z1854,Z1854⟩,⟨Z2757,(R Z6788 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z383,Z4083,Z7813,Z383⟩,⟨(R u84 Z1232 84),(R Z4887 u8 8),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u112 Z2074 112),(R Z5859 u120 120),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2994 u124 124),(R (R Z7131 u34 34) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z555,Z4231,Z555,Z555⟩,⟨(R u60 Z1417 60),(R Z5098 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2258 60),(R Z6234 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7298 u80 80),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z722,Z4516,Z722,Z722⟩,⟨(R u29 Z1564 29),(R Z5294 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R Z7439 u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R (R (R Z7447 u34 34) u80 80) u98 98),(R u1 Z5 1)⟩,⟨Z745,Z4529,Z745,Z745⟩,⟨(R u93 Z1580 93),(R Z5309 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3878,Z7674,(R u84 Z179 84)⟩,⟨(R u84 Z1040 84),(R Z4754 u8 8),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1866 u98 98),(R Z5639 u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2778,Z6810,Z2778,Z2778⟩⟩,⟨⟨Z398,Z4095,Z7824,Z398⟩,⟨Z1241,(R (R Z4899 u8 8) u120 120),Z1241,Z1241⟩,⟨(R u109 Z2115 109),Z5962,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3005 60),Z7155,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z561,Z4248,Z561,Z561⟩,⟨(R u60 Z1426 60),Z5117,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u112 Z2275 112),Z6247,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u64 Z3273 64),(R Z7305 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7475 u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4576 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,Z5471,Z1627,Z1627⟩,⟨(R u113 Z2555 113),Z6574,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3984 u8 8),Z7712,(R Z270 u8 8)⟩,⟨Z1122,(R Z4783 u8 8),Z1122,Z1122⟩,⟨(R Z1945 u34 34),(R Z5694 u120 120),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u103 Z2833 103),(R (R Z6842 u34 34) u98 98),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,⟨Z1323,Z4964,Z1323,Z1323⟩,⟨Z2172,Z6016,Z2172,Z2172⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7194 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z580,(R Z4356 u120 120),Z580,Z580⟩,⟨(R u29 Z1473 29),Z5155,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6298 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,Z7351,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,Z7575,(R u1 Z89 1)⟩,⟨(R Z957 u20 20),Z4666,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1773,(R Z5528 u120 120),Z1773,Z1773⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z294,(R Z4023 u8 8),(R (R Z7742 u34 34) u98 98),Z294⟩,⟨Z1155,(R Z4828 u8 8),Z1155,Z1155⟩,⟨(R u103 Z2004 103),Z5741,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u64 Z2855 64),Z6912,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z504,Z4163,Z504,Z504⟩,⟨Z1360,(R Z5008 u120 120),Z1360,Z1360⟩,⟨Z2211,Z6086,Z2211,Z2211⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7235,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z606,Z4427,Z606,Z606⟩,⟨(R u93 Z1496 93),Z5220,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6378,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3456,Z7386,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R (R Z7645 u34 34) u98 98),(R u65 Z128 65)⟩,⟨(R u84 Z1023 84),Z4732,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1835,Z5599,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6768,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4056,Z7770,(R u103 Z336 103)⟩,⟨Z1203,(R Z4858 u8 8),Z1203,Z1203⟩,⟨Z2042,Z5796,Z2042,Z2042⟩,⟨(R u60 Z2960 60),(R (R Z6995 u34 34) u98 98),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z539,Z4206,Z539,Z539⟩,⟨Z1404,(R Z5053 u120 120),Z1404,Z1404⟩,⟨(R Z2238 u111 111),Z6178,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3206 u128 128),Z7268,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z684,Z4472,Z684,Z684⟩,⟨(R u93 Z1530 93),Z5262,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z6452,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨Z3528,(R Z7426 u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R (R Z7451 u34 34) u80 80) u98 98),(R u65 Z20 65)⟩,⟨Z767,(R Z4540 u120 120),Z767,Z767⟩,⟨(R u93 Z1590 93),Z5436,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3882,Z7685,(R u84 Z186 84)⟩,⟨(R u93 Z1082 93),(R Z4761 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u98 98),Z5654,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2783 u120 120),Z6823,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4106 u120 120),Z7840,(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z4907,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z5978,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3037,Z7177,Z3037,Z3037⟩⟩,⟨⟨Z565,Z4316,Z565,Z565⟩,⟨(R u84 Z1441 84),Z5125,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u112 Z2286 112),(R (R Z6256 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7330,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R (R Z7502 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z900,Z4588,Z900,Z900⟩,⟨(R Z1654 u128 128),Z5488,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2577 49),Z6588,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,(R Z3994 u8 8),Z7720,Z281⟩,⟨Z1135,(R Z4803 u8 8),Z1135,Z1135⟩,⟨(R Z1950 u34 34),(R Z5713 u120 120),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2843,(R (R Z6846 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,⟨Z1333,Z4978,Z1333,Z1333⟩,⟨(R Z2183 u98 98),Z6038,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7199 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z584,Z4366,Z584,Z584⟩,⟨(R u93 Z1484 93),Z5163,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z6312 u34 34) u80 80) u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R (R Z7356 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R (R Z7592 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R u84 Z967 84),(R Z4680 u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1791 u39 39),Z5536,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6749 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,(R (R Z4036 u8 8) u120 120),(R (R Z7746 u34 34) u98 98),Z298⟩,⟨Z1167,(R Z4837 u8 8),Z1167,Z1167⟩,⟨(R u103 Z2010 103),Z5752,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2859,(R Z6941 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z509,(R Z4175 u120 120),Z509,Z509⟩,⟨Z1380,Z5015,Z1380,Z1380⟩,⟨Z2217,(R (R Z6130 u34 34) u98 98),Z2217,Z2217⟩,⟨(R u60 Z3076 60),Z7243,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4442,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),Z5236,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R Z7406 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R (R Z7649 u34 34) u98 98),Z141⟩,⟨(R u84 Z1028 84),(R Z4737 u8 8),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1839 u34 34),Z5606,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2720 113),Z6776,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z4070,Z7797,Z343⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4864 u8 8) u120 120),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z5812 u120 120),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z2979,(R Z7038 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z544,Z4214,Z544,Z544⟩,⟨Z1409,Z5067,Z1409,Z1409⟩,⟨Z2244,(R (R Z6196 u34 34) u98 98),Z2244,Z2244⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨Z695,Z4492,Z695,Z695⟩,⟨(R u93 Z1534 93),Z5271,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6464,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,(R Z7430 u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7459 u80 80),(R u65 Z24 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4548,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1594 93),Z5443,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R (R Z6554 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3974 u8 8),(R (R Z7691 u34 34) u98 98),(R u65 Z221 65)⟩,⟨Z1096,(R Z4769 u8 8),Z1096,Z1096⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5661,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R (R Z6829 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4115,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z4919,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u34 34),Z5986,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3044,Z7185,Z3044,Z3044⟩⟩,⟨⟨Z570,Z4330,Z570,Z570⟩,⟨(R u84 Z1447 84),Z5138,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2299 45),Z6270,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,Z7338,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R (R Z7522 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R Z907 u20 20),(R Z4608 u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5504 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2588 49),Z6596,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,(R Z4003 u8 8),Z7730,Z286⟩,⟨Z1143,(R Z4812 u8 8),Z1143,Z1143⟩,⟨Z1965,(R Z5721 u120 120),Z1965,Z1965⟩,⟨Z2847,Z6856,Z2847,Z2847⟩⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,⟨Z1349,(R Z4987 u120 120),Z1349,Z1349⟩,⟨(R Z2187 u98 98),Z6054,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z3061 60),Z7224,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z591,Z4386,Z591,Z591⟩,⟨(R u93 Z1488 93),Z5177,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6330 u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3427,Z7364,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,Z7624,(R u1 Z104 1)⟩,⟨Z979,(R Z4714 u120 120),Z979,Z979⟩,⟨Z1815,Z5549,Z1815,Z1815⟩,⟨(R u60 Z2633 60),Z6755,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4046 u8 8),(R (R Z7751 u34 34) u98 98),(R (R Z322 u8 8) u39 39)⟩,⟨Z1193,(R Z4847 u8 8),Z1193,Z1193⟩,⟨(R u103 Z2019 103),Z5772,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2928 113),Z6956,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z517,Z4184,Z517,Z517⟩,⟨Z1384,(R Z5025 u120 120),Z1384,Z1384⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7251 u34 34) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4454 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5245,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6416,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3491,(R Z7414 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,Z7663,(R Z165 u20 20)⟩,⟨(R u84 Z1032 84),(R Z4741 u8 8),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1850,(R Z5613 u120 120),Z1850,Z1850⟩,⟨Z2749,(R (R (R Z6783 u34 34) u80 80) u98 98),Z2749,Z2749⟩⟩,⟨⟨Z347,Z4079,Z7808,Z347⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4874 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z5848 u120 120),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2991,(R Z7075 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z548,Z4219,Z548,Z548⟩,⟨Z1413,Z5088,Z1413,Z1413⟩,⟨Z2251,Z6218,Z2251,Z2251⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7295 u80 80),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4511,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5281 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6488,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3550,(R Z7436 u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7465 u80 80),(R u65 Z28 65)⟩,⟨Z789,Z4556,Z789,Z789⟩,⟨Z1623,(R Z5460 u120 120),Z1623,Z1623⟩,⟨(R u113 Z2549 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,(R Z3979 u8 8),Z7702,Z244⟩,⟨Z1111,(R Z4774 u8 8),Z1111,Z1111⟩,⟨Z1928,Z5670,Z1928,Z1928⟩,⟨(R u103 Z2829 103),Z6836,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,⟨Z1315,Z4935,Z1315,Z1315⟩,⟨(R Z2161 u34 34),Z5998,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3048 u124 124),(R Z7190 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z576,Z4343,Z576,Z576⟩,⟨(R u84 Z1456 84),(R Z5144 u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2305 45),Z6284,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R (R Z7526 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z4619,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5517 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6632,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,(R Z4011 u8 8),(R (R Z7736 u34 34) u98 98),Z290⟩,⟨Z1148,(R (R Z4822 u8 8) u120 120),Z1148,Z1148⟩,⟨(R Z1973 u98 98),(R Z5734 u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u64 Z2851 64),Z6860,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z498,Z4152,Z498,Z498⟩,⟨Z1355,(R Z4998 u120 120),Z1355,Z1355⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7230,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z599,(R Z4408 u120 120),Z599,Z599⟩,⟨(R u93 Z1492 93),(R Z5189 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R (R Z6362 u34 34) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,Z7375,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7639,(R u65 Z118 65)⟩,⟨(R u84 Z1018 84),(R Z4719 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,(R Z5583 u120 120),Z1825,Z1825⟩,⟨(R u84 Z2670 84),Z6761,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z331,Z4051,(R (R Z7759 u34 34) u98 98),Z331⟩,⟨Z1198,(R Z4852 u8 8),Z1198,Z1198⟩,⟨(R (R u103 Z2027 103) u111 111),Z5778,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2946,(R (R Z6982 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z524,Z4196,Z524,Z524⟩,⟨Z1394,Z5040,Z1394,Z1394⟩,⟨Z2231,Z6162,Z2231,Z2231⟩,⟨Z3158,Z7257,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4463,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5257,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),Z6428,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3503,(R Z7420 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3873,Z7668,(R u84 Z173 84)⟩,⟨(R u84 Z1036 84),(R Z4749 u8 8),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1861,(R Z5621 u120 120),Z1861,Z1861⟩,⟨Z2760,(R Z6790 u80 80),Z2760,Z2760⟩⟩,⟨⟨Z385,Z4084,Z7818,Z385⟩,⟨(R u84 Z1233 84),(R Z4888 u8 8),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2083,(R Z5871 u120 120),Z2083,Z2083⟩,⟨(R Z2995 u124 124),(R (R Z7132 u34 34) u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z556,(R Z4239 u120 120),Z556,Z556⟩,⟨Z1419,Z5100,Z1419,Z1419⟩,⟨(R u60 Z2262 60),(R Z6235 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 Z3266 64),(R Z7299 u80 80),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z724,Z4519,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5296,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6502,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3568,(R Z7441 u80 80),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R (R (R Z7448 u34 34) u80 80) u98 98),(R u1 Z8 1)⟩,⟨Z747,Z4531,Z747,Z747⟩,⟨(R u93 Z1581 93),(R Z5427 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3879,Z7678,(R u84 Z181 84)⟩,⟨(R u84 Z1041 84),(R Z4755 u8 8),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1867 u98 98),(R Z5648 u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2780,Z6818,Z2780,Z2780⟩⟩,⟨⟨(R Z400 u80 80),Z4096,Z7830,(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),(R (R Z4900 u8 8) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2116 109),Z5966,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3006 60),Z7158,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z562,Z4250,Z562,Z562⟩,⟨(R u60 Z1429 60),Z5118,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u112 Z2279 112),Z6248,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7323,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R Z7476 u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4583,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1637,Z5474,Z1637,Z1637⟩,⟨(R u113 Z2557 113),Z6578,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,(R Z3990 u8 8),Z7713,Z275⟩,⟨Z1124,(R Z4799 u8 8),Z1124,Z1124⟩,⟨(R Z1946 u34 34),Z5697,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2835 u120 120),(R (R Z6843 u34 34) u98 98),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z472,Z4132,Z472,Z472⟩,⟨Z1327,Z4965,Z1327,Z1327⟩,⟨Z2174,Z6020,Z2174,Z2174⟩,⟨(R u60 Z3054 60),(R Z7195 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z581,Z4362,Z581,Z581⟩,⟨(R u29 Z1476 29),Z5156,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),(R Z6302 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R Z7353 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R (R Z7589 u34 34) u98 98),(R u1 Z90 1)⟩,⟨(R Z958 u20 20),Z4667,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1774,Z5530,Z1774,Z1774⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z295,(R Z4027 u8 8),(R (R Z7743 u34 34) u98 98),Z295⟩,⟨Z1158,(R Z4831 u8 8),Z1158,Z1158⟩,⟨(R u103 Z2006 103),Z5742,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2856,Z6914,Z2856,Z2856⟩⟩,⟨⟨Z506,Z4167,Z506,Z506⟩,⟨Z1368,Z5010,Z1368,Z1368⟩,⟨Z2212,Z6106,Z2212,Z2212⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7238 u34 34) u98 98),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z607,Z4430,Z607,Z607⟩,⟨(R u93 Z1497 93),Z5221,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6382,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3458,Z7393,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R (R Z7646 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u84 Z1024 84),(R Z4733 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1836,Z5601,Z1836,Z1836⟩,⟨(R u113 Z2713 113),(R (R Z6769 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z4062,Z7776,Z340⟩,⟨Z1205,(R Z4859 u8 8),Z1205,Z1205⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5798 u120 120),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u60 Z2962 60),(R (R Z6999 u34 34) u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z541,Z4207,Z541,Z541⟩,⟨Z1406,Z5056,Z1406,Z1406⟩,⟨(R Z2240 u111 111),Z6182,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3207 u128 128),Z7269,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z692,Z4475,Z692,Z692⟩,⟨(R u93 Z1531 93),(R Z5264 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R Z6454 u34 34) u98 98),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨Z3530,(R Z7427 u80 80),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7453 u80 80),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4545,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5439 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R (R Z6548 u34 34) u98 98),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z187 84),Z3883,(R (R Z7688 u34 34) u98 98),(R u84 Z187 84)⟩,⟨(R u93 Z1083 93),(R (R Z4764 u8 8) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),Z5656,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2784 u120 120),Z6824,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4107 u120 120),Z7843,(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),Z4910,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5980,Z2133,Z2133⟩,⟨Z3038,Z7179,Z3038,Z3038⟩⟩,⟨⟨Z566,Z4318,Z566,Z566⟩,⟨Z1442,Z5126,Z1442,Z1442⟩,⟨(R Z2292 u124 124),Z6258,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3317,(R (R Z7333 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,Z7505,(R u1 Z38 1)⟩,⟨Z901,Z4595,Z901,Z901⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5490 u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2578 49),Z6589,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,(R Z3996 u8 8),Z7721,Z282⟩,⟨Z1137,(R Z4804 u8 8),Z1137,Z1137⟩,⟨Z1953,Z5715,Z1953,Z1953⟩,⟨Z2844,Z6848,Z2844,Z2844⟩⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,⟨Z1343,Z4979,Z1343,Z1343⟩,⟨(R Z2184 u98 98),(R Z6042 u80 80),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7210,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z585,Z4370,Z585,Z585⟩,⟨(R u93 Z1485 93),Z5172,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z6314 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,(R (R Z7357 u34 34) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R (R Z7594 u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R u84 Z968 84),Z4686,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1796 103),(R Z5538 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),Z6752,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z299,(R Z4042 u8 8),(R (R Z7748 u34 34) u98 98),Z299⟩,⟨Z1172,(R Z4838 u8 8),Z1172,Z1172⟩,⟨(R u103 Z2013 103),(R Z5757 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u64 Z2860 64),(R Z6943 u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z510,(R Z4176 u120 120),Z510,Z510⟩,⟨Z1381,(R Z5017 u120 120),Z1381,Z1381⟩,⟨Z2218,Z6134,Z2218,Z2218⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7245,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z616 u80 80),Z4443,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),Z5237,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R (R Z6410 u34 34) u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3467,(R Z7408 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z150,Z3823,(R (R Z7650 u34 34) u98 98),Z150⟩,⟨(R u84 Z1029 84),(R Z4738 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1840 u34 34),Z5607,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2734,Z6777,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z344 103),Z4071,Z7800,(R u103 Z344 103)⟩,⟨(R Z1223 u20 20),(R Z4866 u8 8),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2060 103),(R Z5813 u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2982,Z7050,Z2982,Z2982⟩⟩,⟨⟨Z545,Z4215,Z545,Z545⟩,⟨Z1410,(R Z5069 u120 120),Z1410,Z1410⟩,⟨(R u60 Z2245 60),Z6202,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3237,Z7281,Z3237,Z3237⟩⟩,⟨⟨Z696,(R Z4499 u120 120),Z696,Z696⟩,⟨(R u93 Z1535 93),(R Z5273 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6466,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R Z7431 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7462 u80 80),(R u65 Z25 65)⟩,⟨Z778,Z4551,Z778,Z778⟩,⟨(R u93 Z1595 93),Z5445,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),(R (R Z6558 u34 34) u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3975 u8 8),(R (R Z7692 u34 34) u98 98),(R u65 Z226 65)⟩,⟨Z1101,(R Z4770 u8 8),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5662,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2796,Z6831,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z4920,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u34 34),(R (R Z5990 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3045,Z7186,Z3045,Z3045⟩⟩,⟨⟨Z571,Z4331,Z571,Z571⟩,⟨(R u84 Z1450 84),Z5139,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2300 45),Z6272,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3325,Z7340,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R (R Z7523 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z4615,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5505 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,(R Z4006 u8 8),(R (R Z7733 u34 34) u98 98),Z287⟩,⟨Z1144,(R Z4815 u8 8),Z1144,Z1144⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨(R u64 Z2848 64),Z6857,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z492,Z4148,Z492,Z492⟩,⟨Z1352,Z4989,Z1352,Z1352⟩,⟨(R Z2188 u98 98),(R (R Z6062 u34 34) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3062 60),Z7227,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z593,Z4388,Z593,Z593⟩,⟨(R u93 Z1489 93),(R Z5179 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z6334 u80 80),Z2329,Z2329⟩,⟨Z3432,Z7371,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R (R Z7633 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z988,(R Z4715 u120 120),Z988,Z988⟩,⟨Z1818,(R Z5568 u120 120),Z1818,Z1818⟩,⟨(R u60 Z2645 60),Z6756,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4047 u8 8),(R (R Z7752 u34 34) u98 98),(R (R Z323 u8 8) u39 39)⟩,⟨Z1195,(R Z4848 u8 8),Z1195,Z1195⟩,⟨(R u103 Z2022 103),Z5773,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),Z6965,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z518,Z4186,Z518,Z518⟩,⟨Z1385,Z5027,Z1385,Z1385⟩,⟨Z2225,Z6154,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7252 u34 34) u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4455 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5247,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6418,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3495,(R Z7415 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3861,Z7664,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1033 84),(R Z4742 u8 8),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1852,Z5615,Z1852,Z1852⟩,⟨Z2750,(R Z6785 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z380,Z4080,Z7809,Z380⟩,⟨(R u84 Z1228 84),(R Z4875 u8 8),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u112 Z2067 112),(R Z5849 u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,(R (R Z7129 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z550,Z4220,Z550,Z550⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨(R u60 Z2252 60),Z6222,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7296 u80 80),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4512,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5283,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,(R Z7437 u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7468 u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4563,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),Z5462,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,(R Z3980 u8 8),Z7706,Z247⟩,⟨Z1114,(R Z4777 u8 8),Z1114,Z1114⟩,⟨Z1934,Z5671,Z1934,Z1934⟩,⟨(R u103 Z2830 103),(R (R Z6839 u34 34) u98 98),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,⟨Z1316,Z4955,Z1316,Z1316⟩,⟨(R Z2162 u34 34),Z6006,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3049 u124 124),(R Z7191 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z577,Z4347,Z577,Z577⟩,⟨(R Z1462 u124 124),Z5146,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),Z6286,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3341,Z7345,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R (R Z7529 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),Z4651,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5519,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z6638,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,(R Z4012 u8 8),(R (R Z7738 u34 34) u98 98),Z291⟩,⟨Z1149,(R Z4824 u8 8),Z1149,Z1149⟩,⟨Z1974,Z5736,Z1974,Z1974⟩,⟨Z2852,Z6863,Z2852,Z2852⟩⟩,⟨⟨Z499,Z4155,Z499,Z499⟩,⟨Z1356,Z5001,Z1356,Z1356⟩,⟨Z2199,Z6078,Z2199,Z2199⟩,⟨(R u60 Z3066 60),Z7232,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z600,Z4414,Z600,Z600⟩,⟨(R u93 Z1493 93),Z5192,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6366,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3452,Z7378,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7640,(R u65 Z125 65)⟩,⟨(R u84 Z1019 84),(R Z4720 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z5587,Z1826,Z1826⟩,⟨(R (R Z2675 u120 120) u124 124),Z6762,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4052,(R (R Z7760 u34 34) u98 98),(R u103 Z333 103)⟩,⟨Z1199,(R Z4853 u8 8),Z1199,Z1199⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5784 u120 120),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u60 Z2949 60),Z6987,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z531,Z4198,Z531,Z531⟩,⟨Z1396,Z5041,Z1396,Z1396⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨(R u64 Z3169 64),Z7262,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4466,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5258,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u112 Z2472 112),Z6434,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,(R Z7423 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z174,Z3875,Z7670,Z174⟩,⟨(R u84 Z1037 84),(R Z4750 u8 8),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1862,Z5623,Z1862,Z1862⟩,⟨Z2768,(R (R Z6796 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨Z386,Z4087,Z7819,Z386⟩,⟨Z1235,(R (R Z4890 u8 8) u120 120),Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z5907,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2996 u124 124),(R (R Z7135 u34 34) u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z557,(R Z4240 u120 120),Z557,Z557⟩,⟨(R u60 Z1420 60),Z5101,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u112 Z2269 112),Z6242,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u64 Z3268 64),(R Z7300 u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z729,Z4520,Z729,Z729⟩,⟨(R u29 Z1566 29),Z5297,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3569,(R (R (R Z7444 u34 34) u80 80) u98 98),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R (R Z7449 u34 34) u80 80) u98 98),(R u1 Z18 1)⟩,⟨Z748,(R Z4538 u120 120),Z748,Z748⟩,⟨(R u93 Z1582 93),Z5432,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3880,Z7679,(R u84 Z183 84)⟩,⟨(R u29 Z1044 29),(R Z4757 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u98 98),(R Z5649 u120 120),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2781 u120 120),(R (R Z6819 u34 34) u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4098,Z7833,(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),(R Z4903 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2121 109),(R Z5970 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3009 60),Z7160,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z563,Z4251,Z563,Z563⟩,⟨(R u60 Z1432 60),Z5120,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u112 Z2281 112),Z6252,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7324,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3654,(R Z7480 u80 80),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4584,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,Z5479,Z1643,Z1643⟩,⟨Z2575,Z6580,Z2575,Z2575⟩⟩,⟨⟨Z276,(R Z3991 u8 8),Z7715,Z276⟩,⟨Z1125,(R Z4800 u8 8),Z1125,Z1125⟩,⟨(R Z1947 u34 34),(R Z5703 u120 120),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2841,(R (R Z6844 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z475,Z4134,Z475,Z475⟩,⟨Z1328,(R Z4975 u120 120),Z1328,Z1328⟩,⟨Z2175,Z6024,Z2175,Z2175⟩,⟨(R u60 Z3055 60),(R Z7196 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z582,Z4363,Z582,Z582⟩,⟨(R u29 Z1477 29),Z5158,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6306 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R (R Z7354 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R (R Z7590 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),Z4671,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),Z5531,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z6704,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,(R (R Z4034 u8 8) u120 120),(R (R Z7744 u34 34) u98 98),Z296⟩,⟨Z1160,(R (R Z4834 u8 8) u120 120),Z1160,Z1160⟩,⟨(R u103 Z2007 103),(R Z5748 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u64 Z2857 64),(R (R (R Z6936 u34 34) u80 80) u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z507,Z4168,Z507,Z507⟩,⟨Z1369,Z5011,Z1369,Z1369⟩,⟨Z2213,Z6114,Z2213,Z2213⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7240,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z611,Z4431,Z611,Z611⟩,⟨(R u93 Z1499 93),Z5229,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6386,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3460,Z7395,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R (R Z7647 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R u84 Z1025 84),(R Z4734 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,Z5602,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6770,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4064,Z7779,(R u103 Z341 103)⟩,⟨Z1210,(R Z4861 u8 8),Z1210,Z1210⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z5800,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨Z2965,Z7017,Z2965,Z2965⟩⟩,⟨⟨Z542,Z4211,Z542,Z542⟩,⟨Z1407,Z5063,Z1407,Z1407⟩,⟨(R Z2241 u111 111),Z6190,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3208 u128 128),Z7275,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z693,Z4487,Z693,Z693⟩,⟨(R u93 Z1532 93),Z5266,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z6458,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩,⟨Z3531,(R Z7428 u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7454 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4546,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1592 93),Z5441,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R (R Z6550 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z189,Z3885,(R (R Z7689 u34 34) u98 98),Z189⟩,⟨Z1091,(R Z4766 u8 8),Z1091,Z1091⟩,⟨(R u45 Z1880 45),Z5657,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2785,Z6825,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),(R Z4108 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z4911,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5982,Z2136,Z2136⟩,⟨Z3042,Z7182,Z3042,Z3042⟩⟩,⟨⟨Z567,Z4322,Z567,Z567⟩,⟨(R u84 Z1444 84),Z5127,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2297 45),Z6262,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z7334,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7509,(R u1 Z41 1)⟩,⟨(R Z904 u20 20),Z4599,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5493,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2579 49),Z6590,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z284,(R Z3998 u8 8),Z7723,Z284⟩,⟨Z1140,(R (R Z4809 u8 8) u120 120),Z1140,Z1140⟩,⟨Z1954,Z5716,Z1954,Z1954⟩,⟨(R u64 Z2845 64),Z6849,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z488,Z4142,Z488,Z488⟩,⟨Z1347,Z4980,Z1347,Z1347⟩,⟨Z2185,Z6046,Z2185,Z2185⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7212,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z588,Z4374,Z588,Z588⟩,⟨(R u93 Z1486 93),(R Z5174 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z6318 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R (R Z7360 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R Z7595 u34 34) u98 98),(R u1 Z102 1)⟩,⟨(R u84 Z970 84),Z4687,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1808 103),Z5540,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,Z6753,Z2626,Z2626⟩⟩,⟨⟨Z300,(R Z4043 u8 8),(R (R Z7749 u34 34) u98 98),Z300⟩,⟨Z1177,(R Z4839 u8 8),Z1177,Z1177⟩,⟨(R u103 Z2015 103),Z5759,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2921 113),Z6952,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z511,Z4182,Z511,Z511⟩,⟨Z1382,Z5019,Z1382,Z1382⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7249 u34 34) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z617 u80 80),Z4446,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),Z5240,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),(R (R Z6412 u34 34) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3488,(R Z7411 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3830,Z7661,(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1030 84),(R Z4739 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1844 u34 34),Z5610,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2745,(R Z6781 u80 80),Z2745,Z2745⟩⟩,⟨⟨(R u103 Z345 103),Z4074,Z7803,(R u103 Z345 103)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4867 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5816,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z2989,Z7065,Z2989,Z2989⟩⟩,⟨⟨Z546,Z4216,Z546,Z546⟩,⟨Z1411,Z5071,Z1411,Z1411⟩,⟨Z2246,Z6210,Z2246,Z2246⟩,⟨Z3255,Z7284,Z3255,Z3255⟩⟩,⟨⟨Z714,Z4506,Z714,Z714⟩,⟨(R u93 Z1536 93),Z5275,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z6470,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,(R Z7432 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7463 u80 80),(R u65 Z26 65)⟩,⟨Z780,Z4552,Z780,Z780⟩,⟨Z1604,Z5455,Z1604,Z1604⟩,⟨(R u49 Z2529 49),(R (R Z6559 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3976 u8 8),(R (R Z7694 u34 34) u98 98),(R u65 Z227 65)⟩,⟨Z1107,(R Z4772 u8 8),Z1107,Z1107⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R u103 Z2827 103),Z6832,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,Z4927,Z1304,Z1304⟩,⟨Z2159,(R (R Z5992 u34 34) u98 98),Z2159,Z2159⟩,⟨(R Z3046 u124 124),(R Z7188 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z573,Z4334,Z573,Z573⟩,⟨Z1451,Z5141,Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z6278,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,Z7341,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R (R Z7524 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R u84 Z921 84),Z4616,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5508,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6612,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z288,(R Z4007 u8 8),(R (R Z7734 u34 34) u98 98),Z288⟩,⟨Z1145,(R Z4816 u8 8),Z1145,Z1145⟩,⟨(R Z1971 u98 98),Z5724,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u64 Z2849 64),Z6858,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z496,Z4150,Z496,Z496⟩,⟨Z1353,Z4990,Z1353,Z1353⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7228 u34 34) u98 98),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z594,(R Z4405 u120 120),Z594,Z594⟩,⟨(R u93 Z1490 93),Z5181,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z6340 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3433,Z7372,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,Z7635,(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R Z4716 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1823,Z5576,Z1823,Z1823⟩,⟨(R Z2651 u20 20),Z6757,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z328,(R Z4048 u8 8),(R (R Z7754 u34 34) u98 98),Z328⟩,⟨Z1196,(R Z4849 u8 8),Z1196,Z1196⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5775 u120 120),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u113 Z2934 113),Z6975,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z519,Z4187,Z519,Z519⟩,⟨Z1389,Z5028,Z1389,Z1389⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7254 u34 34) u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4456 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5254 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6422,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3498,(R Z7416 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3866,Z7665,(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1034 84),(R Z4744 u8 8),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1853,Z5616,Z1853,Z1853⟩,⟨Z2754,(R Z6786 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z382,Z4082,Z7812,Z382⟩,⟨Z1229,(R (R Z4885 u8 8) u120 120),Z1229,Z1229⟩,⟨(R u112 Z2071 112),(R Z5858 u120 120),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2993 u124 124),(R (R Z7130 u34 34) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z551,Z4227,Z551,Z551⟩,⟨Z1416,Z5093,Z1416,Z1416⟩,⟨(R u60 Z2256 60),Z6224,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3263 u111 111),(R (R (R Z7297 u34 34) u80 80) u98 98),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z721 u80 80),Z4515,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5292,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R (R Z6496 u34 34) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R Z7438 u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7470 u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4567,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1625 64),Z5467,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2552 113),Z6570,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,(R Z3982 u8 8),Z7707,Z267⟩,⟨Z1117,(R (R Z4780 u8 8) u120 120),Z1117,Z1117⟩,⟨Z1938,(R Z5676 u120 120),Z1938,Z1938⟩,⟨Z2831,(R (R Z6840 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨Z465,Z4124,Z465,Z465⟩,⟨Z1321,Z4957,Z1321,Z1321⟩,⟨Z2165,Z6008,Z2165,Z2165⟩,⟨(R Z3050 u124 124),(R (R (R Z7192 u34 34) u80 80) u98 98),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z578,(R Z4354 u120 120),Z578,Z578⟩,⟨(R u29 Z1468 29),Z5150,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),Z6288,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7347,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3715,Z7547,(R Z87 u98 98)⟩,⟨Z934,(R Z4659 u120 120),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,(R Z4015 u8 8),(R (R Z7739 u34 34) u98 98),Z292⟩,⟨Z1151,(R Z4825 u8 8),Z1151,Z1151⟩,⟨(R Z1975 u98 98),Z5737,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2853,Z6875,Z2853,Z2853⟩⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,⟨Z1357,Z5002,Z1357,Z1357⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R u60 Z3067 60),Z7233,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z601,Z4418,Z601,Z601⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6368,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3454,Z7381,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R (R Z7643 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u84 Z1021 84),Z4730,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1827,(R Z5594 u120 120),Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R Z6764 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z4054,(R (R Z7761 u34 34) u98 98),Z334⟩,⟨Z1200,(R (R Z4855 u8 8) u120 120),Z1200,Z1200⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5785 u120 120),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z2958 60),(R (R Z6992 u34 34) u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z533,Z4202,Z533,Z533⟩,⟨Z1401,Z5045,Z1401,Z1401⟩,⟨(R Z2236 u111 111),(R Z6174 u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3183,Z7266,Z3183,Z3183⟩⟩,⟨⟨Z671,Z4467,Z671,Z671⟩,⟨(R u93 Z1528 93),Z5259,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),Z6436,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,⟨Z3506,(R (R (R Z7424 u34 34) u80 80) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3876,Z7671,(R u84 Z175 84)⟩,⟨(R u84 Z1038 84),(R Z4751 u8 8),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1863,(R Z5634 u120 120),Z1863,Z1863⟩,⟨Z2769,Z6803,Z2769,Z2769⟩⟩,⟨⟨Z392,Z4088,Z7820,Z392⟩,⟨(R u84 Z1238 84),(R Z4892 u8 8),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2089 45),(R (R Z5915 u34 34) u98 98),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2998 u124 124),Z7138,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z559,Z4246,Z559,Z559⟩,⟨(R u60 Z1423 60),(R Z5111 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2272,Z6244,Z2272,Z2272⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7301 u80 80),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z731,Z4527,Z731,Z731⟩,⟨(R u29 Z1567 29),(R Z5299 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6528,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3570,(R (R (R Z7445 u34 34) u80 80) u98 98),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28098 ok28098)
