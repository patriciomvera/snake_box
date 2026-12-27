import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s36362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 57349) (lf 57349)) (node (lf 1008911880251736208) (lf 1144021519011135528) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 55531042086981) (lf 9371657643955939688476) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 882796796832153638) (lf 1826975) (lf 1826975))) (node (node (lf 9740205138888510980100) (lf 3506491) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1008918473160097859) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 9371846801737359360040) (lf 14564270217) (lf 14564270217)) (node (lf 7986798631) (lf 1107994370387132486) (lf 7986798631) (lf 7986798631))) (node (node (lf 81604190059559036492267526) (lf 3457393) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638579221) (lf 7822203192758487072784) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 9298113888429124780108) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 13087637548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499739) (lf 105564659515436) (lf 499739) (lf 499739)) (node (lf 1549291054346977364) (lf 698140415144149006) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577896681) (lf 1153040263003439142) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 98967590600836) (lf 900815587817930787) (lf 98967590600836) (lf 98967590600836)) (node (lf 8412670172895966150788) (lf 9298113862040845713436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105569) (lf 140754334040102) (lf 2105569) (lf 2105569))) (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 129753983303820) (lf 1135024762163740739) (lf 129753983303820) (lf 129753983303820)) (node (lf 59928551661581) (lf 9297969755648862617644) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 140751985139800) (lf 15638257865) (lf 15638257865))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 9371846788543219826704) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510599237781) (lf 698140414741495816) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056519836713138) (lf 8707836055084459556872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488007) (lf 13691805772) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 138550143057966) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1130533258372415502) (lf 1810635) (lf 1810635)) (node (lf 17248886969) (lf 8707755023276515573828) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221568645) (lf 3162391) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 1135014320561684532) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044231) (lf 9371765731446508404766) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 891820483057057819) (lf 1892547) (lf 1892547))) (node (node (lf 42334217674757) (lf 3359063) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071952929991475342) (lf 109960827043856) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663175) (lf 9371765740242601426990) (lf 1663175) (lf 1663175)) (node (lf 16040943787) (lf 1108015258624950299) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187977) (lf 702640711203520528) (lf 1187977) (lf 1187977)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 1062934733338279944) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549845) (lf 1153030365653811212) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269899) (lf 878300893853155356) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 138550679928886) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 972862741596012564) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 9076861042636729712710) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999399) (lf 963877535526600768) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125765) (lf 7379481348182792060968) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908965) (lf 1130538759554515012) (lf 1908965) (lf 1908965))) (node (node (lf 95118293049477) (lf 3473761) (lf 95118293049477) (lf 95118293049477)) (node (lf 532525) (lf 7822131135164449013776) (lf 532525) (lf 532525)) (node (lf 1843405) (lf 7822338320538517733428) (lf 1843405) (lf 1843405)) (node (lf 130307497500845) (lf 7231754255613330292744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 954870333050617872) (lf 29139004465157) (lf 29139004465157)) (node (lf 11511056563710617616424) (lf 139648580960286) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804116164759) (lf 1130494775330652172) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 9076861015148939018260) (lf 16577880279) (lf 16577880279))) (node (node (lf 14966579351) (lf 954870333990141982) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047702584) (lf 123158993305676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353181) (lf 891797948437413910) (lf 16980353181) (lf 16980353181)) (lf 141304358953199)))) (node (node (node (node (lf 90119) (lf 3227907) (lf 90119) (lf 90119)) (node (lf 352291) (lf 918828887084392492) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 6420241642551826022428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 972868789379727398) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205152083120300036) (lf 3440961) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11611234443) (lf 1144026463994478659) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 9298122875837170237480) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 140750776918086) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 3309941) (lf 9731956875) (lf 9731956875)) (node (lf 11363464596172608782356) (lf 7084360451406527102992) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327403610181) (lf 9298122900026426048596) (lf 64327403610181) (lf 64327403610181)) (node (lf 909421) (lf 7305793433487435923464) (lf 909421) (lf 909421))) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 117659287601196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272279) (lf 828747553117241358) (lf 15101272279) (lf 15101272279)) (node (lf 17249001689) (lf 7969876246530466807864) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1597587) (lf 3293449) (lf 1597587) (lf 1597587)) (node (lf 125356406571140) (lf 918841538044854318) (lf 125356406571140) (lf 125356406571140)) (node (lf 56630687883271) (lf 6715371534432717832222) (lf 56630687883271) (lf 56630687883271)) (node (lf 827427) (lf 1130512370469748792) (lf 827427) (lf 827427))) (node (node (lf 11476787339) (lf 3457353) (lf 11476787339) (lf 11476787339)) (node (lf 7449468971) (lf 1135030264486920288) (lf 7449468971) (lf 7449468971)) (node (lf 12249124504285601153036) (lf 7822320301741961707564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638241449) (lf 1130533264412213352) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140973577) (lf 3506557) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508519) (lf 9371900831738748370960) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 828747552714588168) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329300533) (lf 1153040260990173192) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 819742003734659206) (lf 14362894422) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1130537656418992142) (lf 1827019) (lf 1827019)) (node (lf 1153056760913526968) (lf 8560262135479863541828) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1220741) (lf 3375389) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 900827140072210486) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 8265105202209998159902) (lf 57729259987013) (lf 57729259987013)) (node (lf 1089999768121016514) (lf 972885282054144068) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 81000834017446539126980612) (lf 3539287) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362461229) (lf 123154966773776) (lf 4362461229) (lf 4362461229)) (node (lf 1958087) (lf 9298023799943902789678) (lf 1958087) (lf 1958087)) (node (lf 68726792478797) (lf 140754334613612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 878294295977984016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 92369580261406) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1098963530357309448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443416757) (lf 1153012773601722382) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663780156267462668) (lf 954870333855924252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 116561118134336) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1062934734143586324) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527069) (lf 9076861052532334362712) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 7046766601) (lf 1135014321366990912) (lf 7046766601) (lf 7046766601)) (node (lf 15638012103) (lf 9371729708147047514152) (lf 15638012103) (lf 15638012103)) (node (lf 16443547845) (lf 140754334285892) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 3162467) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 335889) (lf 6641584550441164013584) (lf 335889) (lf 335889)) (node (lf 1843345) (lf 9372080995515052818484) (lf 1843345) (lf 1843345)) (node (lf 1067481769849749676) (lf 7231763262812585050120) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981046450943836164) (lf 1134986279256612880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 100066832859176) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 891797947766325260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783927) (lf 1153029266813255702) (lf 17114783927) (lf 17114783927))) (node (node (lf 12953313437) (lf 1135014319085289502) (lf 12953313437) (lf 12953313437)) (node (lf 140750441922744) (lf 123159530176596) (lf 140750441922744) (lf 140750441922744)) (node (lf 8523620447) (lf 1044920335768289302) (lf 8523620447) (lf 8523620447)) (lf 9445881521099197104318)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 15369347241) (lf 963864884029186092) (lf 15369347241) (lf 15369347241)) (node (lf 117111747322053) (lf 7895990175650529263644) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556802136) (lf 1062940781927301158) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053937981860438154) (lf 1008922871206674499) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 6641611587432091074604) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1062968269717995608) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 12148170901) (lf 7822239221555506102288) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632900) (lf 9298167937122211463254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 9076680864566774104072) (lf 1990771) (lf 1990771))) (node (node (lf 10256632915856606773254) (lf 13087719478) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 98967723868206) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 891790796242771982) (lf 778333) (lf 778333)) (node (lf 16577667257) (lf 8560181064089500958776) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 1135002771931029550) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 9371702681051725103134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 1130531062167699512) (lf 942147) (lf 942147))) (node (node (lf 15944059559947) (lf 3391821) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841409253391) (lf 85771570872336) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 9372080991117006307372) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 1130537662458789992) (lf 1925227) (lf 1925227))) (node (node (lf 9731956877) (lf 3408255) (lf 9731956877) (lf 9731956877)) (node (lf 93694038668630720082395158) (lf 94568469331996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 891797947497889800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781667380) (lf 1153052355618258952) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 963870386419851398) (lf 16913031292) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107757) (lf 138550545711156) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 1130485979774369812) (lf 2056403) (lf 2056403)) (node (lf 1153055660596461752) (lf 1153049061109858372) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583082487942) (lf 963870381587324982) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259986953) (lf 6420241649148895789096) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1130531062973005892) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154452497) (lf 6715317483540607893520) (lf 3154452497) (lf 3154452497)) (node (lf 1958031) (lf 9298077843139431333934) (lf 1958031) (lf 1958031)) (node (lf 7315497005) (lf 1130538762373087342) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 140746615382024) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298262528114529304756) (lf 1153040261392826382) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990878240020267148) (lf 1144021518205829148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 139650862661696) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 1130538756333289492) (lf 15101305045) (lf 15101305045)) (node (lf 1153060609606910172) (lf 9076861061328427384936) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 963880284506996808) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147913) (lf 8264961092519480180776) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1044943975603830854) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 3342691) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 7379472327789397770256) (lf 12282405043) (lf 12282405043)) (node (lf 123158994157712) (lf 9298122883533751631926) (lf 123158994157712) (lf 123158994157712)) (node (lf 8523735147) (lf 1153002877594271752) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283283) (lf 10469531676) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 116559507521576) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 1044920335097200652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 7231952430489609371686) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15101075615) (lf 878301994170105896) (lf 15101075615) (lf 15101075615)) (node (lf 614467) (lf 138552827412566) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 1130534358420930582) (lf 8523603999) (lf 8523603999)) (lf 141304359002305)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 12148121733) (lf 1144021519279570988) (lf 12148121733) (lf 12148121733)) (node (lf 8412670172896167502018) (lf 7822338307344378200092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843421) (lf 1098969578946330662) (lf 1843421) (lf 1843421))) (node (node (lf 7379454313395251101828) (lf 3293509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234445) (lf 1144030862041055299) (lf 11611234445) (lf 11611234445)) (node (lf 15772246155) (lf 7527055302971760164908) (lf 15772246155) (lf 15772246155)) (node (lf 9076870068535266164902) (lf 1130537661385048152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 7822284257551779889168) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 698136016694919176) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662515) (lf 8707754990291166740488) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546408279781031942) (lf 13422362691) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1400987) (lf 112161863598126) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 1130522263255973902) (lf 680011) (lf 680011)) (node (lf 16443580633) (lf 1153051259327840312) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 918841538447507508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 7895990176750040891422) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 1130534360702631992) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3539277) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 95667175669776) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480269) (lf 7379517380278345973806) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 1071986464089030764) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187983) (lf 116561319460899) (lf 1187983) (lf 1187983)) (node (lf 101717107859607) (lf 105563585773596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 972852294557827080) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 8781316788803793485836) (lf 16443662549) (lf 16443662549))) (node (node (lf 221195) (lf 711654507528044572) (lf 221195) (lf 221195)) (node (lf 4362592303) (lf 112162400469046) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 882790749048438804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 9002983994349209714758) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 1543626759) (lf 1543626759)) (node (lf 3825541159) (lf 918841539252813888) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745161) (lf 9297933724652820332584) (lf 57730333745161) (lf 57730333745161)) (node (lf 13134604257418583777348) (lf 1130534361507938372) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 95117487743109) (lf 3318163) (lf 95117487743109) (lf 95117487743109)) (node (lf 385041) (lf 6420178585559972954128) (lf 385041) (lf 385041)) (node (lf 14966907023) (lf 9298122879135705120814) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639725) (lf 140753864188020) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 900827137522073616) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 698136016963354636) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798732086116386390070) (lf 1153022669609173012) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10551960982613777399830) (lf 878307491057238046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 138551887888456) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1130494776001740822) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902529086) (lf 1153056760375722092) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 954875276826345539) (lf 12416524425) (lf 12416524425)) (node (lf 128107668906181) (lf 9371810772940340330536) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 1071965573368102982) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204103) (lf 3260777) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308953267) (lf 6641611572038928285712) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 7822338327135587500096) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 7969741112153366380552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 11274616867) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622761) (lf 139649252048936) (lf 12416622761) (lf 12416622761)) (node (lf 48934106603593) (lf 1130534357749841932) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 7969876236634862157862) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15101075601) (lf 954870334661230632) (lf 15101075601) (lf 15101075601)) (node (lf 1663171) (lf 139654889193596) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 140747891458070) (lf 1827031) (lf 1827031)) (lf 17249050849))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 123158188507280) (lf 878297596391964716) (lf 123158188507280) (lf 123158188507280)) (node (lf 46734412128261) (lf 6715371533333206204444) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587295) (lf 1130511269750145062) (lf 17114587295) (lf 17114587295))) (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485291) (lf 1008918479804039244) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 8265060171711282511912) (lf 15638012041) (lf 15638012041)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961376916589078724614) (lf 3482023) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 7895990169053459496976) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 9371900864724097204300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 7969822176946659196936) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230220957683957892) (lf 11677319203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007677) (lf 109962706092076) (lf 1007677) (lf 1007677)) (node (lf 1549287205854937160) (lf 1130485979371716622) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577896665) (lf 1153049059096592422) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 125356406571176) (lf 900815587818102830) (lf 125356406571176) (lf 125356406571176)) (node (lf 1630279) (lf 9371900838335818137628) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 882806692436803640) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 3260743) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 9297978762848117375020) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257833) (lf 140751984877656) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 65424767508531) (lf 7822338300747308433424) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771141) (lf 1130485978969063432) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 8781623031379431981064) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 14227767363) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 139649654702126) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1071941932995690510) (lf 2056413) (lf 2056413)) (node (lf 17248755897) (lf 9002902928456405270596) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 1144013269854871604) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 7896107270340352737310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 891820488761327684) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 112159850332176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1958091) (lf 7379562416274619760686) (lf 1958091) (lf 1958091)) (node (lf 9224444023324234301610) (lf 1108015261108060268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 878287698908119056) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 123155772080156) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 1130533257969762312) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549813) (lf 1153040261258608652) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 139650191573046) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 1130522263658627092) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675216444) (lf 1153052359779008582) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 1008911876090257472) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 7822203205952626606120) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 140750642249755) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (node (lf 368657) (lf 9297870661063897497616) (lf 368657) (lf 368657)) (node (lf 1679505) (lf 8265060178308352278580) (lf 1679505) (lf 1679505)) (node (lf 139104127393965) (lf 7305541231908302716936) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 963849490866397200) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423445291048) (lf 94569274638376) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 135804653068487) (lf 828747552983023628) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880247) (lf 1153051256911921172) (lf 16577880247) (lf 16577880247))) (node (node (lf 12819095695) (lf 963857187447791646) (lf 12819095695) (lf 12819095695)) (node (lf 12953575609) (lf 138552156323916) (lf 12953575609) (lf 12953575609)) (node (lf 9298167940976408625308) (lf 1130512368188047382) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445881521099734106334)))) (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 417827) (lf 918841537910636588) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 7527046286976412385308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 1130522264866586662) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454791) (lf 3506497) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 1144026468625399884) (lf 15772000427) (lf 15772000427)) (node (lf 5167996939) (lf 9371909852132142661672) (lf 5167996939) (lf 5167996939)) (node (lf 15638257831) (lf 140754334302278) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 3342709) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416622771) (lf 9371756716550672252944) (lf 12416622771) (lf 12416622771)) (node (lf 48933972254741) (lf 9371909876321398472788) (lf 48933972254741) (lf 48933972254741)) (node (lf 909417) (lf 7969876220142187741192) (lf 909417) (lf 909417))) (node (node (lf 47830836371475) (lf 13087703092) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 123156845821996) (lf 1564851) (lf 1564851)) (node (lf 14564384969) (lf 1130504671069667342) (lf 14564384969) (lf 14564384969)) (node (lf 17249001657) (lf 8560172056890246201400) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 873778601320824964) (lf 3326217) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1368103) (lf 954858784151855150) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 7379454321087469649950) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 942183) (lf 972878684984377400) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3244363) (lf 13624270987) (lf 13624270987)) (node (lf 3154436111) (lf 1144037459110920259) (lf 3154436111) (lf 3154436111)) (node (lf 12249124504285601103884) (lf 7822338316140471222316) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 128108474212521) (lf 1071984265065775208) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140957193) (lf 3539325) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508503) (lf 9372080975723843518480) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 1130504670667014152) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 1153049057083326472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963857191810515078) (lf 15033172035) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 116560312827956) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 1130538755930636302) (lf 2056415) (lf 2056415)) (node (lf 1153056760913395896) (lf 9002983993249698086980) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427527) (lf 918841538581725238) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 9298122870339612098590) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130522266879852612) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136196747268) (lf 3211609) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3154485265) (lf 138548129792016) (lf 3154485265) (lf 3154485265)) (node (lf 1630351) (lf 9371810776238875213870) (lf 1630351) (lf 1630351)) (node (lf 8389501029) (lf 1099009161364930670) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 774698305241579536) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 94568603549726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1130537656016338952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 1153022669206519822) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312397) (lf 963877533110681628) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 117660629778496) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 1071941933398343700) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 1153051261475323992) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 1144019866924638272) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512009) (lf 7379508369780556333096) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 972886377069330459) (lf 2007269) (lf 2007269))) (node (node (lf 7526974222789667537028) (lf 3195235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532497) (lf 7379454313390888255504) (lf 532497) (lf 532497)) (node (lf 15101173961) (lf 7896107283534492270646) (lf 15101173961) (lf 15101173961)) (node (lf 1135037413930401964) (lf 7969633025762309292040) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981059645083369476) (lf 1135014318145765392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107974313) (lf 105564391079976) (lf 101717107974313) (lf 101717107974313)) (node (lf 8191327264458147414166) (lf 1130512367516958732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1153040261929697302) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100797085) (lf 1144001175226966046) (lf 15100797085) (lf 15100797085)) (node (lf 1597507) (lf 138552693194836) (lf 1597507) (lf 1597507)) (node (lf 6510338079) (lf 1130531059885998102) (lf 6510338079) (lf 6510338079)) (lf 9408965512754617893054)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 12148088965) (lf 1008913530458210348) (lf 12148088965) (lf 12148088965)) (node (lf 125907571875973) (lf 9297942725255005323292) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321433) (lf 1130533259983028262) (lf 15101321433) (lf 15101321433))) (node (node (lf 110512261177481) (lf 3195205) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 1008922877850550356) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 6715398563727063498796) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1130533263338471512) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443154611) (lf 9297978747454954586128) (lf 16443154611) (lf 16443154611)) (node (lf 102762089264516544363790356) (lf 9371954913417183887446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 1153029265873731592) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044239291965458) (lf 12885426211) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1466539) (lf 100067235512366) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 891797947900542990) (lf 761931) (lf 761931)) (node (lf 17248985321) (lf 1153030368606601272) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1135014320159031342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 6420241643651337650206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 1062950677531951160) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3440973) (lf 42333143932939) (lf 42333143932939)) (node (lf 34637770711055) (lf 86871082516496) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738501) (lf 7084360467899201519662) (lf 14832738501) (lf 14832738501)) (node (lf 7449976939) (lf 1108013062084804712) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 95667980976156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 1130512367248523272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 1153055654153191432) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551422750854) (lf 17046683683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 139650057355316) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 9076861041537218084932) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981128999046) (lf 1008913531129298998) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57730333745221) (lf 7527046293573482151976) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 1062957274601717828) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3473755) (lf 95118293049483) (lf 95118293049483)) (node (lf 385065) (lf 7084252365015470014480) (lf 385065) (lf 385065)) (node (lf 16040681671) (lf 9371864819434403758126) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429645) (lf 140753461534830) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161207443) (lf 878300893047848976) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 105563719991326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 140747891343368) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 9076861011850404134926) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 878296495940796446) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 112163608428616) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 140747891441684) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 9076870070726705397868) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 1135017070347386952) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270277) (lf 9297978760649094119464) (lf 14564270277) (lf 14564270277)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582788) (lf 3457381) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 7527046280379342618640) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9371909859828724056118) (lf 1728595) (lf 1728595)) (node (lf 8523735143) (lf 1153003977105915912) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516339626117) (lf 13087506460) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639145) (lf 117659019165736) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 1130531059214909452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 8560118003799113007142) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12953297041) (lf 878307491728326696) (lf 12953297041) (lf 12953297041)) (node (lf 680003) (lf 139652339056726) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 1130537656955863062) (lf 15101321431) (lf 15101321431)) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 15369412781) (lf 878300895061114926) (lf 15369412781) (lf 15369412781)) (node (lf 7822338331541218279556) (lf 7896125283639350624284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821465) (lf 1130537658029604902) (lf 17248821465) (lf 17248821465))) (node (node (lf 900812293645844612) (lf 3342661) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218155) (lf 1144030866671910996) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 7822203208151649861676) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1108004265991782488) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 16443154581) (lf 9298023783451228373008) (lf 16443154581) (lf 16443154581)) (node (lf 119311307530389) (lf 1130481580922486792) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 13423370312) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 116559910174766) (lf 2056363) (lf 2056363)) (node (lf 104576584825608356753915930) (lf 1044920335231418382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580601) (lf 1153055657374416952) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 9463472261) (lf 3424531) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 954862082686738484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 7527091324072197799966) (lf 15503909063) (lf 15503909063)) (node (lf 1876163) (lf 1130537659237564472) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 98965710602256) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 7896026214343152943150) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 1130534364192292972) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940489) (lf 117660831105059) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 109961632350236) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 1130522262853320712) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662517) (lf 1153012773467504652) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286299) (lf 878288799225069596) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 116560447045686) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1130511268542185492) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 9076770970644182138950) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 954868679756505152) (lf 2751782921) (lf 2751782921)) (node (lf 12101532535098123534404) (lf 6641611585233067819048) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906709733) (lf 1098986071620747332) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362444841) (lf 6641539514444890226704) (lf 4362444841) (lf 4362444841)) (node (lf 16040648847) (lf 7896026217641687826484) (lf 16040648847) (lf 16040648847)) (node (lf 130307900154029) (lf 140754334679156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465171) (lf 918813493921603600) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772813353) (lf 117658348077086) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 698139315498287116) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798700558169410289718) (lf 7969876226739257507860) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 139651399532616) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 1130504671606538262) (lf 14832803997) (lf 14832803997)) (lf 14093884496544902398014))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 15637881001) (lf 954875284275494988) (lf 15637881001) (lf 15637881001)) (node (lf 119310502109321) (lf 7822320299542938452008) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 1130534361642156102) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 6715398548333900709904) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 9298077853035035983936) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 8560036922513145774088) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 11274838056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526441) (lf 95669054717996) (lf 12953526441) (lf 12953526441)) (node (lf 53332287348809) (lf 1098963530625744908) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805189939383) (lf 1153029267886997542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 105563720745104) (lf 963877533915988008) (lf 105563720745104) (lf 105563720745104)) (node (lf 1728707) (lf 6198817663272125448220) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 140747555692566) (lf 17114587351) (lf 17114587351)) (lf 17249050817))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 123158188490896) (lf 878300894926897196) (lf 123158188490896) (lf 123158188490896)) (node (lf 55530505150469) (lf 7895963154052764991516) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843297) (lf 891803996086911014) (lf 1843297) (lf 1843297))) (node (node (lf 9740205152082650513412) (lf 3375425) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90068884478223274941366282) (lf 1135019264605519939) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 7896161319033439420456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 140750776483867) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448974183116652550) (lf 3178869) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987412501) (lf 9297942718657935556624) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 9371909871923351961676) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 8560117987306438590472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248516) (lf 11677491246) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516123) (lf 112161729380396) (lf 516123) (lf 516123)) (node (lf 123709622509781) (lf 747682759824424974) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896633) (lf 9076861025044543668262) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1204363) (lf 3227913) (lf 1204363) (lf 1204363)) (node (lf 125355869667460) (lf 900827139535339566) (lf 125355869667460) (lf 125355869667460)) (node (lf 56630687899719) (lf 9372080982320913285148) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 1130511270958104632) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 3154468903) (lf 1144031961552699459) (lf 3154468903) (lf 3154468903)) (node (lf 12249052438445024641036) (lf 7379562415175108132908) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 128108608430249) (lf 140754334449752) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930791) (lf 9298077826646756917264) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 747682759421771784) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415253) (lf 9002983960264349253640) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782210711) (lf 14228676692) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 100067638165556) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1130534357884059662) (lf 1810587) (lf 1810587)) (node (lf 15638143161) (lf 9076689904751377694788) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1155205) (lf 3293463) (lf 1155205) (lf 1155205)) (node (lf 127005875314855) (lf 1144021519816441908) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 7896125284738862252062) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1130512371275055172) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664227982) (lf 116557896908816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1663119) (lf 7527136368864564609070) (lf 1663119) (lf 1663119)) (node (lf 1941613) (lf 1108015258960576620) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 711647910458277904) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 138548935098396) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 1071941932593037320) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547861) (lf 9076861010750892507148) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020038606868) (lf 918820090991370268) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 109964048269376) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050138345532) (lf 1153055658313941062) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 3825541129) (lf 1008913531800387648) (lf 3825541129) (lf 3825541129)) (node (lf 110514274869385) (lf 7895990182247599030312) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 140750642962500) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362412049) (lf 9371657637358869921808) (lf 4362412049) (lf 4362412049)) (node (lf 1843401) (lf 8265105214304626065460) (lf 1843401) (lf 1843401)) (node (lf 1135037413930598604) (lf 7969624018563054534664) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801122309) (lf 963877532305375248) (lf 46732801122309) (lf 46732801122309)) (node (lf 1405158271937331240) (lf 95668786282536) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 135804653068439) (lf 882790748511567884) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 1153022669743390742) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140077751713934) (lf 963877533244899358) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 139651667968076) (lf 17248559295) (lf 17248559295)) (node (lf 1826911) (lf 972862741730230294) (lf 1826911) (lf 1826911)) (lf 9445881521099734106302)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 12148121769) (lf 954857684640227372) (lf 12148121769) (lf 12148121769)) (node (lf 97926681115941660810297348) (lf 9371720694350722990108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818524) (lf 1044926383417786406) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110512261111943) (lf 3522881) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745452171) (lf 963886874261880899) (lf 11745452171) (lf 11745452171)) (node (lf 12175328511995280900106) (lf 9298167911833444024360) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577847527) (lf 1044953871208480856) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 3162487) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740181) (lf 7084369458605781860368) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 9298167936022699835476) (lf 64327403610133) (lf 64327403610133)) (node (lf 893033) (lf 8560172030501967134728) (lf 893033) (lf 893033))) (node (node (lf 47830836371463) (lf 12214255651) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 138550008840236) (lf 1564843) (lf 1564843)) (node (lf 14564368585) (lf 882790748645785614) (lf 14564368585) (lf 14564368585)) (node (lf 16577798361) (lf 1153029269094957112) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 954870335063883822) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664485213765386246) (lf 7895963155152276619294) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843843) (lf 1130522266074546232) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 1144052852273938499) (lf 7449468967) (lf 7449468967)) (node (lf 13758980293) (lf 9298077842039919706156) (lf 13758980293) (lf 13758980293)) (node (lf 15638012073) (lf 1130534363923857512) (lf 15638012073) (lf 15638012073))) (node (node (lf 1224988445433233416) (lf 3359103) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 86871887822876) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 882790748243132424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 9076861008551869251592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 963870386419851410) (lf 15033983072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 117659824472116) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 140747891392526) (lf 1826971) (lf 1826971)) (node (lf 1108019664322756792) (lf 9076770969544670511172) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1613957) (lf 3440925) (lf 1613957) (lf 1613957)) (node (lf 819750800968704134) (lf 954863182198366262) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57730333745223) (lf 9371909846634584522782) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1044942872669356059) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136398098436) (lf 3277145) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 385069) (lf 139647641436176) (lf 385069) (lf 385069)) (node (lf 1958111) (lf 7822320302841473335342) (lf 1958111) (lf 1958111)) (node (lf 8389501005) (lf 1130537662861443182) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 878296495001272336) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1107970729612066824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1153029266276384782) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14832345237) (lf 1134992876326379548) (lf 14832345237) (lf 14832345237)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 1098963531162615828) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606975724) (lf 1153052360986968152) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 10134610055) (lf 10134610055)) (node (lf 12416524455) (lf 1144021520621748288) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906183) (lf 7379517376979811090472) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876165) (lf 972886381565771846) (lf 1876165) (lf 1876165))) (node (node (lf 7527046280383705464964) (lf 3228003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 6715389541134645952528) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 8265060179407863906358) (lf 13758963857) (lf 13758963857)) (node (lf 1135037413527748780) (lf 1152999579059339272) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516339626131) (lf 1143993478645571600) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 109962437656616) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 972862741059141644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 9076861016248450646038) (lf 16577781943) (lf 16577781943))) (node (node (lf 12953313425) (lf 1144021518340046878) (lf 12953313425) (lf 12953313425)) (node (lf 565315) (lf 139652204838996) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 1062934734277804054) (lf 8523604055) (lf 8523604055)) (lf 17249067261)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412777) (lf 1135014320024813612) (lf 15369412777) (lf 15369412777)) (node (lf 125908377247941) (lf 9371729701549977747484) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 1071947981182058534) (lf 1843423) (lf 1843423))) (node (node (lf 756683911430455428) (lf 3227973) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315234859) (lf 1135023662652096579) (lf 7315234859) (lf 7315234859)) (node (lf 1925323) (lf 7084333445201925619756) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 1071975468972752984) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 3309943) (lf 10671480971) (lf 10671480971)) (node (lf 12416622741) (lf 7379562399781945344016) (lf 12416622741) (lf 12416622741)) (node (lf 102762974726248130400632852) (lf 698134917183275016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 7969885227341442498568) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 12885450816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466523) (lf 105564793733166) (lf 1466523) (lf 1466523)) (node (lf 761883) (lf 1130512367651176462) (lf 761883) (lf 761883)) (node (lf 17248985305) (lf 1153040264211398712) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 1144021519413788718) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430052551) (lf 7084324430306089467934) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 1130533261190987832) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559941) (lf 3457357) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049777679) (lf 92368640737296) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 7822230230848925761582) (lf 15906480325) (lf 15906480325)) (node (lf 7315742795) (lf 1130538761970434152) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956873) (lf 3539327) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 972852292208517128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101521842143284) (lf 7969633027961332547596) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 237595) (lf 17046683715) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1130494775867523092) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 1153051260133146692) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 1135014320695902262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 7895981175048344272936) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3490139) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362461201) (lf 9297861653864642740240) (lf 4362461201) (lf 4362461201)) (node (lf 13624729743) (lf 9298113871936450363438) (lf 13624729743) (lf 13624729743)) (node (lf 68726792233005) (lf 140754334629998) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 864770297789153296) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 140746616168456) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975260759) (lf 1153051256509267982) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 52228882882575) (lf 878297595452440606) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 116561655005256) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 140754333892628) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 9076897092324469669996) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3178809) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 1144024269602144328) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012101) (lf 9371765736944066543656) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 1062958374113345606) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 9297933711458680799248) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 9298167919530025418806) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 6789149491433807593480) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670533) (lf 10603749406) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703145) (lf 123156577386536) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 1062934733606715404) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 1153022670817132582) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15100780689) (lf 900827139132686376) (lf 15100780689) (lf 15100780689)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1107970730551590934) (lf 1843423) (lf 1843423)) (lf 17249067201)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 15369347205) (lf 864786790463569966) (lf 15369347205) (lf 15369347205)) (node (lf 8412634141899923931268) (lf 9298077833243826683932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843417) (lf 1130538757541249062) (lf 1843417) (lf 1843417))) (node (node (lf 900812294115631238) (lf 3162439) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130303739125901) (lf 1008923970718318659) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 7895990184446622285868) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047028777) (lf 1130538760896692312) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296319124) (lf 9371810759746200797200) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704470319301) (lf 698139315229851656) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 1153030365385375752) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 13690830883) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 117659421818926) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 1130531059349127182) (lf 1827037) (lf 1827037)) (node (lf 16443449529) (lf 7969885260326791331908) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 963869282075697204) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036103) (lf 8264961087021922041886) (lf 14430036103) (lf 14430036103)) (node (lf 1925351) (lf 1130538758749208632) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888517) (lf 3391829) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780147877691534) (lf 100065222246416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 8264961095818015064110) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1099008061853302892) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940489) (lf 9664225296) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 112160655638556) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 1044920334828765192) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 1153022669072302092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 878296495806578716) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 117659958689846) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 891797948303196180) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 1153040265150922822) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 4764852231) (lf 4764852231)) (node (lf 7046766631) (lf 954870336271843392) (lf 7046766631) (lf 7046766631)) (node (lf 12101532535098123534344) (lf 6715398561528040243240) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 368681) (lf 7084261372214724771856) (lf 368681) (lf 368681)) (node (lf 1071978770662473870) (lf 8264961099116549947444) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590605) (lf 140753998405750) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509587) (lf 918841536031588368) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558569) (lf 123155906297886) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 698140415009931276) (lf 135804116164807) (lf 135804116164807)) (node (lf 113039213249465437307715638) (lf 7969885233938512265236) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10671546511) (lf 918821190502998046) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 116561923440716) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 882790749182656534) (lf 16980353229) (lf 16980353229)) (lf 14093884496544365527102))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749897) (lf 963882476215304259) (lf 15637749897) (lf 15637749897)) (node (lf 128106595131529) (lf 8265042157312772997160) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1098987171132375110) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750411) (lf 3342697) (lf 25840603750411) (lf 25840603750411)) (node (lf 1089971177462849682) (lf 7084333429808762830864) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309215443) (lf 7896161336625625464904) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 1153012773199069192) (lf 17114718439) (lf 17114718439))) (node (node (lf 954848892909928580) (lf 11543085091) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864792845495992488) (lf 98967589650476) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287332425) (lf 140747891376140) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372058511608756486326) (lf 7969885243834116915238) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 123155906789520) (lf 1008913530189774888) (lf 123155906789520) (lf 123155906789520)) (node (lf 1613893) (lf 6420178592157042720796) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 828753601303609382) (lf 14967038111) (lf 14967038111)) (lf 141304224555201))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 319523) (lf 900827139401121836) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 9371702679952213475356) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348696) (lf 1130512369261789222) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205152083120300038) (lf 3408193) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468587) (lf 1135019269370642508) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 8265105207707556298792) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 140750777180230) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 3195253) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 6715425569931664982032) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 8265105231896812109908) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449976937) (lf 1153022668803866632) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 116559775957036) (lf 1007679) (lf 1007679)) (node (lf 14564384981) (lf 1130494775464869902) (lf 14564384981) (lf 14564384981)) (node (lf 17249001705) (lf 7305793459875714990136) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597579) (lf 3260681) (lf 1597579) (lf 1597579)) (node (lf 125356406538372) (lf 918829986596020270) (lf 125356406538372) (lf 125356406538372)) (node (lf 47833655336967) (lf 6420223629252828135454) (lf 47833655336967) (lf 47833655336967)) (node (lf 827459) (lf 891813891691561016) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 3154468879) (lf 1144031966183538774) (lf 3154468879) (lf 3154468879)) (node (lf 12249124496039062568972) (lf 7822284272944942678060) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638241481) (lf 1062977065811017832) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 9298113855443775946768) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 1130494775062216712) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415221) (lf 9076770936559321677832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145159) (lf 14362001475) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 105565196386356) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 1098963530759962638) (lf 1827027) (lf 1827027)) (node (lf 1153056760913527000) (lf 1153030369411907652) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 13221601413) (lf 3326231) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 878307492667850806) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 9298113863140357341214) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 972885277557686299) (lf 1990851) (lf 1990851))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 117657408552976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827015) (lf 7822284274044454305838) (lf 1827015) (lf 1827015)) (node (lf 8389501035) (lf 1130538762238869612) (lf 8389501035) (lf 8389501035))) (node (node (lf 5570224147) (lf 878288798419763216) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322663) (lf 139648446742556) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 1153051256375050252) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164998020038606860) (lf 918841536836894748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 112163071557696) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 1130531059751780372) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 1153049062452035672) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 7046897705) (lf 1135012667535679552) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 9297942731852075089960) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 140750642700356) (lf 1941733) (lf 1941733))) (node (node (lf 112711552966797) (lf 3539297) (lf 112711552966797) (lf 112711552966797)) (node (lf 532521) (lf 6420223621556246741008) (lf 532521) (lf 532521)) (node (lf 1646737) (lf 9298167918430513791028) (lf 1646737) (lf 1646737)) (node (lf 1135037413930598572) (lf 1152998479547695112) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182836931262867980292) (lf 1008913528579162128) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1405158271937314856) (lf 98967321215016) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 135804116066455) (lf 1130511268005314572) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 7969876227838769135638) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671595665) (lf 1134993975838007326) (lf 10671595665) (lf 10671595665)) (node (lf 17248559289) (lf 117661971955796) (lf 17248559289) (lf 17248559289)) (node (lf 6510338135) (lf 1130522263792844822) (lf 6510338135) (lf 6510338135)) (lf 9445881521099733975230)))) (node (node (node (node (lf 155659) (lf 3293443) (lf 155659) (lf 155659)) (node (lf 11611218053) (lf 954870334929666092) (lf 11611218053) (lf 11611218053)) (node (lf 97926681115943859833552900) (lf 7084333436405832597532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818520) (lf 1130531060959739942) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772016811) (lf 963886881576763476) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 9372080988917983051816) (lf 1679563) (lf 1679563)) (node (lf 16040911047) (lf 1130531064315183192) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671497359) (lf 3211639) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025331) (lf 7379517363785671557136) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 9372081013107238862932) (lf 64327135043605) (lf 64327135043605)) (node (lf 202317522370664) (lf 8707745983091911983112) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 139649520484396) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638600) (lf 1130511268139532302) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577798329) (lf 7969885253729721565240) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 30239724199943) (lf 963865983540813870) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736542807803314182) (lf 8264898036627138740254) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843811) (lf 1044936279022436408) (lf 843811) (lf 843811))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 1144052856904466556) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 9371900847131911159852) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 1099005862830047336) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 92369446043676) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 1130511267736879112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101522781798452) (lf 1153051256106614792) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 123157382692916) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 140754333843470) (lf 1728715) (lf 1728715)) (node (lf 1153056760108089528) (lf 1153040265016705092) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1105927) (lf 3473693) (lf 1105927) (lf 1105927)) (node (lf 1035927981531660455) (lf 954870335600754742) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933166964745) (lf 9372080983420424912926) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1044942876092203076) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743115) (lf 3359067) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362461225) (lf 6346382602065745772560) (lf 4362461225) (lf 4362461225)) (node (lf 1826959) (lf 7896107279136445759534) (lf 1826959) (lf 1826959)) (node (lf 8389500973) (lf 1108016360619688046) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 783705504496336912) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1130538755527983112) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 1153030365788028942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832345229) (lf 1135014318951071772) (lf 14832345229) (lf 14832345229)) (node (lf 12953575583) (lf 138551351017536) (lf 12953575583) (lf 12953575583)) (node (lf 8389369885) (lf 1130537656821645332) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 1153055659521900632) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 954873085252239432) (lf 11342766217) (lf 11342766217)) (node (lf 119310502125705) (lf 7822239234749645635624) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3309923) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691405331) (lf 7084324422609508073488) (lf 3691405331) (lf 3691405331)) (node (lf 15101141137) (lf 8265096208204882935862) (lf 15101141137) (lf 15101141137)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 1144021517400522768) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719529) (lf 112161460944936) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 1130522263121756172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 1153055655092715542) (lf 16577650871) (lf 16577650871))) (node (node (lf 15100797073) (lf 878297596123529256) (lf 15100797073) (lf 15100797073)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 1071941933532561430) (lf 6376054815) (lf 6376054815)) (lf 141304359002337)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 15369314437) (lf 1144008871808360492) (lf 15369314437) (lf 15369314437)) (node (lf 117111747289221) (lf 7822320292945868685340) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305049) (lf 1130534359494672422) (lf 15101305049) (lf 15101305049))) (node (node (lf 900799099506311300) (lf 3260741) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234829) (lf 1135023667417153620) (lf 7315234829) (lf 7315234829)) (node (lf 1663115) (lf 7379481350381815316524) (lf 1663115) (lf 1663115)) (node (lf 15503777959) (lf 1130534362850115672) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 3342711) (lf 11745222795) (lf 11745222795)) (node (lf 16443187381) (lf 7527136352371890192400) (lf 16443187381) (lf 16443187381)) (node (lf 102762974726246480931749908) (lf 1130480481410842632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 8560181037701221892104) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044239291965446) (lf 13087801408) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056371) (lf 109962840309806) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 972862741193359374) (lf 778315) (lf 778315)) (node (lf 17248985273) (lf 9076861034940148318264) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 900827139937992756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 6715398556030482104350) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 1071957876786708536) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3490125) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 94567664025616) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758931085) (lf 7084369475098456277038) (lf 13758931085) (lf 13758931085)) (node (lf 7449960523) (lf 140754334580840) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956873) (lf 107214463729699) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091751) (lf 100066027552796) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 972862740790706184) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549875) (lf 1152999579327774732) (lf 16980549875) (lf 16980549875))) (node (node (lf 253979) (lf 17047249022) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1130504671472320532) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 8560262136579375169606) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 900827140743299136) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 8264916056523206393896) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1071964473856475204) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3539291) (lf 112711552835723) (lf 112711552835723)) (node (lf 532527) (lf 9371648630159615164432) (lf 532527) (lf 532527)) (node (lf 16040681615) (lf 8265105211006091182126) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639757) (lf 1130538762775740532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 900799095143424016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 112160789856286) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 140754333794312) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 1153055654555844622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960965571011592206) (lf 864777994370547742) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 117661166649416) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 747682760361295894) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902529118) (lf 1153055660864077932) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13356032135) (lf 3211577) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 954875276826345507) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490495625) (lf 8265006128515753967656) (lf 13490495625) (lf 13490495625)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 3211625) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282388627) (lf 9371720687753653223440) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 9371954895824997842998) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 7231871349203642138632) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136348821) (lf 13087522846) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 138549740404776) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 1071941932861472780) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 7305793449980110340134) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15101075613) (lf 918841537642201128) (lf 15101075613) (lf 15101075613)) (node (lf 1630403) (lf 139653010145376) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 1130538756467507222) (lf 17114603743) (lf 17114603743)) (lf 141304358772929)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 15369412741) (lf 878307492130979886) (lf 15369412741) (lf 15369412741)) (node (lf 8412670170696942895236) (lf 9371864809538799108124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821465) (lf 140748629696550) (lf 17248821465) (lf 17248821465))) (node (node (lf 900812294115631236) (lf 3211591) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15906218125) (lf 1008923977362178134) (lf 15906218125) (lf 15906218125)) (node (lf 51132458639373) (lf 7527082324569524437036) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282128667113555558440) (lf 140751984590875) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745353871) (lf 3375485) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 7896107262643771342864) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 8560262102494514708488) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 13690830915) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004372394033306) (lf 123156980039726) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810643) (lf 1062934733740933134) (lf 1810643) (lf 1810643)) (node (lf 17248887001) (lf 8560181070686570725444) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 96218610196615) (lf 1008913530995081268) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503777927) (lf 9297978755151535980574) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 140754334187576) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932933) (lf 3424597) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260774) (lf 105562780467216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 9297978763947629002798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187981) (lf 13087408144) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 116558702215196) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 1130531058946473992) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 8707745985290935238668) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 878297595318222876) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 123157516910646) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 1153049061244076102) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174537) (lf 963875879145463872) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 7084333443002902364200) (lf 13490512069) (lf 13490512069)) (node (lf 15638241477) (lf 1107993270875504708) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362444817) (lf 7379409277394614468624) (lf 4362444817) (lf 4362444817)) (node (lf 1679561) (lf 7527136372163099492404) (lf 1679561) (lf 1679561)) (node (lf 139104127590573) (lf 140754334695542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801122323) (lf 954842291477438480) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953542185) (lf 138549069316126) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 747682759690207244) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783987) (lf 8707836061681529323540) (lf 17114783987) (lf 17114783987))) (node (node (lf 12819095703) (lf 918841536971112478) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 117661435084876) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1130511268676403222) (lf 14832738461) (lf 14832738461)) (lf 115457101795695841518534718))) (node (node (node (lf 9740061023700435124228) (lf 3440955) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 963882483530252364) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638143177) (lf 9298059825442386935848) (lf 15638143177) (lf 15638143177)) (node (lf 7986798663) (lf 1130537660177088582) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750407) (lf 3285391) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 7379481334988652527632) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7896161338824648720460) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 7231952413996934955016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248530) (lf 11543273516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516157) (lf 100067101294636) (lf 516157) (lf 516157)) (node (lf 12691792317210438565960) (lf 140754333827084) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249001717) (lf 1153030367398641702) (lf 17249001717) (lf 17249001717))) (node (node (lf 123158188507292) (lf 1135014319756378152) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412161093) (lf 8264852999531353325596) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 1130504672680280102) (lf 2089183) (lf 2089183)) (lf 1157564759124213952))))))
set_option maxRecDepth 524288 in
private def p36362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7a1a0c341068e0e7a8a8c883122d453e48e88eb0c651d7633f83ef221e151c452875d1133236448a481190222262486c91b121945364498080a297081c02a90d18d024342044c6b90dd1021e04380010111452619d8252a28f0fb4019840ca28b14e418f81aea2770fd489d51438d0642fa8a0c84b10ad430e147839e9127430c449513f8066447289dc04b227544f610386830471420e3459082a27711e420f50c7840e0c9c8638086a2730aac11b51378396010c850513587de19fc29e8430a1fb0c9c18390a521f944ce00b80230cd2148c20f5131a2360212897c89d12362084042512d8a4a05f2895d021113d44a646c8866a24f190c38245558c9a1a7a2a8c5550aa216e2890d1210d3d449634f9123885e448685788f4a23f0ab411b511d87da195c284840ca23720ac859c883114e10ba216c3ef085915c61fb8465216515be2b785a70ae1446627b856ca22f142c20650b58cd2148c85a48e987ea23a288ac0330109444e19790fca22314fc5eb510f8cfe151c218510da1e2015c47d808510532364414510b80ce026a1a9c69300d6110a1a8c35107160d4a097c03b025e437a87ec20721f9442601f806b0135441e4318837922220da882c5590885440e00d80170351440600b81aaa1ff431404250fd8cee017c11c50fb840e0514193823921f30654432884391fe210a87bc1b70f6a17a41e487db1fba076287ac5f9086a15a280fc077203d40b62fe856c83630f6c81641ad836200840d650f3808a0882376c14b02f51bae37686370dd543c633a869ea1df19b4114451f8a3e16e2876cb53169e0d645a850eb87a60d2a874c14b0355439e31a86370e0923f644188fca1cb052c0c050e382ee0c72870c0a50241437e05280eca1bb1a5412a50db879a40d2439c91910e5436605280eaa1af07040dd80ea920f247448350d59fde1c12869c289005542fe02b90bea1a30ca411c50cf8d0610be1f7842ea19b0fbc0318430a1970bc41cf50c98d221922863c239218b223441050c3923a208a860c88d11e942fe1f7842f217b020c85dc89d1236208285cc287057942de2888925117f246445f50b587ea11ec859c041083d248632487bb0e3616e240ac921102a42c646e860a88170fb4205442b87de10aa857c91b113942b61948c6ca157019c04b47c18f661f02854cac7157a063c55947178f761c5c2dc50a78ca2114c34f50a586c6217c48d887481530a1c0548120a1471d3c3e750a1829605f2079c60307ba1fa2077c0ef003203ca84fc3d10f721d7c3fa87e6a1330ec436a87c48fa3238c472888a8b271ee41e885f70fee1f9c34685d30fa21ae40c244ab8bee4262253c4a70b2612aa84ec5bd0afa181a84dc7b70bb21d043e950998f721fdc84bc3d10fd142560da860b0a1a0712849c5dd0fa1424624a87bd0bfe1bdc3f4838d0d8506163db87cf0fa21c54331864882ff05fc00d8184813f00fc335831704f2089a04ec09f002e0272847c04b0835201e27f84cb0ad5201600a88071009423630687dd211724b446d508987b61faa843c661210b09c43575083867209d4129505f87ee417a1a2c345067e0e7a840c0a9056e048282ac00d0002415283fc2f9073d41f63a487aca0f70fdc2348689088541e6178834ca0eb077483a8120a0ef012c0c05075804a06aa466c91b11e9203640688cd0b0507460dd81d0a0e7052c0d747eb8f721faa838c8ff10f141ae1fa906aa0df0fd4026802aa0db190431a906b8842137c20f50698cca12ec20c49098bae16e241ec91d107920464088908a0cf1304263855f0b7141966d28da30b71418e336804d083941860ee81a9004a048282fc55908ce110a82ec50b17a9416e0a6839ea0b3052c82bc04906360602056c1c101594156328869f201a1032463c8ff11992156463885486270c4c33587190ea1414e107802aa097132c825503ba0762152828c6ef0585207e42a881f209f236c306504d8cce1ba2825c4c9058541263dc82550d221a543f550478d2a094a822c1510351410e25a82a0a083052c0d4503f96a607ac59c503d8e06047c161503b925e236a81cc17502de00aa81bc11f206b0a1c16150338bae14ba818c1f103ee2cb2817d0190c1940b63dc85ff0e061fa2815c1e9166540a634b8254a04f2254418c911106140961bd8b78907f23fc41f50238f6e1f42810c91d1125407e34b8252a03b236c460c92f1181406e42588dca0333f8c46e48c7925e247a462c8e5118d205e40b88c4a02f2d845e881e9168d40562ee84bea027160c449891d119540461bd86ad0f5d1f963dc87e4a01f0034000865108161a7c806c893123a23da805c6b90dcd402614382bea00f206c4945005815e24063629000903320644804ff3875e3fca801c92d123d400614382a09fff1edc37187d29fd31ecc7f44ffd9fd60f827fdc8871097248c425486f924621ba7fcc3f907f616e22a6c4f50a993fde1858fee9feb056439185309fe7173c36787c49fe30bc47f7c287073d3fb60da85cf03892bc617082eb15e13fae7f188869fd3173c3e148e98cd2107a446c91b10bd207640e888c9007200c47486329fcf052c0154fe589ee14c27f1c92312413f864428fdf925e21527eec93310b7239442d492d925e24b27edc0af05412146496892f1109206e40d88508c2306dc2f583bb03b1183e30885910c1d) (ReplayFast.packedGroup 6 0x1a7a8f5c657081947a6292841ea3cf18041ea81e4a3cb0aac11b50958d060aac84a51dda3ba0412883c2ab220d45d608291750865478e8c18232a3c32c3c0c78b1ea3bf0bcc0ab51dd906e2022895d12b086123a629588e8a3b301ac81f51d78c0607928e0c493015946de32d86aea3331e6429a518d80b60aac33b8236a30f1a3c2215181a19e44a489e517b8f621c543d7516180ba443a8a2d0c7219d44e6332841ca2231aa43c687990e421922887d0cf0d060aac863510d863e1df2883c105220e08da863c8a7214721a411b50998d22094284ad183047541d641f8014a0c31a5c221503f8d12110a818c5c321293fce12d918c925f1144886492384be431a48ec67723ad1d76030875c9237113c888489980c2226248cc06322f5244e0369060922301b483a490387ea476247fc073228923ce22691c091e301448db48ef86524602476c0552331239602a91388c53017c31448e380c6458246cc3ef221d235e031918691ab1ecc84c45938f6e428a255c5930955234e818903e838b06d40e241db836e076a0e3c1b5038d07260da81c8880f0fb4203440987da1022207c3ed081d07660db81d883af06dc0eb423b840e08ea119c207046510c61f78430846f081c11b4235840e08d23ecc7b50fb11f7e3da87de8fb71ed43ed47d78f6a1f5a466c7b31fe51f0e3d987c288670fbc21947c58f661f123eec7b50fb9223e22988cc90bb223c42e4853911e214a43fc8e510fd22de47288e29107239445b48139106204a415c883105521ae46c886a901f236440748a591b22292422c8d9108919664818658916b240c45a48a9920622a241cc9031071052648c814890fb248c43e480b9246202a458c92311612206497888090e324bc43848d191fe244a246c91109190a1648e8284905f247441748019236200232cc8f30cb118ce4788632919f23bc31948ad91da18ca2cdc8d70b3522ae469859a9103233c2cd487f91aa166a43ec8d10b351236455848c90d722b4246438991020e2241dc87f0711202e43e8388850b21ac14241499076052200ac80b0029202640480149003200400a480f901e0052409c8130029476e32186e6a2b701748ad513d80c644f28a9c44f22a5433e03190cea1271edc849508f87ea423a84bc7b9212d41a61fa9068a0bf01d482f50878d16421a840c06f2101055e0df81568e431eec39047e38f721f8a3f3c7b90fcd1fa63dc87e888370fd420d442187ea1082361c7bd0d851f3e3db87ce8f9b1edc3e647cb8f6e1f2a221c3f70885140e1fd850283cb06f40f247d38f6e1f4a7f4c3b31fd110761fa841c88330fd420c504780e6411a2b1c5ff0ac5469e34991a6a10701cc84140f38f7203ca814c0772051418e1fa90629fff17747ff51d9896e10728a8c393071a0d32860c45322a108e633b8207218208e288bc453222d45b60508104919b00e488b435388de0fdc2ab835290bf19d442f88cd21e13fc61e98ff0a28b052c8ec427380d209cc8a44869910621a244ec26122d9217e10383ef10be227411c9145086147661a481ae908f1c4c2a3832f108d42ce33a90b2a2a300e4853900d222d43f613090fc908f06543ad9151108d475e13090d12183430434f50478692411a8eac5af0ae533ae195854719d5474e19d91d18d2a093a8e7c5112377237445ec9231179445e1f68651222d14a61f791ba8a3f14a428f440d87da10328e6c207047145b6103867722d9472e0928082a39301cc1a490dca38f19d421751c58006020a8e1c1cb02f5470632790f0a37f00c404251bd822e00aa8ddc53f0861447e103911ea3730ce480f51b78cee44e28dac12b010546ce33a9122a2931a548a451b1853a0e7a844c6b90f8e1b9247ec8fd1055158e38190888abb158c2ae51af90d218cc44188f088db01d423651ad90be246c8d5c82100fd146e28d85b8a35313642dc51a787ee01d42b38442a34b04a403f50fb80be43ea8d1c5d70a6146860078104a303097c02a8681230142362f4908c802319e4008519f87be07ea8ccc3072331467624785b8a337195c2878732a333097c19490a521a1465e0828833923620ca87cc057028a0cbc2a390f92279465601e809a91d7197c475490b90d21ccc441890aa32707740d55191826a025a8c7c041012d44ee2ff8ff891d7149489d487b925e21ec1c44879a31e21e2008c6b30eb6243c48b891d110623ac4238633002206528c7c8ff104d463610381290556021c8628232a317142c01c816aa1ff43fc89cc20704b644e28bdc53f22f546264158883114e10b28bdc3ef04be1a0c8bd9187864e44f28c2c03d012d460e8838104a3034344389875b22a221a28bfc76f06a114de01e80948a6714cc2cf8536a2d3018c8b4517d8ede15ba20fc3f5083d45ee8948430a2f310bc8bbc10522eb20dc45051738b5e16a42b45171894245be14b8b84827700ec09d80949083246c42046298c52188c8b6c327047145ae2d785689133189c31286230a8e443c19588a511321d6a186c30d073d45a689a912921a3081c8685167863205fa882c145032911b634483f708da44128b2c4fb0b71458e320802aa2c30fbc197910f227a44a689488a48abb15742dc515f83ba06b28aec5f90b7144be89790cea2b719ec21751598396010c07550b3a16621a28abc057085d45563af8648a2a7015c89a43478e32)) (q (ReplayFast.packedGroup 6 0x4a4931527f82863cb422886751ea60144094911b04ae49f60a180871e5949ee264830aa4f319b40268420a4ef00bc85f527585220e7a939c4c91f81472e0178051239549c602a911ea37309b48dc526d8256021a92ec04d083d465e2178fc08aa7154c2a785b89fa7117c933489d862a05ea185c30b1fa21c2c7e9430b82863cb492e812b1e8a01140a18f2d24ba04ac7a292651f6600cc8cb84cb1f82227402b830b24da0212937c61d0b1d49b60a18f2d232e132c7e0805706163f4c7638ec31042223488f8f8500de48da932c65f08ea499a92ed19706163f4c0a18f2d1d8e3b0c92e8fc100ae499444e844b1f6649bc410888d223e49b47c2526f82863cb47a2802f00fd49967e9925d1f820c2c932921d1f0949969328fb3232e3b1c761926d80de49ae0269236a4d3012c4745267808e240a932cfd324ba3f0433d81431e5a0c2c931c033217d4986254925f916a22aa92ec4cb232d48de1389236a353197c92244d589aa46a288fc67d223d465e8cb8f52a4b7050c796802d00623d8492cc27b0cc2495618a8226a32f050c796812906163f4c92a8f4524b200b400180331f6619848cb8821010e1114481519782863cb409482af00a2465a92cd2551e8a050c79681291fa6014418592531042223485792571f0a49647e08469210d496644e915aa4af19f4472525582863cb40948fd3055e0144185802f014242a4929c14300fe3cb2921c67d005e04949215251889610ba927c4910d854936178834ea49747bc410489d82863cb444e844b008e3eca921c2b520f7020c862823686170c2c9218fd1249641ec0228f44a497050c79682651f2e01347d987a508aa3f2283dd2431fa200b400b825702863cb412d826502563e147cb868b210601241298f6d1ec20c7c02981450102208442081950a7241ec7e0853f0f4a3f22924c8a5085d42a68cb88208617050c796830b2152095c0a18f2d0cc2089c112924904ca3e5a924c25702863cb4800825b1f0a1a2c1b6824ea48f01cc91b524588c61072921c14304d23cb2920c69704a142a61348fd0866f00bc0928336923720b4217489d82863cb4222844b11390cde02892408617050c79683371f2e0c2c12d8f84866f050c1328f2c8617095c0a18f2d1d8e3b0c1348fd10cc248dc841868b044e089403b806f06160a647a9839f02520cdc12783d91f823db40a18f2d0f4a3f242b7891b09ce42a2920d15b105b42ec0404537900220b406441438286120429b92398282027229bc53704f23e5a915c32716d1463e02d92408a6f14dc91c8fd0a24b14e42194fd980be0c9c8e645379fb214dc7e04fd9a4563e1433b82590286018c8928fb308f605048c780651ea63f6430d84f1096e3d14920c0a1024e441a892d22b1f0a018c33b82590ca21124892523f88920184906523d8282025a91dc66b044d48e60a1922f8f3e3f628c2c141230948ae034803f04de026c2408142a44b0bc41e9834ea2cb16742b6515d80d2026a895c6610449050e0a08142a24313dc8ae45718a1610320a1c5711f82050c7e4912b1fa200fc8fe912104de3e12890c03f089a4484033806322ca3d840a5809710be11dc3288fb2a2cb00fc33a912100ce43047d98477012d44ae01f814304fa47f2890c257218f00fc8fe4571807e050c23590aa8a6f1c2c912414382863f0423581431f8201ac89084d91e89050e7b681431ea644847a2803b1f9214dc2b88f8500d209bc04c45718a7e016401d82ab0d0615c47e890c7114e21a48f282570139431e29f8431088e22767d9865f120515c6341844d04ba431c21845379eda14fc7a98059088a120c7e886750862229c43485371f0a09748f24537888a3db429f8f5300b2120c7e886750862229447d889f204201a423b8fb3111e3d8429b8257214d050e8908f450076019404a91211e8a3db40a18fc889b300ec04b414384ae02940328ec71d8609e4137827d1f2e3e147e8805f0cee22741938865111a210c47a90a71f6619b48378143032a14fc7e084650ae2135426c90630bae4592890d22f1ea644840329232a2433f247b6922f1ea60194890844508d648ac24185371f823ecc7e88f6100c214fc01b86752256445a890c4451eda3f2412b846b090611dc7e08fd11f66018429f86750ca2448421852378d16198491ac25304a2089c7f88224a45f48bc0938f6d1f9211ac7e0856f23e548c63368226a45f049c07a80af1f9248bc918856f00d648ce01f8096a46302747b68ac7215214fc7e0806b20c20dcc1a8522fa4160e341ec83cf054248b655c8abf05922ada915c04108ee0262914c66d0449489e294853f101b2034451522589923f4a911c5f90ad1488601f8094a43f19dc1318236a43b1a0c03182ad2289102601c840885770aec3488254a1330aec84c45218056066c090451b8a42146a294c0610a51486e39b8648a433028433f9178a42f0f2c1f452158c1621f446e517780ba456c1579176a4271a541285211851e1922907c52b0841483633a86512249482e30081e4814f1b040538290a413096446b52078e9214b2813c655014200dc14b80c9204e102a902c67704ba441a901c60503fd480629681808813142c20451ff8c0a07f28fec067012947ee0e18204a3f3017c44e51f7863214b28fac881109147ce29f8ac6a3e30cac2a08bbca3df42bc86751ed8c9e) (q (ReplayFast.packedGroup 6 0x3b1402b8d59099635a22c9c5d90b25203629e880d22694bee18b8222a5f3030c0e348898cca198c29648738bfa1dbc0d2856c86630edc19883e110e6222235fc7bd0d7e16e20bcc1790e9214ca97bc19d034600aa97ac5e90f6a06d42e1887c8e9b1cf43a68648a5e7170c05b52f18b8602dc977d01b0c154bb62e180b725d7406c30652698cd249a420f92e981c60742973c5af0b5215b2972c1db25c740ec30552e1925a3f7c1e492bd03b61bbc07a84dca3ab17e48ea84dca5bf1d4c0c390f6816f0ebc05b81c6a5bb123c25f52db8e821f3a946c7b325194b662f09022a5af1a6c3d652d58bf210f426e52d38e060b02968c3db058b1d9c2fd87e685830b141c682c0a59f1d9c2b148d58b7e205446a52cd847a0d42946d28d0f894b2e11e92c9a2a20afa963c3db0fd14ade2e992b6a58b13fc0ab52c380de0932960d1a720c20d3295fc6f5257b0f242f887dca577125c05652b98cce0892929c15924a54ade3fe9022a24f18fc89352b58b961f12959c71b0a05414607a9050a56317fc84b52af8cce088a956c4a90b2e181a955c66b0cce1f4a954c42309b94a9e2e588d48ff31fe4952c7430f9d042624b810901594a8e12390eaa543203c467529f877a1f6a94ec3ad0e561f0a94bc0d9252d4a6e14381110e060f6c16152998dea1f7294bc0cf00554a56178831ca51b21fc494527f8ea6061c1a84fd59faa128a93ec87310b149ee348824ea4e724b43ee526b85ee13ec0ab525d8cce089a92dc3b30b9e1b143e2525989ee15aa929c723063908b61168332a48f01bc01551eb81be0a828ecc11121b546961e487db1fba076a8cbc6c5095144e636282a0a027030c80951178eae1f6a809c3ff20263f9e7f384a6a177497c25150999fce1292809c3a90b8a030c0b181c89fe704341614fe7916a213a462c8c512653f5644189289fa319ac1114927924e22d42544fc98a5a3f0602591389f6701241104f97830e1d4c1a74f85847a0af27b6c66104453d4e02a844f0d06021485d84309e8b142c01c901308193cb63308ec7807e0892238c47123b13b1602891a491d301b47f3483b829e00aa416c683046d0aee03782ba88f300c48df8893222d0c2e28791ea8567048c85f40c78616134406342b18cda11cc933414380de4262063cec7018e012415840c7905a050c7968f5300a2031c7d980330566020c410888d08f23e148f2883b1d8e11e47c2867712f23f4241dc82d02863cb47a98051018e3ecc01982b30106208444684791f0a20ec18f82ab046520ee41681431e5a3d4c02880c71f6600cc1598083104220cc41190211d8e23a441d81d31d8a188c2068505226e3d1405081029d8b20b40a18f2d1ea601440638fb300660acc0418821111a11e48f28f849d8319dc85348e99f2e20b40a18f2d1ea6014423c8f851eda0c9c7f9483b9d8e052c41681431e5a3d4c02880c71f6600cc1598083104242bc23c8f85035206b403a85391f821a0c21842b385663d4a416c0c71f660c2c0a18f2d089649ca29dc0a104660bbe080818910090ace0a181291e59031e23c8f851d8e012c15880c71f9214947a9866d23d2107c7e0844522c10ac676384791f0a050c796825f04c63e5c92c8fd0818f031c7a282b124ca3f42158c1431e5a3d4c22c812924fa11e47c281431e5a3d4c410888d056223c47e842b1818e49947a240c79d8e012c23c8f851ea6050c79680c71fa2098c33b82b111d23f5432782b31f9211648e588fd0d3d0ace763804b05621494336841e8563111423c8f8502863cb47a980c71fa219dc1318149a396208444688e4818f3d4c0a18f2d024a00bc76384791f0a01444758fc924f63f04341844f018e20b48cb40c79d8e23ac7e481431e5a49ec7e0844f08f23e1434183ef0cbe0c2c3428f53024a0284017804b02b2081c0288ec11d8a107424d86af04ae472c4118821105e201444690af0192031c11b913d0a5210c41d782b105660bbc29d81491075468601884550ae13d8602282249d8f3d840a18f2d1d8e3e5c23c8f8504be00c47a98051061604a403f8821111a479434192729d8f3d8476391a11fa148be336925ca34311e47c281431e5a098c0188f5300a204a48d6918c9d8f3d4c23c8f850556050c796812904b609ec330803100a201fc4118821111a20cc8f2862d0f4a3f248d0883d02863cb401884791f0a081c7a98051100a02847a28045044e0bfc18b816b0a1a3f5223cc1431e5a3d4c028812924fe3f4423c8f9724b6420c3cd8f6d1faa3b1c7b09087088a1e940408fc91046209c2869021118e160c88e853f25193b1e93f8fd108f23e5c4bcc04924b111e60a18f2d04ca49fc7e88f5302520c2c34880511d8e3b0c843827108f23ecc1f6803324a6208c413882f20e248bc039924704a60114024831f1e8a3d84050897906ca0d8c40282e102b60312917d27f1fa209c484381431e5a09949178469252911e61388ec71d8649ac23c846300e64a567e48fc10ade3db429f8b72a527005c113529184e2089a947c39f0e331c6417e519782863cb40288463088a465a946cfb308c63f02944c2511fe2094a93fd28924fe050c79682691ea604a455a84e716d94a2e039833904a54a260a18f2d08a249ec7e05287809219ac18d8226a4ff0c2c93f9272a50b230c2a45283808e106a8f4c46123d14a0609490bea4c7) (ReplayFast.packedGroup 6 0xaec6c952fd8992132c6bb91cb1b45459e71b84c91c4d362613480330ca2223c206911d0a0a459c6b1812b2396020c6c480570996389a8b3d26d0376356c8b38d7a82fb06fc0dd804902f93b768448d151a5200dc97e825704ba349476e888f223a34749438d489dbb45246a68673112242bc3858d450d224a2c69085291db94bf697e86730cee3534692826d22914bf601b8651037e06ec34f90c111ee3474810840d223a14146a483190092060a844c651037e06ec13390890d3e430447b88fb204220a497e8d151a3a00dc206911d0a0a352402493218636060a844c2670ce219d4990882321124bf476e5321a0423b4a97ec03324da4bf2844cd4524da35da769c6770cea19cc338865126463b4c6a28edd899234c2769c033227e102c24d93211da613247654ed38cc63b4c76790891db93b4e33187150efe3b4c70f93258d724322990ce8126423a1a991c3f71a623a04743913f26431dfc73e531f83fa4c7631083e8a3ef06fc0dd85a50b6605f48fb817aa637199498953198ce61a7a98bc1bf037a15640d553158cca11cc989c4b508394c462728200a61b097c042530b8652292270cc7991c31458e0df81c122c5468627281fca2e3137c357510f8d72444435750a98b4a12d43cc86eb1c331e7c3e74c0b837e06f40d5494d8e8214c2204c94d1816102401f8d4088db111c6568e908813302c1cc82a1129a01347298d75005a04ac02484091d4e11b470c8457195309a4982446d98160e64150894d009a394c0168d7500921024753845704d237240958d9f00a2472c23c88211d2222348c68e110e163ae423684c9217e39d2236c6730cea3b0c73a855708ce4182204ce53025611b4204844b08aa39d474886890992132c82f8eb91b3e37b405082af00a242a48b7446d8cc2095c12d826504463844719868b06da094a204ce530cc2372423688231042209c81090af20e20c2c75e84091cea433c70882710d16088c97d825305fe38cc60bc31f06c510263cc8dc91ca606ec2d285b31d2214bc204850b08d232a40618c1688db04ac887916f01063a446f6805708da39d28b7c05300fd443e9368ec5089e367c70cc4cb1ce9373605081270191302e4a68c0b261a16dc2d2930b07fa128425f894d18160e64150916f261932b60dd81bd028232ae30e81fc9817443c6058cab099235a2655cc0b221e25342688d590e1a35c43428cab195a113c6b6879f1af932b601681290e1a35c402b80831046408401681bf038241bc0248d651ab619548d0830b1ada1e646bd4cab9ae20e64150825704b609946af8d6304a619841b682229817443c4a68c0b195632b438684d11b3532b63868cad009a393a656c12b0896409a655c02d099239c41348cab104613447628d92995719340df81c1204241bc72184a108ae102a650c7a11c55327e2688d8c98a71e7c7434c0b82560a5c4a6802d07320a842db81bf0b4a07049888c5304ae41bc024821304f612fc6058b850942388c700805500fe208444690d10f02397a605c5a50b6e12fc0dd85b30fa614d46508c9f181632b46558db98e56058c6e64ca18942388c72d8db9060e1b346504c598816224c0414c53a6220a5c4a68399054216dc0df85a50b66070483780490cc23db425f931322e24bec3e9853518a6096c7008db31c3212842878caa98a7314c3668c58a2e30a5c6fe8e2304b645c2989c297072a0d5c1329312a6230a5c4a68399054216dc0df85a5072a0704988835704ca09c483780491eda12fc989c31d18a61e4c2508e64a62309c4887868502560e6415081bf0382050c129906f1eda421c1b684451b12388c813c4a1204d4c3e1ca85b322924bec390530d807e3452985c04d007e34b2972c5eb25c94c1e09c8120a2e31284629510f87320a842db81bf0b4a070483784bf0e12395c8b88d7691fb23f493649bd8aae0d3a4a6c399054206fc0e0910f20de4bfc015894d137a0a5c98549bd8b4a16dc25f839903760e3c6ba8eb9137a0afc70882ad1452030c4df49bd84e21c2c753494d87320a840e081bf005616942db906f097e443c0dd838f260e26f49868d751d7202e44a6930f140604e4161530f855e04e46cf530d87320a842d285b7038206fc83784bf221e4c3498384a1037e070401583f50e12395a986cd7526171c246bb5303a6060abc1558e14a60716dc2d685a50b6636141569064a49307040de84e30241443e1cc82a10b6e06fc1c785a503824c0c92484d1057a4c2c83792ff005612fc1fb930d1abe35646b28d6900b6443c224844b1ae209f468a530d852e280c98384a11c020aac6c6530b84ae4bfe0df81c125fd4c261dd83e0a60f06fc0e08a0b005549260df81c100560e6415093031aea38441fb8e750d060fd472980370c760894114825724923a9c13e8d410256112c85f524984ae38441fb8e7500c61a0c1fa8e5308924c1c92480630d0607040de8867231a08dc6cf82a3026e0482983c3f51ca60fdc73a84490d36095c7088063006e350413f812b062a0c5c0418dc91d7a208c810830aa60706fc0e0802b07ea0fdc31d93031aea394c73a8037044a095c13782711a823a9c0958457260b19d485f53038b4a16dc1fa84bf0c760fd498182971416128411282710e1a393a981c22504e21c346b853018e1635da501c1bf0382280c01552ff805618ec11252fd810a)))) (q (q (ReplayFast.packedGroup 6 0x298613889f8943f34b46a48d4507320e3c2d283950b66349415f82ad24923464093804914c2347429a831d143e34a2530cd491a5a16942d9804904f6347429a86af0a1e13b45804a039a5a351432d8399071e16942d982011a4a0afc1568a0304f64bec4bc8d491a3a14d42878c9b05ba318a501c2011a4a0ab46a987c71a5234b42d285b31a921f3c4fc8a030092084c68e8535143f143c1838cb4940706fc0e0802b14060b843fd8a1e93f30e547b692ff0447012418e4201872a1a2c1388f6d25fe094c3a1804903070db418e408988121ae40c180890cb61b9c1118200926f24dc227844b1c9124de72184551cd921062d28e1884471a14138822284031a142d6838f0b4a29843f687cf0f021f9a044c40903060cec6b88d3d005e04ac69e89370112015c0288e7109b6366a044c6670112126c1008e811c9e020c41190210816188c26490bf1ce1088e2d283950b664bfc111801d00921d34324831d0f9e1c8498787e114c1080635c825704b609947068e2f0d22199c97f930f003a19220c1c409067606fc0e0906f126e27e40c18d711c9e00bc09582011d1a314c12b825b04ca31647068e2f1d661a440a182532516366c18f8de900a21504040882310424084420911d220a3abc9438dc498a724dc10081c1037e41bc72783ed025600bc65084c91ce2015c629808305462084268883322da366a650ce8d1d66302c2648e709817015c85e9152840304ac01781c1037e41bc7278667099239c402b82010cde458c346869100923acc7068dc504b643e40418de91042302c85785391b1108062648e7100ae04ac01782011d6619fc650825704b638340a182511b360a8c0509178994319fc02b81bf037a020c41090af11b2362472d8de8840313247388057025600bc35c820098b3095c12d82651c1a45247174c53805e015c0418821106642bc41184d11b3642fc21690cf0142040c3178e0d100a47240c58de8840316943c487830f223abc3e78e2f0cae1b94132849b18b1060e4fc833b126e060c629878d0401314e26484090d7216b41c78c530fce1e7c6b68e6d1d3600bc095867f217e09946504c538d0a1c1453084d10546421c991847f1ada39b474d8d9700ae48620c1c68513f20cec20486b90cce24dc2d6838f0b4a15d410081830fce298484384df0dca1f3c39b87430c9200749484183899216cc2ba85ad0ad21a140e081bf20de102433386b90b4a0e543c9852d0e4219240c18a6109a2421c99184e709ca259c4b2857712c1060e00e87930d0a102433386b90fda1b940c1820d22e129861cc838f0e0a28de26882bc84031a1419d84090d72199c49b81c1037e41bc0dd838f0b4a16cc0de87870f1e1e041f4852d0f9e1b94530802b0306083435784eb09da08020c1c1bf0376089c0c186ad14de29cc51b8db913852986342820f22e127e619d84090d72199c49b81c1037e41bc68a8d2d1a7a1a142648d3118a634dc4fc802b0c9201241078d1d0a1629846928063193e34dc698880d1a99298669b8d3104a6050c3b18d191a9a017440649f998a6132434281c1037e41bc333801d13f23494138825325220db45308c9f8f0e354a530c1bf0b5a0e3c1ca85b3037a15a40d5834e93f300746298d371a62199c2d685b3193e089c4fc8d4d0ad214f44fd82e704b229841bb8d2893f334dc69685a50b661e3c3c08d290a5a352412c850913f1327e3418c531a6e095c13d8d2922d2353464f8d5298a71a1433386b9071e0e542d9847f0f1a1e9435790871a9a34a41a691112616349249bc1c1037e41bc26489371a6234b469e84471a6e1e7c6a94937926e112c22a8e7118a639b249bce431c9e113c724879f1cc90cee0df81c1067624dc8378dbd899232a422b84511cbd32a669884491a5924de19d92fd038206fc83784570e16395a19dcedd04d232a4017812b126e0cec9828dbc867724dc76e833b195207040df83f700560124095826907320e3c265904b262e20844468841264e119c3858da300a223c470a869720c2417c29c8da31b9637bc47881451c2a065418f8254a64f1c2c74a5317805e472c0418d9700a64c5c6c04dbd8e1639e249bcedd195204ac01781c1037e41bc204866704d206ec35c93271cbe0fb432884d10992364c05080512396208c4109021105e2234419840d081623c408285050936381415186e90d220944149820f041a031401581831b7a05740b1893710094c9e76e8ca902564c9a654c1c1037e41bc6b2870b1aee00cc2648d69265232a2740c6651d014ca62689322a64f00bc6545323825204ac6ac4edd9dba4bf63858d44a2ef06ec0de9167827232aa844c0a1024e45da76ecd151dba095c12e82671a4a34a434882510286452494582a31a32353469080a1024e19cc02c84c922f234c276ecedd1a5a132447e8d309cb714e40d54c9f8d721a343f084d10e0a346415180a1024e01748bc48fd89a2483402e8d18867706fc0e0833b11fa41bc69648fd84d23b746b288fd0e16395c7328c9f104242bc72d8e5f8992390a72dd15311e6397c3bf8e5a993f472c64f48fd84d223f276ec1bf038241ba769c04b0dd93a0625a808886770cec2044d8980ae10c219dcedd04d20cec4118829204223ec76990a686773b7413490890ca2362481088f70e16429c98c90f10cee459c97e8d691cf23a0470291cb0676) (ReplayFast.packedGroup 6 0x349415588991952081c6908d150142013c00b8b030cb628ac1134ca99a4234941c783951a520d2c12c832718b928ae17f85a50b661e944bc83171a6e34742988d490a1a051401a8a2b18bf41d40b54b03913200b41cc801711fb0a84895489991321c446988257005a01dc69280751a2a0284047804f11fa09ec69448fd8556348419391e29133095c01687111a6201dc6928d150142023c0278d3d0cee441a3aed04320c51c4638882571606317c1578d45113234dc016801707320e5413682711a7a1d74336931508e6107c89982a10a4a0c74114475d884634b465488fc8e232c0c62f82af1a8a0a8c93d8cab1a7a0c7c348802d00e6348444c8d37084634540478023198634b465490271a821ae4333870521921f5438887730eba3532655c02d00e6005c0118399225632ac1504cc3805a005c1cc9315196b0a849144ca5995234f264dc1bb037a07f262fc8991a6e3284016804f011e34540508b03113234dc00b8c9b262a139c62f84230cea32a48bc4c9b9a821c342738c5fa10e34f2581c4231a2a028407a808f005a013c0de8d2500f20aac3419095020a0c7c41b81ad1142449244cc02d18be34940398d210a7e15d42d685b3084615ac68a839916060a8c1578d45193600b4652889904e234f244cc2570d7201cc690853f009e008c2268675085a229447d88f31a92199c13690c91a521c546a688990d3d329634886b90e0a01cc690853f009e008c1ca85b324f60c7c652842d1146210c8828d1d0cce4a1c86487730e4132ae35c8691071e0e5432d833b21921d8c1a74ca5888a11346554b03805a317c69280731a4214fc2ba85ad0b66108c2b58d150142023c0278b03047e092c6528105106e2284219842d0cea1114655d1b71a79329629f8d150732326e1508d41052e2e22581c02d00e6348429f85750b5a16cc211856b011e2c0c64d8d3d089a139c6674c9b8aea16b42d98423005a01cc2b58d210a7e023c58184e7210d317e2ba80f5005a005c1cc838f0b4a16cc11582ab057a317c12b825d04b234f4694866112f2089c68e83171a9214c42868b9a98bf00b43418d150142023c027910692331d9c2b4408f811e246409381291a2924660478123005a005c62f8d151ab201c4037806d1ad2357c6ae825b1936358c6508d6d089e2462650c1bb037a32aa64dc1bb037a227464c8cab1ad9326629f8f52913b06fc0dd8031113a356a62fc08f024600b402781bb071e06f40958d1900e201bc0368d311a4a348434181fb03fa188430e83e91a6e14fc64d88a710d232641688c5f04760cbc6a64c9b9a4a1a0c2194c99a23e325e2688d4498bf023c692825d0f1e34f2047c02d00ce01ac0328c5f195a023c6b481271b25317e6ae81271b01023e016806518be06ec09181bd03fa07ec1c7853f263a00b403385ad0b6601ac2b5808e98bf35b40938d96811f0e3c0168065073201a415e8b9d05a209e45b9402d805a023c62f8093192d324601f923c811f00b46488c5f011e325e0dd838f037a07ec0fe8621192b0dec1f44c53992a314c22484531cd932567218e4f089a3922629cc531ce1324e02d9106992348f401640418cca010423b931298bf00b401f802d012a05040164c5989da2522629c4471d1931466cd82ab1c19303e3f687ce9603096c8a14af18cb61ae442086e694c338dc4bc8dca943f1cdc3904a038be2469219dc65b072a16cc35c86490f361e3c39042018106431488f408980aa46b488f402d867600b469e8201073202241c784cb0586280c6b88d9b01423aac1578051025600bc0828837104a3b12501c25704b649047064201867600b46b88089037e07048378eab1ce219ec69e812b005e393c2258200929b0994717420180ae246a016c201011216dc2d6802d0d121372016c201011200b4204865b129a09d24fccd5f1c2a38148448d84929b06fc0e083f708d200ac10786ae866f00bc0198d64840307041cc808903760e3c0de813902420afc8d09086805b00b410081bb037a13840fe42758b6e16b426e420189c600b620485a50dd6280c3e787a1140600b412b89f8805b102437585a514061f3c0e081bf0cb61ba4322802b005a253413a80890d8a0e640dd838f072a16cc100804913f2084c15f8535066e21043c387fb143e0d349818a6115e232546628cb3198e404c6074af185c232646498c9119360d641ff8e2294c3325c1708cc2866f111423f846915e24c8c043882320420cdc6b28a611af50cde5808a611cae390c19b8d8c960339f476583371b4d2986185913f1b81280e20486eb03760e3c0de87c7140629843cd813907d24c42578c1c1037a139c0904a618812196c374863d129a09d40448399071e0b0c530825704b60994128879b1bf929861cc8089071e0b0c20486eb0f8e196c374863d14c20944981879b18a20fa41708c5e94c31ab4501c4090dd61f1c0e081bf0cb61ba4322802b005a18f4357879904ae1e041008a02943f132c49b813915e232941718b14940710244a6827501120e641c781c1037a0afc9839323143e3b3c70a8da30d02280a50fd3231c3e19f46d68a0380a223945018867014220a46b68d6508aa020a501c051220d253632d85a50b6612d423a8fc108321bac854894c84eb0224204865b1a2a280c37586e70c7a07040df8645005609d43c98d5284eb287c530827522e1)) (q (ReplayFast.packedGroup 6 0x98e0a4808b0b4a16cc1318d4109020acc296817d0116098c6a084811d220acc0a48e5308d639d433a8651088a06fc1ca81c1037a372401c85712182224412b90af0a5237b4033802b0c76089c18e836d03510ace04582631a8211ac73a867509023a440a48e530ca2111404f8e33056637248608f4504ae098429e853f1c223b0c8238dec856706fc0dd831b02f5098e0a48e530ca21a6c0458445037e06ec0e08033056639d41fb84671a3a00ac7488263009e11e46e4808510464084206913f0a0a4c8475e42b384d2022c03d869b0292108c24286751ca600cc22282b3194105260a48d75027e34920a4c08b08ee350423a8ea704d2022c23b8d41005e117c73a805708ea3a9c33a84452261022e690801708da394c0a4808b1b3e01c4032842c811705242368e531a42005c0458ded00ce01d4216cd411cea11442278ea71d2244cc4759265073232d41cc839504f60a8418e90ee811711b47298d21002e10b40458d41005e240c6ba408b88da394c690801707322004045813d19692006690806b1cea10b447e818708da394c00b85ad0b6634946ba80351b92325c40048fd88da23f4729442d88da394c21688fd82463494047442d95ce061c69085ad0b6610b40358cad1cea2006748856b23e510b62368e5315ce34946ba80a111fa095c0c380f5085a3844690804f1a8201e4587882112ae2002587cd21009e01fa573c8fd04ae10b4708846d1ca634840278017011635044818d7515bf02841558979900246aa481c66d120523f64bc846d1ca623f409181251a4a35d24abc2b5188523f607a842d1c2211b47298d21002e0e641c782bd04b60aac573813f196910b60a4846d1ca6348403b80691cea35042288ea70cbe1a2c84241499a4206f447e8b1f1a820524037807700e6367c73a8ded12ae048c09f8d75005e472c0508823104242bc5aa83ef009e10b4402862f217d10b60c5842c92af34840a480771cea0fbc0398ded00de367c58f8d4111fa11b4729804f037a34946ba802f024a472c0508adf12ae2bac4118243100a06245874149963e35042368e531a4205246cf813900e201b46928ded1aea00bc6b241499c222c7c6a088fd08da394c6908ccf1bda01d473a8683029234946ba802f024a42fa0a4c13f029235d2667c0f51c222c7c6a088fd1a42013c0c38079199e048c09f8d75055600bc8e580a110022082667cb1f1a8223f42368e531a42013c6928d752486310e2648eb8963f23f40de8d21009e16b42d9806500d201ac0338141195a367c7088e751bda3a442b586830a7e14a46218b1f114e03ec85148fd84ae23f44bcd2391a8123f61348ea708da394c690801724ca095c1cc88fc88db3484027801708da333c03780691b3e35040948d5d04d209947538e330cc225e49484d5d9a42333c03b8e751aba19d48438ea69abb348466780771cea01bc6cf846d00d2498c6a04ccf88da34840278e11199e3504019825b1ada39d43418d5d1acb38446a08e751aca3a440c3917700f135b67088ccf1a82096c019846d1a42013c1cc838f00e201d46cf82bd1bda0aac094808315fe208409f8801014235d26b2c25b009e1a0c64c8d5d9bda01b487f8d9e999f38442368d21073216b41c785b300ca01ac0338cad1b3e0af473a8ded1d2215ac155853f199d11b62368d4108ae112c01984551d4e39d47488d2100ea37b401180171a3a38440388d9f009e356c3d28e329ab7096c15583271d8a4314119446d9a4201ac2368e749a43102409f80451a4239d41fb81bf038200aa692c047096e435a690cd211d4e353425b8e530892353425b8e53093634847538d2509b23502692c6510cea00cc692840a9a9b06ec0e08d49808a03aa692c057112242bc9284d21881234946a0827d1a41349620492651ca606f40198d251a92384402a825b1a9a39d42258683219e30ac85f88a7024621a411b82a301f643846cf4d4d837e07041fb8d449a9334941cc838f0d1609448258d250d16094c20492651ca639d42258d4904ca38cc022866106da089a6a4c1bf038227d46a2c04500553496204825724ca394c01981bf03820114138802b1c220fdc02a8e75089644ba690c13d0076026268ec1bf038201dc0154979806625e418b8dc91d7a45341854d1984d6021a400c2071066223411b8233020218b40c488009a2b17c40ed42639c22098c7534cc59cf237bc70a8c991d29330e2e783b30f8932ee12d8e1e9957063c3ab8df499533f841f04c9f80ee490264bc1bf037644b2581c25b04d23832515c61d03fd22661328dfc8e2300b43888d1900de34940368d2111322c0c13d8d29064e34545158d41052e0e641508395071e0d2c047813915d92c0e016801711320e6451582a11606350468a829716c52c0e12b912a9457226401687111a3201c40378d2500da0e641c78b031a8a0afc1568c9f14552c0e44c802d0e2234640378d251606096419d8d289607226401687111a320cec0368d2100de34940388d311a520c9c9048867114a1a0c02791810866111429f8b031a6d0cee011868506752c0e32d8023072a16cc342910e91331c4468c88991a7928ae6908d251a6216b41c783950b6635341aa85730a8e0cbc65d48998e16325a388cd15011e00b402780a10e2234c403b8d251132481469e4899805a1c44698807700ea0e3c07a8399057a) (q (ReplayFast.packedGroup 6 0x246c19b833b02922274016808f009e020c410888d08f201bc702911f09a239e223cc33b0116040c48d889d066e023c0a4802d009e020c41390711042223432d84791cf2447c702868b04e24a4440082ff063e0db41b18e268c5f1a241fb865b0d721c14573864888f300b423c8b028677246c081808b0c5e0cde0dd81c112f20cec19b462f9236022c0dd81c1067618ba3f0c4b90dc919ee01186488c5f022c081891b13f218bc2688479805a196c34280230d7219241cc838f08f20af438284df0fc21b9223cc02d0cb61a1401186b90c920e542d984790e421cec94844798cb61a1401186b90b4a1e1c0c2847885df0284177462f80ae05240478083104e41c4410888d104600b41f7891b0116040c32d85b7073216b41c785a50b662c04161882d0d1601cc85f862f0cf635dc8328def014220141389291028a093c17f8c1714c127e60458103005a2c0c02b8149011e020c410888d1602421c416c42313f24c0c4164b01811e00b40378b01217e19ec70a4b038046196c1cc838f0d721a1432486af15ce1c14268823f05792b9e2d6838f072a16cc3af87e70f261c824bcc47526352536341914492472aec0b18ab0810f226c41580869237005c022802c920706fc0e08d4491e3448c8f6489d81161dce0dd81c1067712e414f80f08207040c100c08b0376070414f8045097203c2081c02d020601bc3b98903029200b4081806f0ee6022c19d889d040223c4017930091e300b4027808f0292020c410888d243e0ab4016804f029219dc047806f00da39e46f78cc511c6248c76787911c6d0806016804f011e35c47068eab005e080244ec02d002e22744788e70913b114448d477389a2040e19d802d009e008c04781490116199c44e8e711b2635a4050802f1236472c4118821105e2234419918d1c0a01cc6f08103020a0a8c1578e790d721a44864877304861ae402785ad0b66449c3f0894d0dca15cc27184df23c11f8635c80230b4a25e43f0818492f316b41c783950b661c843e387e68ee7022c333802d00461ae48648691002e023c1ca85b3044e089412782930192449c24d87730dca1d34390491b888a115c4128e42913b00b40278017011e052448d84510cea49dc33a84510292356488d889d1a32358a4abc6510815246e016804f002e023c0a4808b1ae2366c01788f101062084446891b1bd201cc706868311c9246e0458d9b1ae200b400b88f121123aac35c808f009e05240178083104220cc85780a10cce0cec011807b0b4a061c46c80791d661a44864891b05461f840c2894d8d721c1437284df0ee61dc427191e102051f8635c87e10e09246e045801711e2013c0a4802f01062084419916c91e31144227844b1d1a4c5472748eb88be4c6a19dc02d00e201dc03a804f002e023c03d833b04fe13240a488eb11e2368c3858d9a91e32274410888d120623c492b8eaa920738343858e1491fb117c41248eb8292022c2228825066e23f447584571c0237744788867105245ba475c8fd066e35c46f48e0d18a223aa47ecd9b08ae3632475c0a112f1227604191cb1139228681787c4904b12d4831433b805a01c403b814906761324981433b871e00b4038839900ee0af45b241498116095c19d8149160605f4016807704ae0cec0a4817d005a2c0c03781490b6e16b441284dc8293052412b817d0e21209635c833b04ae0e542d98b030d2211b494582691ce2366c6f483ef00ae04a4333817d005a35c40118017005e02848648227044a0c5418b82931b8a1c840a291d30546041441a8837105e201445088251b9a18bc92880810936393c408c44520c511b6134894c8677095c2d2865b06761a1c23686b9236e1e1c3c087cf08f3137c372446d84ae05f40a4871108f211b41328e3688db052412b817d0e2211e4016846d00ee23ac44c881091d709947134899888a421a408c67b0292095c0be871108f22044017802d009e023c48d481184ca358a23cc78f067711e40a4825702fa1c44016807308da0cec01680750b6e16b403684dc88f311e412b817d02921c44345846d0f4232ea23cc25702fa00b400b865b044e052438884790f420cec1b68cbb10030e641c7806f0586093a23cc2570cb605f40168017044e008c0a4871107320e3c1ca85b3069e11b4037824f05861ae4324873b0e4111b612d889882fb01140be442d8a1a0c1c5d544099022466a159ce710896393a0bec667053e08920a4c14904ae120c91c414985660524717825702fa096470642b38292095c0be826704ba37f20bec06902f9098e25c90d6829316dc2d6814904c60194034806b00ce375c12e8de906761372131c25702fb04ec0164149829200ee00b803b005905260a08041030e095c2d685a50b66027404a8481090611ac034856b23ee14bc0be825d1c9e371473881491d1905f62d985a50a5e16b40c3856b1c1238147008db3029314fc2858be68117022c00b80450811022e0a48e53011611141318ea7090611a46a08e750066015c0be82b3250e095c138808524963842159c08b088a098c753847f1d2211a473a84831a82015c0be8dc90292394c2858781101a031a0bec08b04c63a9c2418d4108d239d402b81491ca611fc7488661088a0e5475e913f1122226c857882b22a63b0c0be8dc9237e095c113878f063905f6045847f029216cc2d2852d02f9) (ReplayFast.packedGroup 6 0x36ca894ce3f1d6e09ac6ab5125873e16d4056511b8d2a01bc1285027a04e3cf2854d0a916b9445e00c8120987b30f45cf83bf222d30f661e8cbca22f2d748548bf6a223140c2dc47118bfe227438887e899ef17bc1e48c5f031e3db261ecc3d19ee443e1e290a8a20f0c441cf50ff80ce06ba87cc2eb179943be08f82bc9fbb0a1c15e900901ea1bbc7ee8d14a1d7019c8fe90c5803606ba85fc06904a538ae3dd8e2aa17b047c86d50a98dea38247eecfdd2579428e3a986ef0fb142563b489f8a11b4bdc62150858a123e3283ac5ed1a3941be0918202a0c31dbc0d2834e9bd3176c6f4505da3a240a412680730add41460918204a07f086c7f887bb207d41265df835d16e90aee30183dd0575410e1d387c2a07f0bc47f883d30f7a364a817c68d0ef9409e0928f069fef123c25f84df245d3f0614786c29cdb3fe40c242bb9cda0aec6f64f97874a18ba7c2c6ad0f612c3e1c58393161d3db67ee81d89ea732b47cb81d89e5b48bc76ec59f0b5e12fa641cda719053b161de8ec49d9f4af48288d149c671c0c7194ecb8f7a0a2c1cf4e098be23822762c91f12563b0e6288dd69d831d4c96b4ebd80ca026275cc7691cad389e0738e269ce3046c7384eaf8b9e1f12755c3c503b53a9e08e91bc9d3706fc1798fee9d03173c1d98e8103893a5683584849c9f04647274e9182e64ba2746c0fb078a372a740d0071fd139f62ed8ff89cf305b40b9802a9ceb05dc1024e71822a00aa736d1c9209201bc29d4e5f8d5a44aa6c2c58b1b090aee15d904900e6079272dc0af1155395e2ff87e69ca70e4c1cc8e149c9f044c0154e4985ea1c82204c4090615390e18e80490449284e50986489c6f1c0c1018e3387b640da361c4950d8538be179802a9c573fbc17a8648905b0ec42e7882d1b3d389e2ef81d09c4708fc08c82c09c230afc70882c29c33124424982909c2b48441cf4e1180de094a706c2f5073d382607d81da9c0b3fe48694e01808e10826fec025035d1c6e38d86489beb01a41264def80763fda6f6c60307ba1faa6f4c17703a1379637f86489bc30a2c9274d9b8b1a366a6eec7690ac5375e40e83e09b9717bc0ed4dc9909618ba6e2c0e7054137061ea839e9b73063c2f781d89b6705dc07381d09b4f1b3495a4da38b1a05dc6cd4d9f8b9e02da6cdc4110a65365e46685cf200e02da6c9c6491b1a09241a64d8d8ec61db43244d85886a15ba6c0c7b52119098e241826283671a0c0d94d7b88aa4172044c25b0111356e02a8d5a9aef01549864c0b889e302a6bac4492419060e3a48182883319a420c4d1d878e4a6258fc5db163d15362f3854c84ef347413b4d718c9e4c626b6c05724a135a61308ec08ae301b48c94039807215c26b2c05b23c90a161048284891b0fc4246486b87e221aa662c3af198932b62f88cac98bf0f0c62f48ab876622aa44ec5ff1139171e2e3929c9ac7115489f430b80720c2a6afc04b23d1357612e918c91b3018446c4c438c02310a25dc66709750cde33483369a3b0fdc68e4d59809a48a26a2c5e10f9d350613e8f2c9a4b01dc8304d21809a43ba68cc3c91fbe24b42f88cad03b21d4c0c3856c999f16fc3064cc58b9a4be265dc62109e132d60ba81d083070bc40bb8182995b0f243ed4ca18766173c4258fe3038a494c7f44c97847a43aa62fc5ed222d314e2fb83d70fcd106620c85df24d131462f88fdf125a076419587da8c5f17343174c4387b2047c0f24c178bd2182a58fc1770e9214c2587c2f312352c0e0dd80db1fe2168c0e84b018bce170c3054af1834a479a573c0a1006a317a530c5eb0f6a183484688db0dde3f7c86d80f503b528ae3058a23a1161f6a2a6c5770a9928861e98f8493f3180c1ee87e6929b1d0c3e6491b857e0b0c05292469157173c0e3489d8dfa1d943f14833838e20b6429892b0f89200603790dc8ee71b8c84947118dee192232fc6050405196e40f81da8c5f02e40e345b78eca455229dc3dd23ad12ee022829f045112be25784bb0b710e060198651125d0cee1c1838111550cde025920e84ef197c231924500ee107c81f82758bae123c89042638d1609dc357420180ce41ca0d9c52922523f620a4c4b50dc9040e03681b28077040c01d82010e21022e0df81c1123600aa01dc1410076022c0a482630059052613a803b0292022c046833b156909d619b853b005a023c13a806b01162b040208c5284eb14ec016808b160601ac13a453b8076098c0454479869e40a219bc103195a1c4409f8ca085df018c4a64263827a098a13ac5b70b5a019426e41038116040c48d82ef066e11e4222827516062bc414f802c84eb022c48d82ef066e040c13a847992f224da13ac33704e90cee0918263011d09d60dd81bd22ce09d219bc3f712363474045810305de25e419b8e0108aa38243cf8e1e866f052408182ef07ee246c68e8201011e00b403a807101160e3c1cc82bd0c5e25e419b865b0d12111419d86af009e11e413d853b08aa022472b453b9bca356c7154479871e1e7c3d283e9037606f4515433b9b0a02246d142ef9236022c0818149037e070419b833b07ee347423484cb099200ac02780750ee60e3c1cc82bd260628845118395011e020c4118821111a20cc23c911f1abe36146eb8e1f05de1e841a58cb888f316dc2d685a50b6635dc70a90650a7637ba19dc08b0206))))) (q (q (q (ReplayFast.packedGroup 6 0x436c15e801f004a1bbc13887dd0fb217943a981e50f5a06bc672c58b09e133766768da719e91bb61438d290dda339c51f9323125a1f7c6778cdd18be083c6728c43023e46b2677c0d701ca28fc3ef8cdd18be423467246ed84221bb4677932b07564d347f68d0c99df26b46834a538dde1f5a376c8531256084469486ed07861f7c6778a531a0f175c0de8601023e123c86d92430f764c02376c853125621244968eaf20021bb407280d7214634446778c5f1a0e1cac5fa4d07952642346834cef99ea171c67750a386f60f3411e92cd21464022757c85312560eac3628eaf17e93446429892b1fd22fd23efc287023e2882376c5d72002039406b811f10a624ac424892d079a436c37787dd0bca17b40f286ed0fbe3fa439191d117dd1f7e55492f71a21065e2f687de8327065c0058192a6873fb47f4815926854dae425932aa6d30eb46d35367a656401c2e35365876624c449a8dd7a4fa375a9b1c4d124154d863fd935f86e20fa296dc5d925b54d763fd8c948a3b06f43db86010bba123c2dc8ff91ffe1b8c27d851d202a039406b922922c54d6e31a8704a6af4d5c5f753598b0e44629abc27517c112be257852c8f9717743e553558c5e2f8290dc3cd19291f2e36e873f0f95424e2ee90930f9e1b5c36e921aa6a70f2c1b783e8a6a31a24324534f8fda42529a6c16317d14d2e3f883e8a6931ab413f52c987a608f41b7934910b624cc65692bd0ea61bbc964534986de0f242f88d1503b203d40c38c97992e28829a3c3d70ed24d163fa87e6a6871c8c8e84eb987ae3ae264bc393192d4d061eb87690fea395a98bc71d262d49f61d9927ca67f13ec27c82fca59b08f48a892cd03ba288299ec7f50361204e0ad816110254cee12382bc867f0cfc15e533985ee0e7a99bd001266b0114999c661044d4cc67ef892d1ea60e4c767532f850e401449888571d9d4cb632e87508e8b1d143d8532b875617240b181c4a6530edc1f050058766173c4258fe320093b3e1e48ecea64f43e48038da69b730f046dc53238766173c424891f200b22ac80287c4a6430a1c90fc3d9243d4c7642581c4a4630134918527d90963f8c7f683071fd10cd60c785ef066a49f40ec531b9a522eba98bc01b05f94c4e00d802101294c463a28648a5f70a8439ac04524751cc61fd83f50a59189639a86250e6140f61ec903c9bcb1be46f250c5a5f64314076530f89ba4c3621a84f0a6171aec26e5307a3c61f4a982d0a124a14c0e1718b8aa60313e42dc52ffa142310a7b0c1cb1ec14bf61e683e8a5f7007c00b80ec98a30f0c6288848a5f317c41e481d8a5af1d3c2ec87d2a56b0f246284d1587923452950c5d7097e16bc29a529d807e494294cc603023e310c38185632523450c26f91a6a4ef0a3406a91c0a09341245e652698dde03d4160526383424a8a373c6630dcd495e14692baa4a7125489047eb8bf61faa928d1f70449492633386e6a48f090416047df8eae1f7a922c2f10e8e1cec6c950c38f7a430a921c6fb0e021922877c92d21de1ed41e081b71fbe24b468a832d01ea21ec14082c2a48318d470852298342066c015521f823e310c7368073057934a61718d28a433175c8e8432d878617c4656832d03b138363dd8e0c98af0ba41718c569cdb0b0c15e869104a5303e3a18c0e81e717840dd92d91cda1ae407952118e861fb46a2520f83d22f32748c5df1d21483627f85b8a41317e48a1506187aa4182902ca83005547963a485db23c93d868fb8f609ea717c41e48fdf125a3d4a8fbc66b063947ce3a98572a3d301d40d74dc185e237028f3c7530f5147960bb91d08713216c1c451e38cce390a8f0c5990945386670c839ea0170fa41e781fc8463199c805422f846208bc95051d780da06a28e9c7f5212947462c38fe4a39717f40f251bd8ed20d3a7f5cfeb1fd134a66948b8aa36316c42d1852ea35b4aec97b51ab8c063fe2898c685226146967fd83e098ef0bac1748c76a34340a4702c48509e107860f081a1033638128cdc06500d20af28c9c6011ff139b63db89f901e6180c3468e6ca31b0a7c0e8517985b22e7a18cc7b70bc2351496c8319061e46c40e8512d879a1fec1f44d299a5244b41e683d920dd44ce06980aca1f30ecc3174f7384ca09a412d8f729def096477b50ef8dde4af27b6c3b31fd9392627e87610e763922715c68b0f5d34f61e485f11eda4af2694d0f906ee0834715446d88da34f41338d289c5744cc896812303fa06ec8bc912d024644cc0fe90ef203e0a1c10d81bb231a094c70880230df638ac864518d87d2190438086950432436c75382f302da3a6c18e85b10b561e540ab8569035945c618d87ac990f30bc6388c870eae280a899c20d225a43bc0de828722660b0c8b89179935a40fa8b8c69104a601cc6215133823e44b2877d0ef22660da489690090e0645c2899d12d21de0fa409187f5226645c68b88bf69fbb0f247ee5171977e45c45ae513385e20d348999166a2ef136c2b7517187823f728b7cefd04ba3caa8b3c2f1069543be896828721dd20ce1d985cf10650a6e14d839ea2c739c49055155824607f28a6cd2b04ce34fa8a2c59d0b4213728a1c48f09b944fe2da84dca25b0834896513385e2086c3b6876f0ec61dfc18e90e903fa19ec0dd8ecaa2631a1c3f5512f81524384150512d973e0b445ba4db38bb6) (ReplayFast.packedGroup 6 0x29861e48a60a51b0e9c94652e18be24b82290c06d0a41211e03188469143170445052c180ea4b029e8cbc50afa2f227b8c3a51ee1339e0df8ce6a4e717a4939860aa40f1564074483b8e921cc40bc9207107614ca9e7cb710afa2db29e6c3b10f854f2e2e085c3139d4f261d781c6a34b15ec2be8a8e9ee346940e34ef79dee3dc412d8efe9def099477b53c78bd217ac2f38c4ca70703ec9c14ae58bd217ac57250b18bd642c2803d007254d4f1603990e89fb7212c65088ab07263f6a755c0fb1d554f0e2fc856aa6fb169c9be40e980ea110a00fc01f002e03a281dd03b0c194f0634b86489e6b23743064eeb87923602772cee51dd604ac79a4e01897a38029bfd37f15814ea69d48ac0a77f411c2b44f919dfe11247804f8b9f16112c7c8441b809a106a9d6cfa91e164eb478f4ee5824e04a47725387a70e24ca511ca230c1949ce93988daa77b182c80e854aa4f749ec12883d50342482a8b5d16b09b94eee2df85bd17b94ee63a48534a76f17843e953b5877a3602909c06f24254ece1568b92a76308640754dc1837a37028a6d14d04ca09a471853ab8bd218326a4c1171a9240027dbc3a5038d3ea69d58fa908963eda9d7d3ab1e164eb62248f14a757114422b8f9ca75315f4562537f8af62b1a961ce791c5e4dfa909d2c324264932591c5bf0b7a2c8a9d3cbc90aee2f2a9d2cbeb0aee2fc29d1c5c10b7a2faa9d0c5c30b7e16f460c4f73823e07f277dc74d0fa528ae2f48a2a9deb3dcc77d825d04ce3bd277dcf731df60964782511185e60e5c17a9110a73f38bc73c831ca73b0f241e08bc283af17ac40f81d69d8f199c7634c1d8b82170c2df8c1ca73717042df8b24a733006400b8120984317042e185bd18414e5e4258cc49c031994700409980d600fc04c503ba0760762971c5eb25c607629cac03f1d794e4e2f3860aa72301b40379166a71f181410250438b82410a9c6c5c10b7e33ea9c5c1bb271338bc1cf5387916e183265bc3c5078232da9c2c5eb0776196a9c1c3c525c930d64ef89d3254e27a256ecadd059630d2044c12b011108b61df822c9a0317042df85bd1a014e0606d8202a6ff0744015859f02ad41be302906ea6fb16bc26e537b916e183a9abc2d505be2dea2a4c5e70a9137f600f8dfca6a731c43db8d8d0db20a2c3e690230f0216941a0827e9d9f24b47ef828707a63b3a988c59f0e41450699591411b711ce639c9310996b227484942a7996a0a9c0d8935316e9475e0de91d703c94d3633186e8996b32d40f9937a996b2fdc5a1934d26ae4d7c9bd81ed054e4df49a983cd02220a1c736801719694df69a98bf51d5e2d729abc2a716e94d4e1698b9ea69b0a9c5ba82dd17150a9e64a82a6a00734748018da6854f0dec1534bff83da2d72153d35326f64d5c5d78bf707d20f340f681f317fe2d749be8773173e2efc17687b507d20ed45a18be107564b6c2e6934d038a21247ef887b054e34529becb8b059a2e7a9abcbaf03da0fa41e68bf717ea2d742f893571a3a2e7a9abc3ad07220e3c49889331fc6216c5df8da70b8e36e49ab8be8a6f71bb45645379847a044415e5377a0061f128bcc0af097d1bb637681b122f14dd68408340a6e7072c96e537186de0dd417e4c7798ee192288bc065222e025a9b2c373047a4544510531b8cd61d4298bc07304a9475e1a1839e8207320c08150a99906475a62bc3dd212a0b140d743438686315a813d0271e9532d691d8227191b199c3e64c879d964c5c1134c83804a0084090471b9ff21c6c2dc4c778cf6009c0904c718dbe1cfc3e64c5782a21c7638e82fc866b1d4c17683c106692ffe0da81b717fd30f62ec852c985f167c87a46ed97ee4c6c61e86ed18ed21b62ed80e119691bb662b886d187a1bb40f48d450bc206ec3db8d2921520a1c1e6839f26020fa438c879d0f0a00840a881551cda03d426a856f05d2321a436cc57187a1bb485483cd07d20d5c0f4935f05d20a1c6468c2f18e20eb43ec82ed10da247c9b28c82a1531bb40f48b9f078e42a2376c2e90dd921be94381d0832f0f0c0cb430990de0c22704c3c71c114d369a68b42a23317f488c52af87a64cc262bcc3d18ad3f467e892af0f994d7e1e5935e987b095c61e536f81ea4c3a9b6c5f91a314d967138159061130f61758c3ca6b3069462151af840e46bc11a5355a64e1d4203cc1a3087a01e299fc3a70f894cbe1cd85b8a64f1d8427e8568a647176c89049218d262482987c5f9261d4c0e00c802503014c061e59360a41f162c8084fdd891e154261ec6ed241e41bc9818c3d079a0fa45fb8b5d04da3f7261ed353187942a65fb90a9173d4b3639b87ce9fc33f8499451ad8cce1b928aad33f073d428e3b39358a11b23443ac46eda0a22dd43768c9587a21fd464a471f8e3e13fc17e46ed8dda2fda7f6c35926513abe1e6932e8ddb1bb45ba4d1185f20d32686c23d07a63f72683c23d07a64022280c5010e4133d63c48cf486630bb41984cf58f2a1c82677d3650fb90cc61ac83308ddb1bb48284ced8ea21ea2673c7bb05f60e7a671c025003603aa376c6ed22a933761ff845a8fb33f7c4968ece8ddb2d0c98191790dda0f349ae46ed9a521bb43ec8ce719c61f7e1d993268fb31bb409187d907564d523ecc3ab079a214c4958849125a1f7c66e83c306f60a1c7579001041e344486c80eb0e46)) (q (ReplayFast.packedGroup 6 0x357470b915b1c0d15967058d5d1b31131e7398e51089634fa260c6510c9e397224fc6cd1141127636886cf164911f6328844921e111c629e867f0eb510b633b869e86cf01842a3843286931a14357433f860e1022192cd2509824482190c393067d0a9660b87d12651075637a8d80832703ec0c941b987621b3c45041938bd6170432d41478bd62282080c5d30ff103364258fe3116e032e8188fe881930f449a240c5891e2422040c0330caa103202dc3170e690146913853f0c56160c39989071195003e1a48adf1e39000e79e8787088a003c001878d00a203242228455210e3e02028d0871ef5000e3c3878d00a23cf4007808104ae11140628f4d00b60aac13e83491e263e9c09491a71ed20c9c6ad82330006460a062c4cb1f4e09f41a440818f0e1e340288f3d001e032c2228455088e02048d3827d1e3902063c3878d00a23cf4007878f0196111c22a82570cc20334284827d1de63c742658081064e017c77682ff060e0aac778823300922194114907106ca1324149825700be0c9c77682ab0466218c41b8861105e219c1838d551aa2195c1f6822b040e3cc4160867d0326048c09f8ee7006e02842b2849f093a203c08080c5028e07548fa9256832719f412b82ab046621a41fb8207032636349a986b10c661c9c1758b0483270bac57d40cd8f0e1e343c080511e7a003c065844708aa08ac7e28f6f1e66132c19384711eae13243b782ab05822e4a065c22b088a3ebc13e83491e523ef48d384cb1e0e11f2064c27d04e23bf2040c32706c621d4040888d0c51020643b8875120e22347c3400f87ea1984343800f0f761ef4324400f8192003c2658445234e499479e80510f021e343c380811bf236b406582771c3e03346a9806b005903360178d5a81973a8476c85a50b66084c0258dd30a6210b2040c445001e013413b80808193111493287870192421c79d40c9a4ca1e1c222800f1afa35fc115804d0103131c8d386610f1e1e04343878d0f0e107c20e8979095a147c2648080801f3cf413e800e8113019c91e407f80ca4642007c7870f1a3cf444c926504ae032c0c980550ae200bc007886710523d92007c00f088a48ba007c0cb0f0e1e349328571005e1e0433080511e7a095c44c81931022126c02a8f590a0a105c095807f1046209c417883d120e41c488f800f05fe08a41498dcd0112113c7a884d11f99022604484d11e9d003e00782370c4618ac399400f86c60c9419082a50c4a0d9c3d983a70592032406681b9001e173c43d816b109207122b8cf43089e3d020c9cf81089e3dfa065c7870f1a1e047ac866100a23cf444c92650d0e3c7477e8ee71aa6355c7948257088a209491790631e5e141424d84b3095a0a5c0658ef303263bc48d191d1060e169c27c871b032a0c7c848877c8acb35946e6883110c5040e09c81dd02050656852913c8327354c6ab85650a3d032e031853f11ae0c9c4308865105e210c83888c7032606541b28581000a003c6e680cb0b864e122b2c6831dce15940a58571231e3bb27b2c12b00fd3d667e78f33089e3f12044cf7f1e8202247e14f4b8cc21a1c3574f3d8cc21a1c22286ae9e0f11540198f811ab63daa56fcfa708aa3ef223ecf5108aa3d321a4c3491e52112c7d74349888e113c78940818bae468c8e885a70b6213e438d924f07260e341a587e90ef90146330868701021114357808106921e3c3c3878d1f2a19840268257088a38fc13e8f07089e3e4c7e984cb234e09dc79e90271e963d947ba802f00a22b7a040c7870f1e0d240408f070cc211f4343938681031e1c3c78f591eca014c8428f3d005e3e6c09580809f371e343c3878f1f2a3d647b28f9b1f2614fc0299188a10b49941a44f9b8f0e1e3c1a48f9b24ca409e03d84cb204d3e6e3c3878f06923d647b2804d2352126c02986611fa623ac2658f3d1f323d2c01780a10102208c417829701913d661a4878f0f0e3d647c98463234d3d663c3878f1f363d647ba4f9b84e2411a7acc78f0f0e492c7ac88a7219d3e36017825b23693d6634188691eb223947a54f5980da21a40ee825b00ae46fc89e8f59063e41021a4c78f0f021e1c7cd878d1f2a3e3484293eb27da3c1c6b18891112e226c85788c710564fcc0948f4b09963e4c02b93f51eca0d249f753f58a7e160a1a4c06f208e0d240ee8257208246fc7ac53f38f0e1e3c7c6878d1f2a1e047cd93ed1e0e358c44d882b00664fac9f88f750102015c0298f931eca469c3569046a7e3015412d8082a19b1a0c86653efa19e3dd29f6c6610d0e120c9c353eb8f1e1e1c7c6878d1f2a1984343844508aa3c1c9c3c27d0d5d3e1e399862b1fb13c067c78f8708aa3c02842d0851f354a7e2f49387253d3bfe77f84471e014f962f5860d211632b27ebd3e51fad4fa62f48a22a7cf175c29653e59f9614247da53e38ffa1f3a9f0c5d503a13f962e885851fc94f7e2e7860720323fa29eec5e9074e0ef430688db11ba239c4968fe3103a4a7c3e183e10ea61c8c1ab87ac961f0bd49218b0ea7b71fec81153d98e861f4a65ac7ed19694f5e3fd92da8fcb0f6c3f253d58b862ac29e9c6d7249d1d2e36e874b0fa54a4e2c481fca4af0eac0e2424f878e28aa126c24f049a18d4949503787b240da6d1c7491b45140608b925685f70bec2804fc18df63f0289cc399227200ea42fc06310bd) (q (ReplayFast.packedGroup 6 0x3a2c73b861b0cce1b9425c849b1ad600dc20785050b1d0c9e22284491bbe380c71291f9064e151c30e886521f6163c4688dbb0eb6149c3898e5c88633a0c2248e60860f16ac2d88573245e42d42828525060e38f470e8df71ba243f476b4307872e0c7423d839106960c1c6ff8ddb1c5236dc71d8145108d0c1e23d84311bb2381c6da8e1b0656151c1838cda88630ca42188df31b62378c32783070e26242c89e4431a3f2219446884310a8e39fc87e8dbe88630ca43db90fb19e2336c3ad87271b9d0d9e23d844506ce10c4737922f1c52381c6f18e830a8243ec6df852b0f5916063368d5e86cb00fc1b2804088631134386858086cf0d9c224844d1c950d9e73784531c890d96222808885571e247344233a4ce0a82097c70b1da901fe020807f088a00fc044407f84fa09bc707805f1ce61a0c13c8e310082111401f8257073616ac1c887b70f720e5c1a58deb11ae0c9c43388a500fe0af46ce81e5055630dc65f8cc1079204bc75b8621197a1704119857506ce28aa119c5c127b904be13e826f1c1e09e47188deb064e095c02f8e7311ae2194838825706c9017e020806b088a3242020c27d008204bc02f8e72825f010413e812f04de47bc707405f84fa09bc13c804104ae04bc4468e311c1e017c3588dea80bf017c46b8327223e39cc119871b1d59010609790af111a09e4137825707220e5c218834b008219dc6ae85830c56017c7ec911f1b1638e4716852909b638a2315c7bb0b561ee42d88ddb1b0618ac6fb84cb1bc615ac031877d223e1a346f8462b9bce0ca48b487328b07357433b85831bb6360c3158df7065244f4399c2351bc60ab426d8df08c570d4c8678de28b0719dc7ec91131c7a0d4c8678e28808309bc218812f215e3764020847b1c0e01842174041886209bc6ec82791bfe0e5c1c8834b04ae04bc02088f9118e243401f839b0b5616c42c186930d1e387415f8e17065618ac705856d23e118ae035846f19720abc8c88d868b0718ac03583f70f7a1eec20386491c0619ac70d85831c3a0cac389875b0a721504221846f1c15160e3dd87b90efa0d4c2c1462b87ee1ef43dd87b90cde19cc20386491c3a380c335877d06a6386c2c1c5391c1614242c1443184ae09bc13c804111ee4084218866f0cee18ac23d443184ae04bc44687bb0f721cd44088d5d046e4734151831f104e10c434985670ef910c68578257111a447c8e6831f046e0a8c6ae85b50f7616ac2d187b90b6210c43be868d0e664192218c53908621ccc6ca4827863e09e441387331b15209e12b812f111a43443998daa90231cd4137812f215e20442178e06902309bc13c8257008223dc810862b0d1e1fe63858e168c570e5c1c8826f04f218ac1a683f7007e1ef43dd85a30b62101c3248e030cd6085470d830b1b6a08040a5855924011cd612b826f04f204bc02088f7204222343de85b50f760e742d585a30f72000439a87f907ee1a4c1a98567234e2484203877d012619ac18f88111c16380c88e8e1a9023357411a82a3122236646c7911d1b511fe639a800104ae09bc13c812f008223dc810888d1022018c3fc882710ea0ab443bc4d11cf521d612b8235063e1cca413c39b0f760e443dc82a3057e08d4346831f080e1df4722855b0ca210347378505111e44746df90591cfd2046137812f215e0e6c1c88811057e381c02e84d11b0d2046703805d1b0e04d440889108e6b09bc13c812f215e223435887350ff2381c02e8d868ff335740318d948e6b1cd412b87f90546209c031823506523a0a413c39707220d3470381dd035a204629c842a8ff30e5c1c8834d0e651cd671480631bfd1cce09a89128d6300fc23580888c5711ac8d345a78f7a1eec20386491ca219ac1858eb0825f09f4137825704f223d40208e0f112204bc73982ef04fa09bc70782ad0556119675684d11b39101e3de87bb07ea19b4324412f84fa09bc70782790f7a0e6c2da839d0b560e442d185b107ee119472885a71d6a24841a9864b0cd60844747852d1d62142488e8407006e126c6b9812f08d60af46ce82ab1999169e13e826f04f2119472883ed07ee383c71882570f7a1eec1c883970ea61a04194834d0b4e192432586670cd63aa475887130c563ab4358871b8556136c6ce46b19c1e0ca41cd839109b60af45c9462b855a1acc8d745a79c1e0ca41cd83910d1e0afc9d98eac88cb0fdc7078e310f7a0e6c2da87bb073a16ac1c885a3072e19b423289210c923ad41a6868f06520afc75682ad1971010601f87bd0f7601041fb841d0cda1924347870d0e1623ac75d441d87ee1ef43dd841d0c9219bc34785a70c531c2c72c45a78ca21a7a2d2c70b1d751076333866b083a19dc25ac70d1c25107638691ed1d7d01061cd83910b4e010451b847b083a38a46ff84d122c2362a23dc6750cee381a20ec7bd0f7210743468704883b47b420e847b1cc23b5c6b48e9d0f2a3b7a23dc329085a19448c08e44883b381c23e8e02808300fc3de87bb07ea19b4324866f0d1a107438680411c25107620e847b0e1a12d48b480411ced12d602080c688f738f498c864d0b49107638691ed0b0211ec85a841d096a3afa2d3c5a70c4b1c2c73d45a78cea1c2c71c8e170e1a47b475d8ecd0b4e010472c45a79ad23a5c3ca8ed48b4b010471a458180823a4a2b8c5710e1636922b8d0af111a) (ReplayFast.packedGroup 6 0x159447b90210f2e352c88e845f1a5d15961cd839109b60afc6a382ad172d08d6097804108f6020413d88f5111a357468d82570cee08d418f87911a9e444c691855922bd1036097804108f602041bc840d1a761e8c6ab440d888a0e6c2298d2f0cda3f4c3ae8d2086cf11241854235846a44f4156862b1a650d963de87b70e1a0d9a13dc12f008209ec697866d010219dc12b87bd0f6e0d942aa83678292350a1b2c12f008209ec6978081088a1c344128d4284f70104097808104ae11f4699870b06c904be040827b025e114402a90b2825f09ec44688f510c24084040847b04ae1594097840d098210b422c84570e160d9a206c7bb0f6e0c5c33587510a0a1e5c73482178ca2115c8a3412f842e04bc2064217842e04be3cb812e842f19dc10b8825088a1a7a10bc21708be1c3473b42178cda0e6c2d185b1245e499c29882a1042d159623d856506f213aa2b2c47b0f3a09ec44688f5010219dc26082570aca115c34f45659c8a0c9e264862884f70154040847b04ae09ec22c845708a20c9c1bc911f09d639142648e5889d7348411bc04d073608da097c12f09923a2a206c64d0c9e3afc47e8e7e864f447c1b3427b810211ec12b827b064e1e5c734803308190c9e12b808104f613ac193805504ae020413d88f5223e357472c8d8f09b647bc72244eb8982095c216440d8ca21eec3db83170cd61d44282840d201a10b213dc25700aa447c0408d5d080e09ec47a88fb10523e34275868f0aca13446ca4565810201548d9827a89d719b46bc8fd323de39ea13dc25700aa447c203866d009a0fd4040847b04f61ef42da839d0b56168c38684eb0d1a248475d8e7b262a3a5c47987851d9913ae3868055223e3574203866d0f7a1edc2b2868f09d605240634565880e1a6447e8eba89d735c4203804d00aa1a6483684d10a0a36a42918565101a3652232ce0f00aa3ab488f886710523e346b988a50cda3f4c8678e72842f0c54690416980aa05a473984c909963ab46ce867d223e04a44338c93105247120b4d21d22c21192040c47b04f6383c0208d3f07360de410b8deb010205a4728804d1a421d6c739844f1d1e08de1589315054105a64138d3e81030de41bd827b008234fc02a8257010205a4728803301062084446911f1d5a08dc2648e72846f238c64c8eb50f223a3a0b4cd210eb639cc47188111d6902060918129025636746b980a5010200cc0188e511b8e12dc8ac408189763aa402280a5010a208c810883d0102371c0a28237038605a428284eb1ca2149e25b927889d70c2c2858846846f371c86c8205096e18742758e511d1e46c46bd4081a2b2072c25b817f1ca21414040421788f60dcc1bc827b1c1e010469f825707360e4411b8e5100661a0c43a8899042e4fc4094878d1b3a134415f421787ee010469f805504ae1ef43dd882310424084446911f1d5a1a3c32485a70c96085c6e38527228d226622a8e8f0ab2417c8f48635003608a243ac257008211ec13d83731a7e0de411b868307ee39440198e0f00aa1ef41cd87bb07220844324868f057e3ab488f886710521e349f8882788aa3adc3d18e8e8f1b048c094878c8d0734fc72880331c1e39cc2638683104e13446ce8d650252219c41493f0908f3a3c3ce8eb0904f383c90e8eac846f348411b88118f163ada3c6c9131b3908de707875b1ce601341cd8eb5046e35cc150802f0256302c98a8e8e846f1d6c73984070cde01541588e8f22a6229c43488e5046e3674151813f12251d6e336875b1fa635ca3adc39b015e23f4150447b808211ec13f47358ffe1ea2399c445234e131a358c7891d6d149e28290e488f71a8c23d407f80fe3a2a23dc6610d3611ec29380410f7a1eec20386490d623914019873300be1e7c745473384ae1ccc3c38e8a8e67381c741914b10ce20a46bb46b18b560e443dc83970b621ac42258733069a1cd43568a7514920ca43ab8e2114e21e7c2b447359c3a095c1cd83910d5a0bbc15f8ed1055a2892399c6b10896168c2d887870f021e34356852d14de3a942848eda8d631ac473087871cd11ac670182572296219c45291531c961e7c734447b88f6149c0208d3f0cc21a8c2038d2f0d361ac438dcd4f0f0e355a358cd331a4e095c194918107fa017c3cf8d568d371ef43dd83f726a118ae26d8d468b07114402b91b28a4f149c712840708f61a8c7184527808209fc0208d2b0a4e38a42258dff04ae160c342862a8b0737fc12b85830c57487471c458384ae0bbe3de87b90e0a0a8c17745278f7a1eec1fb847b1c6219849a8447b80821a6c13f432780aa23ec41483268863132c6ce440f899636821b3ce6f1c963a5c347840686cb13246a3432788ae4452183c5570ef90aae85791c684f33a3c2288d3a80ff39a42258d5680bf017c69d8e6f0896392a02fc05f1a5e113c722405f888e115469940418f7a16d41ce85ab0b4609bc13c804100fe0d9402f82ab064e0fdc3498921080e199c264830708a60d4e3868e54864f0aac1cb839106961eec2d587b90b6215ac3be868d0c4a1134183c70b1d2d0aae1a982ab080e0e5c1c8834b0ed60c1a155c32708920aaa193c7891d150c1e3dd87b90efa1e24346812e80bf0d9403f8041088a09e4137827d04ae1ef42d587b70b62017c23d857306ce0c1c21883271c52381c6f18e4523f2194443090210e1a)))) (q (q (ReplayFast.packedGroup 6 0x52401780010b4616c411d92312332017a11dc5a3072e16c43a485310f4a0c7211bc237029200bc2638d3f1ce6113c0188278846f00bc0a482371a6611342248d3b006234ba11bc02f08ae114422c8e45006239ba110c13d054105262228087800248e2018c001046e3562017c445005e021c018412580020e6c11082270133199c150408780024422017c02f0082021c728804100021d6c6ac4087805e111422c8001072e0c9c9188407245e1a3c3858e970b02148c18e87a31da9013e72584c10f2a39a2018c02f1a5e11140008d590cda0e6c47e8232805f0fdc3de87bb0062192421f87bb0f7a0fdc01886490d1e00bc22b8445009e020e3858d46809f0fdc000839b072e16c401f8099044a442c8ca815700564a5c0844031805e114c22b84450cd6199c32883ed07220e5c2658083009e01d403b806b1a46349c69d8d431a96346c33b84c91a8e1acc15a80871a9e1e441a58030810f081c389832f0c6621a411d40838c6a132c33586670ca20fb41fe85b50b4616c422184c9010600fc0248045043e34ec6a18d4b1a36351c68f853503a2345c25f92070aae19c4359850f094202846918d4f1832338453b80590e26204c31940838992199c03d8d430e0e351a03dc001013500be0008041005e34fc22291088083198434d402f88aa0ff422280011d1e00bc020807b1bd61e4475a901f1c1e0cbc1cd83910992132c75682c71b3a0ad45c9407b8f2200041cd8391072e0d54029d04b193d01063c88eb50f3a3ac4389865707da0ff4000807520be15648dc91870cde132c7078ead1b3a081c02a82b500820c7c11d886110c6453c41b86b31d5205f46b9812522d901062d185b120e614d4937402f80f61114000839b07220e5c718802f0e6601d482f85591d6a461c34b92c109963ab470782c71b3a097c19482b518b900be718800107220e5c6f5802f1c1e0d2c12f922a80631eec3dc8693060d00be80f89bd1a4900061cd8391072e0104000827104da014c222802f0d2e34942038083010e34fc22a80311d1d021e2228d250d2e0e6c1c8839708ae114c0188d3a81071114692869707360e441cb8d2f1ca211647258031a096481c2ab8478805f014c017800104e201046998e7308b2115c73780311c89014e041802f00a600041388e730f7a1eec3db870d0e1639dc73d86670dca4c9427184df12b1020e0178053000209c473981490f7a1edc0958d6b0e1a39dc33387e080a705240008271046a199c029808302521c342074083825210c2029c001046a199c1858257000209c40a482350cce19ac1588697010e084432580330f6e3ac47548deb00a6020c41190210816358c24d8e8f08ce09ea043d05f010e0c2e386870b09923aea043c0331d623a3c043911c85630ac4017800104e2391472882350cce0d4a158c02f000209c43de87bb07ea19b486482351cf61c2c73942ab9d62394475a8dc70e260cfa13dcbd917a61b545c142358f7a1eec1fb93c0829300bc000827100821ef43dd8d3f1a660fdc34b86490cce1c346a1412f8a7a10aa017c257008200bc00082711a7e04bc0a488f5215e19d43de87b70e1a350c33386e506ca126c697900f238d0526878847d0c960d946974031800209b41cb8473006104be0008271008200bc69f826d072e1114224844d1a5e34ec018c12f245d00be211800104da09c40208397006200bc222844f098e48bc747812f8a46149418e84ea805f0004138803100ae052420386951d6a08d4453882b025e00bc6b982b11d1e20342828526846b0524203866f22ad052600082710062015c7288033025e2084857814900ae10bc33f82178d623ad20a4c057006200041388e51006604bc41090af104640847478d6322a63ac475a877f1d6d04be12b80848063000412b87bd0f7619d4228803107ea19b4864858302071ef43db85550e16052475d408180ae448a018c2570702020472e84510cea015c12b842f114e20ac042926d0e1a00c46b38e551b760c6c25d408184ae114433a805711e10006020825708f602040008d270206380c09783811c0d04be22b82351c161e7470d87911c3a35c447b88fb204220a410b8505025d08d61fb87bd0b6a0e742d585a3046a38744908667096908d622b865100661eec3db86732632430447b8db520420c5410b911d0a0a4c6c70d412f80660c2c6da8049062a05fc0c0814b1bb2014c0e5808302563582081c00108f60e6c33681031c0e23f47e982a106f23482081c00104ae11ec04080411a4e04bc70584510846101c337839b072208d401780311ac236d425b83371c3623cc47a90af1b12454c29485391c3a3764346833d057e040c2b842358002095c04080411a4e013411a8123025604a46b08d87096e437c14f8e130c9a24ba11ac00104ae02040208d27025e382c2038c0b1c3a1a343fc412f88e6209425a4001810211ec020812f06f2000469982351a5e09ec22684eb1a7509ee0978041010209ec47a80011a66018c1554235825e010423d808104f623d44468d5d1a36095c0008d3300c6447c6a382350d1a353c8898d2300da42bc47b90210ca2112489a885f1a76052c3ce8d1f06ce352a11ac04104ae101c6ba8d2e800304bc020808104f623d44468d5d1a36136c09780411a8e355c020847b025e095c13d88f5111a447c00080811aba346c20682351a76) (ReplayFast.packedGroup 6 0x16c421185ab009e15d4823856b04e61d4c01787b70f72227c45190211086231c0cc8061042e142488e800500c5085e1338e24833300048238273010b099c6ed40638a7e342c2bf8d09033217049f2404f805e000404282b5009e085c1308e4b1c5a099c7168e9d0c9e19d48f688f711ea408444690af06ce0c9c6e18d3b00c6382c823923f1bcd018e03191f9047243346f3831f0a720802130c217009e00bc135848104c209ec6ab867523da23d485783271cd109ee130826b09020ad4028912884c309ac2408217056a02143c48e6104c20e046a7426b842e0ad4042802f00021edc3dc827b0c360ac43c482619c7a09ac1308d4f05de3872158cc7f190231f42e085e90c0e236c46e892d1fc61f6c3eb837f0e0e1f1213dc217056a014471f827b04c244a41778e2084f7085c02782b51cd2187432786750e46021401780010f6e1ee41cb869f18fe320463e88f711ea17041278a2b204242bc63083c3079209ec1938c6d185601246ab814124c6025a10bc08500a2085c747409ba03a1822027c08500a2013c7478eb10f063ad2027c09b0ca2013a04dc2b5010a000416388f5111a42bc183830b1c76397413383271a960ac46f988d70136386a193c6751ad90c2e042830a863742bc3de87bb13ea192434a90cf1c050c2e3ca87831dbd0b1e04282c7060f3a7474c877f1d490b1e33a82b5005e0b1c34f82b5010a099c3c18e3c85df000404d42c7805e38ec133869e856b0ad404282c70f463b7a163c791056b021474e878b1d490aae63f8c7b0e5631aa043c03f062a4c4c0c040858cfe00bc000808505560bbc0438e4b1cb21e543d184c11c4a0c9c0a18267058d021e15580870f6e1ee41f386210ffd021e177831b05560214028802f0002021c15a830b0c361ee43db914d190231fc63e85c10bd236041bf870d11410ad6328802f1c720c1c15a8e1685df0c6c15580850ea60144211802f000216ac1c883970b6239447478ead0f4638c417782b11bd615cc1a78cea85df38c433f875307220e5c69f803305de383c12fc34d04be42b218dc2ab010a19fc3a98051005e00041c887b70f720e5c18d861b0f2a12043ff87a30b1a0f7c19e8e511d5a3ac469f8e3100660bbc707834d04be08dc194886518e631bc838872b06c10bbe1778d3e867b0c6c15587a309021e54042867f00a200bc00084c1067a0ad472c8d2f1c4a050c13582c78d3e23d485782c6856b000419f814305690cfe6a38e3900ae09ac6ba433d85560c6c3ca84c10f4612040428051005e0c9c19e8e39060e385a19ec4d1056b0ad48a68d74864f380c1838e248637014474787bd0f6e1c3426f91ad1d250c2e328802f000238b4133847d11ea42bc1838e0b02860b1a183c06312390bbe0a18d9d229a4a0215ac00100ae018415a42c7805e000446c91c700ae0ad602e8d991a36360c158c03f0902442a155c08500a23adc76a8e6905561c3476442ab8ca200bc00087bd0f6e05f433386e5249235fc24d8293006e102c44a88311b9a13446d740858e16021213dcedb1cd20d9c6ea41498092495204dc03f09024572042c7530dde014421180850d3218d401780010f7a1edc7288e8f1d6e1e543d18eb11c62195c1558049029205f43728d73093600dc844840b1b3a226c037882b013634fc8a68057236905263848ea8810b0144042814904f61c2c3ca8eb684f71eec3de86490cf601443858001003a089c17f802f0f7a1edc7288eb10e2610246e38315013634fc3848ea902fa1b946b9914d025631644fa409b8902026a0a4c6670e1201443858ea8810b01443858e8e80a30524273805080ff29ec3668a9680a3052423f807f00a2198400087bd0f76168c35086490cf6009c00e9333107616ac21185b10ea615a4158853d0a8e379c15a827b06ee021471642b584b6099470590831c590ac64fd82e912c902162d584230b621d4c2b48391072e0ac413283e9129227ec3c9812b0a7a151c18e8d6f226e379a028c14908fe01fc330802f00021ef43dd83910d42192433d801d2666014473087870f1e0fa41588e2480a30bfc1c88033010a1e1c3c0878f07d20144823827b0562096c6ff405180a20ac6132827a80a338ec7168ddb0cae1424028427b92920bac4f9408585fe015c13d8253063e0db471e826506c621e4042427b87360e4470e825b12920bbc16c82bf13dd08de12f914a8293052411b80010cc20d24017839b07221ee484382bf047609ec1748afe84f71ee437a8bda8477320437a8c60846f05240008661069201fc017800107360e4484382bf1c2e096c57582d918c1052609c823680ff01fc0a0800100fe120c9ca823680ff198403f827909be1984017800107360e441a490871a8e349c15f82ad18c209640a4407f847601fc6a1423b8cc2108c00085b50b56120c6a0834904424e5426e42378b56108c0008661069244fa110c39b044101fe697865500fe1c6c6a58d2f0cc2108c01787bd0f7616ac2d185b10ea6355c3cf852d1a7615a4284853d19fa2a3c3508648829334ac3d08d5680ff34bc0178001250e1e6468f8d3b0f02353c29e8f44805f11140178149046e08ec831807e84f31ef43db86e4847708dc0a4802f088a08ec917807f80fe017a11dc149005e08ec02f823700ff1e7c03f423b847608dc00080490cc20894222839b104a12dc150423b846e)) (q (ReplayFast.packedGroup 6 0xecc2e7849f1b4e1b342cb8fd480a3188430c805081030ef41f0407b9b4e2682035c9671a5228fa034c9a90aee2692031c84b1fc63db42878fe880c31c8c0ac8e8080af1ee42fb8ff880ab0fd41fd884b1fc63db47f481590e4614d2029c5090a163a02028c3f51cca39a430a8ff8809f1ae435e82c2809b18d431e86e88083380419b81d080730ec436785c10f8900de97781c8805f1ae49ad86e4800b174c9f1400180020014918802f0cda01343a4906a80671dac2b440318e9248ba017c001000a00c4017866d0292168c2d88531009a41aa017c005005e0134336906a805f001420380370d2a1a34019847508ee00bc8a6803908ca34fa01cc005006611dc23a914d080e00dc34a868d08be19bc336802f0106040c47a888d0072381c9388e7a80730014203866f005e020201bc005006611d40009231006241f2019c001000a19b46ac839b104a08ca018c0310009002e1d98ffd19850016002800b0d8a013c01980391ce600dc69f4039800219840208d33090635041a48221007239ea019c04f000a00cc73980510f423a2a028c00500a21a8400280511c52198400580010f7a1eec3db864904ca27fc36684df13ed01467148661005e00043de87bb00a2192413289f480a338a41c883970d0e1a2c741825f1c0d00ce020804f005e00041cd83910066014c0b48e0e8067010412d80331c1d013e386800a807300fc37780010b6a16ac75e84dc806f00fc035846b00f5002e00280010072391473b817d1ad600dc0278e730c4a00040288d331d8e0a4c0be8d6b006e013c7398651005e002c24d8957112a408441888f71b9a36540a18e0704ba10b2028c00102fa35ac01b804f1ce6199c01787bb04d204ac3858e7b0016014424d8e0712ae224c9f84051a64a137c4fa404f800205f46b58667005e1ef43db827909364924149804f1a66014470384df210d0146095825b00aa4fc44118821105e22346e6911f10ee3652027c02f00020e6c1c887b90906098c1a48e071cf60afc11d82591d161e847144039805e00043de87bb07ee010401c8e511d5205f43338d73046a192401b8e0f0cde1a3c75682ad00a2013c69f405184b604ac02a907a80731324000839b072200e4029800104ba09a4693804f88d6442201cc02f007216943338235083900e647a888d0e163aec33382351c2e35742658da4806700041cd839100a5002e3de87b7235900160178001009e0014005867500664a1c01c90a7218223d485785291b6201446e89047219e36d2028c675025d00e6019866b0f761edc027857500024a1c8d88751062e002c33a8005084600bc3de85ab0b6236ec71280390ad6377c030853f0a5206cc4fd88a31c0619244218695220a0cac7304039806619ac3dd87b7009e15d4000928723621d4418b8397005e01440028dbb00724a7401f808923fa1ef43db84ed0dca088201cc575084612146978057237e2084857831b22a63982019c00b0cea0014027857500a2108c01780010f76168c3db87b90b6214b426080331cba1a7c47a88f9215e41c42948ddf007214346dd8069090a34bc15591531b120bfc18a8e610a72389418d83630c6a443201cc5750b62168c296802f000231ec242803f00c500ce0058005009e0e0433a802f006614246a58069214e37cc47a90af0a5100ce0058005005e19d482a8d7480170014027857500a2108c01780010b56168c2d88e51001614b4758850918f61214034856b1bd614fc642400b80a23944002804f0aea108c0178001250e46c46e3850b18f6121401f8038800b013c2ba80510846000400284850016394469f8033250e46c46bd8dc6806701440058e51000a34fc019804f005e000475885091ac6224444b889b215e231c415915327ea3ad46f590471c1e35dc4088e308017001400582691a5d002e028804f0aea001400087bb0f6e4534005866b250e0c5c8d887508017014402780050aea108c242802f0f76168c2d8852d0016199c1348d4b0a1209745378d27264a020a005c0050e1a09a46a14005809e01440178001007e0014943809f0072021400582671b6d0216000802f00a2013c01f8005250e027c10b8038801700bc0008051009e00fc002928724760bfc01c888f112242bc44b883f2316002c8e340399ca2371c285814123fa37ac29f92270c463d12002c04f0aea01442d185b10a5a00147288eb1007201a46f540398a1215d421185ab0b62061c29f856b17cd001602785750b62168c296803f005e00041cd83910cea13040028e5d007214a46f98087010a097470d4087800a049201cc02f113e408401c8dcf010e04961338e3a810f00040a48315010e199c1108fb2800b0014092804f005e19d412e8e030a12489a092c00500d209746ec4069807e0004031c14123f9001602786750aea16c42d1852d00a200bc0008069000a018c29488a311a20494284850d1cc236ec3898471063e0cac85f8e250c6a0522092c53f0b56108c2ba85b10ad200fc017800119fa04943d640638b56108c02785750b62168c29680050ad201a401f8051005e00041cd839100c602146fb8ddf0a7a142467e81258f4e025401f87b70f7213bc09e87ff06ee0492042c06923fa0ce409b8e6d1be9018e02785750b62168c296800500a21eb2002c675009e00bc0008273208e00142948084800b000434a90bf063e) (q (ReplayFast.packedGroup 6 0x282a02ac94300a225aa007c3cd217100260048141003a1114011809700131114320863b07ee0fd40048193001e1aba01bd37b1251003e1fa83f70012064c0d98037027a1e4c3c380550faa09c4007800907ee0fd40b48fbb1f723df4389823706521a0402f416988963eb47d58f790cfe1c4c11b832900bf4234432405587ea0fdc0048193027a1e1c3c981b3006e095c007816900be112c7dd8fb90cae01541388f7c80ab0fdc7dc8713046e0ca4476886110ca3d74483907100aa0bfc39783610f7e0f7c3ff4055805200741fa83fb00a9017e1fa83f70012064c3c38793006e003c49b805f0052008c00e83fb1f3a3eb47d592371ef223bc47685390a8e3d6c7b381af03560f5483c805580aa0602042ca4513a2058c92b4037801e00241fb83f51f1e112c7c4400f87ea0fdc004819302d2111432286410c76113c22a86af03663c0400780030f263e947d182210332072402e80850dca00dc7d0422188aa113c1fb83f50af623bc1388f7683670fd41fb800903261e8400741939f52113c22c84551f3d04f61fa83f7001d01fe2fd85b880bb1d0410b40558a5a176c0bd400987ee0fd40048055275e06cc78f405587ee0fd4004805d088e114c0d98f16806f2a0c3668aa8801301740b486450c760fdc0048539006e111c2bd81c9010a085c54186e515521b3478c4037801219041fb802307ea4ebc78f8193027a0c7c01b8085001e000c3d080551e4e1d5c1948a9b1df2158c12a4037827a064c222863b0c820fd41fb93af1e3e1abc004805d02d200dc10b800f0f0e1fb47938757153500de322863b0dca3c8403f86450c761b941fd83f50a5a176c2dd853302b23c841108a871552273c36884a10bce28541068a41075600da110cf210d9a01444e3413d8326191431d813d149e021410b8a4b0dca29543668f20827b0fd41fb93af1e3e000c31d8641088a0fd41fb93af1e3e1abc1b98f0304ae3c940048f15084e10947938713027a1f543ac891710d243441388ef8827b18ec320844507ea0fdc9d78f1f0d5e0dcc3d58f1500123c9c2a28f250e26064c02e8657084a04f40b4805f0442021449c8a93153608cc54b87ff0b820f2c30388db11ba24b47f19075007228b4507823d1a0e0a1c51b423387d60fe41fd87bf0bba1cb42dc8905099a200c3788f2284430fdc31d8641088a0fd49d78f1f0d5e064c0b484f106e61eac0ca86410c8a1c14791863b0e123c8437287fb042e297416b8a2c842f0fd41fd8c3c832b04449b2419387ea0fdc0078f2500ba143c7778505088a18ec32083f507ee4ebc78f86af027a017c3d0878700aa3c9c0ca82ff04ae0fdc78a8023003a48dc0c98ef8832b00a400e8180801301741fa83f700be085c09e8f25032a088454783ff14fe00242ff8ff90bba177c55180511395002602e850707fe05a454f85bd12760fd41fb93af1e3e195c78a8d351a720fac55385e90006427479388db11c219fc38988811032002435b86b50e1d00268a788cf113e21ac00484328443085c1fa83f7275e3c7c1fb83fb0bf208820cac63b042e0fd41fb93af1e3e19141fd80850a5a16742ec86e51e4208840ca421780ba05a4322863b07ee0fd41fd8447042e0724042852d0bb21b940ca8f18842f0fdc02e844708a63c5c78d83f507f6085c296859d0443000c2b4421780ba14244d241c9a34a2a7c2bc8a9280bb0fd478583f71e121134786805d03671e4c007419987ee0fec911405d87ea3c2c0b4805d0afa26b20caca7f0d9a2a8a02ec9a500ba111431d864107ea3c2c1fb8f09089a3c3435781690c8a00a400e83fb27ae0214299852d0dca13c40e68f0f027e05ec770820d052e260202ec99707ea111478583f71e121134786800f02d2000c3c98f110a7a06542be867f05ae0bac02e8085134901762788139027e3ba4770805d014245d20cac3f707f6488c54f41378bfe04da0c9c329032905a61fa83f700be05a40cc8447089e34b40c9419987ea0fdc02f81991a62064a0ccc3f507ee017c49b819282d30fd41fb805f032604f61fb83f5126e34da092c5eb078240ea028c12500a6187402883f7027a064c3108169088e3a1a09ec05107ee188409e84471d15064e1fc83fb0c3218542dc409f8aea182a029c053135901868038cc480ab0fdc1fa8eff1f223c0c3cf8f0480a7014c02a8061024a111427840838046007404b40618106050409f8053013e01564d285d700c201542ba812f91ba183a04fc1250b9e1efc322863b0dca027c46e812f1341027e1fb860f0c1a115422385e51dc63c64250809e80c70824105880a80a7014c03181930107138c04189a083270494031857d0c1e23749b391fb1fc6330c362884b131624fc1bb8d9f1fb62602035c3c50325018e0299367024a01ac51f813f0282138c031417d8b9e3f546614063803a00a40138023240a1efc32286410c76191c1fa86cd0dca018c79f820d0186284a031c63b0c8211141fb83f50d5e27f434e82e71f623c34532826507ce3e2a029d367024a0ffc031805311ba183c03584e3150505a63108ea0827b1884752406187ea0fec8198061010904de1fb83fb1231049609289a109be266a097c84b1fc622ac2508cc2824b266c27387df127d040e1fb83fb13ca24644f6409f87ee0fec307860d0aea179c2f48a7f12322a2a043c0b9213102162eb87308107) (ReplayFast.packedGroup 6 0x191432084cd0e0a017437784df00a6137c4d685750c8a18ec30788db11ba24b47f1805f0dca04dc0dd81e91ff2117c0e79000826f08e420785e90fba271c4e7837f1b4d017e2ba89ad0c1e236c496827d136e17a43ee837f134215d44d6860f11ba212c4b9862f127d014e00089ad010a133432086450e0a01742ba86ef0c1e236c46e892d1fc6014c13e820480a726b409b86450c761b94029846703763fe40e79001046a017c2f487dd06fe1f120ccc3f707f229d497089da810b191432084d1099a1c1402e86ef09c6139c27489ad0aea191431d8023044204fc04283cd03da183c0cc86e52002117a0ccc3f70052008c1fd87b71ff217642c787fb26c20fa43c881a8810b26b40428137883a1edc1aa40858aea26b430788dd1fc6212c09b8a6d151602142198aae810b0b8450c87b704fa3fe42ec8a9b010a0b9c1068a00826f15d44d6860f11b60fdc1fc83f507f617a46c083c325c20dfc1de89d914b2291c24f8af114d2163c3a087b70a360ad202ec6ef001208cc4d6827900ba113c09b84e709c629d452b833f276904de119820480a7014c273820480a729cc02989c281f70ebc14b81c680bb09e4004805d01f6137c4e140fb80ba002402880fb09be29ca07dc233135a170c02e80090f6e177409b87f106521334268870309be138c7fc8a2512b2276c07d8dac826f17743db8233135a002437784cd09be3fe453a81bd026d017613c8233135a0024377833f0816113c0cc840f00ba183446d88dd125a212c10b81c502b20aac5378a7b09ce116210bc37f07561f745228a9b0e9e085a02ec233135a17a402e8a9a88b30714317815905562582207c051067e08e45398a870bd23604273860d06fe25ac6e488dc83331904322844f0e0a0f3413c8233135a0cfc37789c713a217a46c0840f06fe4d8c24f8199139d102e11989ad00d209e411989ad067e1bbc3228641004600740138705099a134423887b708e6102c20784e713da25bc4e880eb0bd6183446d88dd109602149798459001e00b4106928888e711c432086450e0a0f3413c86ef26c626dc0ccc3cd046626b419f8029004617a430688db125a1f5c3a9819926c206ba238c4cd0a0a09e411986ef0bc608e420781bd08ab00047fc440f846626b419f840b09ce103a11cc239155d09e611989ad0dde113c266827d08aa0d5413c81e912ee3bac4db42798376113c26680011ff2176c11989ad04fa1bbc322845506aa18ec37283f50ffe119c4cb83a708e2017c7e582791f6a142c54d85e9114111c622784cd04fa1914320870508aa06ec0008ff9039e18ec372900088d71b3453d446794d24ed455744658bd217ac4f6445f91b623744968fe3186a4af411a8aae88b30fdc1fc8a1925c2274a22ac00106a5114e5518e8d14651136516844d12c1113e1198442889b01ac54b444380d226b2207c33f0bd23604306837f079223744a389bb1b92277a205c233135a002453a81379dd6276a03dc5db0e6101a60148023081e180c1ee80690fea425c62b936280d3265c09b840f065216ec30187b90c0a102c0048443089a113c1a985db00d223747f189b1074e01ea034c0690bce26a2227c605081e102c0048443040911363f680f30409110e014802303ce139c08781b30a761fb462b440b881e110c0f3840f0aea183c46e8fe308861ee4301835304fa0bac205444794521b34519440b92ba25ac2058da68887103c1ee86030c0a00a401182610fda315c0f28139040910ce1d38da6826f103c1ee82c50fda098420781370b1618143dc860306a6079c27844319322262c4d4835907423f846dc40dd87f20fd406e85df097e1b14450442f89ce163a216c0090857139c4cd442780a225ca207c40f0f72109c3f6899712ee26c42f583a700a217fc24f897306a62682213c1b1081e265c16b8986881f103c4bb85ff01921d4c3fa934107a20b144d489911b72063c42c88170a9a26949eb89b100a207cc4b94425837639f220ec5bb067e06ec7fc440f92ee17fc32f83d10fea0b1420e840f127d107632f87f50362261a207c5eb0f72181407d83c503b63f7c46d81fd19360d4c13e8ff906aa176c304806b274910363fa820288170e941d383a1128625ac908895288131fb475c4407937e014451943eb8b8616f44e443c1916a23821cec7d107c10e069cb88dc865306f4194431b82ee0c6a1b3c3dd05890d9651c8a05198a27021a5c34b13750d867ef8db886ab17042df8a8686a706ec2ef8ff8869701444f4433f8b8616fc4e3433d867a1dcc4c382cd13010cf696c85e10c8a18ec374918d1a8a4b6c014905686731d0c3fd8d4486531ee48d543278f7244ea0d4c1a90ae50c6e1fa83fb0bb64ee218ac5df01ba0742185c5e1027e0742183c369242d0bbe2ee8c0e858f1d0c18e42bf85e20f5c8de42b58bb214d2158c3f907ea1b8c06f901485570fd41fd85d90a5d09f63db81bb0bc23fe213dcffb038909e60e68f6284e70bc41b4831c84d70bc41b483cb0695099e80d860e84c70f1c939426192e6097e02889b084bb0ef4515425991ba3f8c2e3406980d2182a081c5e50bd217ac2f3810284af0ddc1f4423b84fa089a11cc05113a108de011801d21ae00b211aca8b254e2862119c4e50391088609f802c839300244cd41b394e601444e141698ea21ec209ec9ed01f628d202fc6cd0d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2481f43558012246a19fc0090b6d0cf60048902864f0024992431b8012364a15ac0091b190ace00492f6856300243a642ab801240e213ec009252d0986004852084ab0024869425380124322128c00909550616004818484770024324402b801200aa11cc5fb0ece1f8a119c03f047507562e085e9056904d609a81dd222d07261e385c103a906ae0a591c2833307dc0fc80ee827b20747f641378ae61e442b5410389ee161429640a580120a84052905281d700241e982871fe23a6c0e09139008a00ac9c8933a81bb0f443f540c788764752045c6610d5d02169d38bcc81070024333932480d3002404540578036440202ac7151a21014e385845a80a30bc47a9401d917e22ca004c01d132e0024175893e805b170c60b87d10045009e08683d920690026216802d12ee00b400e82ab03fe06ec00485db064e26b4013827d0bf215d430788db00a226dc49684e30c8a18ec84d86e9027e37a42f284311a3a3b3c4c34027805a002400e8605004e07fc3dc85ff084900b63008054804f009c2ba842c804f00742718355132e009c4db802d1361009e2328605003a07fc01389e88013014c00480690466187c30b861300ae0e3c3f4406988860026155800880530f647f940098052007400481ff04fa17e4217842c801310ac22280090b1e17f402ac05307ee0fe408784dc805300a4028c01d132d00a601481e704c100a64d6801d005207fa016c3bb074e49cc3848146805311944d88027874e127c06e89a080470e94040401d804e0aac4d680690046119430688db125a00740818053005227b468e91d913a900a601382ab135a01a401184650c1a236c4968029130e34744db4029804e0aac4d68023020629844db4027803a040c15589ad0b82170c2df81f3138e0ac44e740238046009c3f88260804f014c958402383e600760298029003a008c4b7802703d20152011c2ab135a00a4011895d0b7e007408180530bd2183446d892d1a3a42f44a840278c06097a011c029003a07a44a181bd00a225ac3db85dd23250076014894702060aac4d6801d004e4f544a1805112d6020c4b783c90045009e00e8029128e040c15589ad07f20fd40dd85df01ce0c9c25f896f0dc60f244b585c1004729840ea8950803b007415589ad005225742df89470206008c013802d0242094c063401d855626b4014895d0b7e251c0818023003a009c075802d02420214063ca6112dd00b615589ad005225742df810300a60fdc1fc90db09ba25442ff83c503aa25ba014c029055601a40818053083a436c0fe85df01ce133c016407b91b6183a014c2ab00d207f403482ab135a0cfc23280530c8a190431d83f90c8e0fd40dd81c918ee0cf498783550dca13c430688db11ba3f7c4968fe3026e01ec11c831b06ee066420387c50f820dfc39180291f6a3d547eb8509027a11fc8f38a2a80530f9415589ad00d206ec0e4833d063606641bb8029004606ac322863b0dca19043238c770206083491080c704a2459a063c6410046191c1fa802704aa1df406382b31dea3bdc3cf850f0a123b948ac8f5e880f0aac4d68069067e11941aa860d11b624b42138d1d088d01ee1d685c70f8a1f0c23587230b1a01ea11cc2ab081626b20e4c10300a6190431d80290046007432383cd050e0d2c000839f246a341c10682fc80d30aac4d68069136e040c20381e9089a1dcc0e48238889b040c0f480530ff642f411c44498ff61dca203c2ab135a17a408180531342333c46d892d1a3a42f44c34239855626b49e5823906ca101a19ec7fb0679109e54586cd155d094e029810306960a1c86d83cd0376190401480230c8e1ee42b1839f26ea0bf4106825286a70f2c1a9440f86d241e2205ca1b148a0fae2f48d1c86cb0f1c0ea434b879a40220e4c10326be014c32083cd050e486c70841038206072212fc7f1212d07264c082e3127d040e0e4810327ae097a0e4c1c912e5040e081833f8556110a081c4e303da0aac4d681c907d60cfc42588dd02050cfe322863b0dd20aac4d681c9069617a44b9833f06ca102c1fdc7fb12990d4e1b4924c867f4cac4d241c9867e1784322863b03921ba49ed41c9867e09f4155840f09be17e42c781c882071834307857502050cfe15589ad081e000403483fb06a626b426f833f0bf2163c00443fb855626b403481f303d213c400e83f707ea397c21384850b160fec20544278902040c205441d85b2261a207d3d7037600042ed8ff9055626b42f2840b930206e44d843fb8bd2179c553434b93a22a2c6628a18867f137c5038a7314ea0ca62f481b8856b20543e242b3940227ec3ab89f085571874119402d804600b422a427986f6402a11bc18103a108d637793b484430f0c6c041a99e2606a478e4217a6ee4af20d9c131005906a62248f2a833311344f0413793d2114c4b5405d8bd61822029c05d0c3a110c0294085850e0f6c3dc86450c7600a400e8647046e0a841cf86c50dca4d2c9b88def044d020e3f8877280bf4f5c0ff405380ba187404284cd00ba00040298445010613c402f8353135a15d437783f707f20fec30788db125a08e42f492e10fba0ed41e1834b037a4d8c062858f034a109c52a405f80ba0fdc1fa85dd1ff221046de82b31949014e00089ad010a133402e857500a613c41a981b30c1e177446d8ff9037a0662029c001010a) (ReplayFast.packedGroup 6 0x1e5c4cf47d185e241823d2c3ed07e21e863668fd51b4d1e664ba81eb12e1184e1de83a704f6184c30c479787da0fc43a7479192aa09444b6408787da0fc47cb85cd010d1e3e1f683f10e12128a3c6c9710f0307d449e477985d626523bbc0b924be12923b8c3f307e2173405c92608ec70e9c984474d8be21d323aec5cf0b9627123adc6cd19851d3e366817c8e9b1ecc1f983f110fe4a3449987090fb91d2e1f983ef0e8b063c2a588c910ba36e239ec4e1133d14f62fe92588a2b01240c0447b880e079222bc1d30386405a228c4452415112e2288fb108963efa228c45708a23e9a21fc48f08f614540dd85d90f6e16e427c842d0a7a13ec11d841d24ee450c21f802a8e7306ec13a848f0c02047c62185b909f249dc27d842d0a0e47a48a147338e0e1cc680d86228e3719dc2ed81bb0e351cb633b85f90bb606ec2c384f70ad21c6e21e80012242125424b86748e2b0fc41f9887c8e230f4c965470f87662282386c3d306de4b2a383c5bf27551bf61f380768def0f442ee825e806300c491846bb80924cca35bc3db20111ad608682c08d631c24450469f8eae097234dc6b926151a5633186938d7608ea1a3c3470f9d1a3e3b38dec8d0f1b3400546838bd606e2340c18723e519fe7ef892d25f249fc656458589ee16142b6467d87b218aa33ac4470ce919de27b85870bf210ec01946758bb60aac8e84673a03e4efa221c7fb088519c62ee87d28cdf016405091dc8cd30bdc96246558cda0522327c76305f20d3a27cc4f901891466330874489671eac00187b0895b12cc25685190b71155600d8017035d04fe1e98287057a091c09f864f0caa155232bc3bd0bd233ba32ac3d3050e0af4123813f01be02bc23585d114422ddc32a86cd16dd19564198b2e8a0f1114621413f87a61eec09f85068c9f0f4c17b82f904fa141a2e8c3d3050e0af412387b70ba209f40df93388ba31edc1e98287227241fc28345a9886a45f22b2c5fb0ece1fb41ed87e688630db421844d38b52134a239c57708e50a6e000829a86430e2c19041438286193a293c5d90ac914962fe8526881f006c29241ab8796103a081c5d10205010e02181aa857f0db415f447b8bba1d2a1fbc38d07ed0e663f9847a84671984119422f8db63782103c207045d07861cc81e08a3b0f5428e46519bfa4312218c3d30861193e348927a8c9b0e54888433187420cc218cc1bb06310fd61b683f480f3046c03c43f787360fda23ec3d104bf1fc423e825e8c931fb496d46478c0a19169eb82028c8317045bb463b87a21fd4162439d873a182a319c6e323d518ae3db839e8c530f4c9bc46258b9a3dc2269c5af09a615a2311c3ab0c5d187e2bb92e28c3b45dc6f646138e46184a30dc4c90ad10cf61b5833c8c333fac1f046179a2a49a495e46158b82182a309c1591fc90c360f1830c8b77000413a45b78bc207422d6c5eb0b570ec424f42a9925a21ec15487dc855b0abc1568f488b4f179c3064583a0ce45aa2c0c3730d5a1eb22b2c74123a10a962de82a48a3f17ec851449d8a3e12fa236c7790ac511ae1e98287058606ec1cf82f705f2020c1aac0d301c200aa19ec23d20f1070605d80b9181903ae24e8af30d9a2bd203bc46b227204fc235913900020f3474d8287072a01141aa83e903820c741068793067a466c03b80eb0efe160c23691f70b4a1c0c3bf86ef037616b41ca85b3037a15942c08c3118ea322c6dc885719421fec64745a58b5a16cc2b4861f193516063bf85ad0b6606f42c08c290eae30b43ca85688b0700ec3868eb28b031bbc2d685b31a7a3abc0c385730b0632ac2c08c728b0732242c0c73d085915966038bfb180634f467b81870ae63012235c001079a3fbc23585648aff0b0c19382bc88d7086c022846a8acb00047f883cd1fde0a1c10682190aca117c08b8e6c8ae3401446e4565850e0f3480086671c1a10b486d806f069507061438001079a07041888555a2720e7a0e0c3cd050e0004188839f0382037c0de81cb263d01de0388077057907061e6828700020c441cf81c1039604fc9d845459952076229fc6e31b8914f614793d28a6b1edc13a452f8af6183a23ec47d0fcd14a62f384768a4f13fc0ce856c8a4b009401084668a431ddc3b8823a8a3717ac75545158bc205d49744419891e1b8c7ff80e709be106480a450f8bd216f440a85c68a1710d49e144c78ece1cdc25b84c68a1315dc27a860923761452041c2870105141e143903501070af4041900089df0a1c0698117257509ee1d2827b004513ae4258fe32685133e2988ed30a59118e23187ac899b0f0425144c78bf61f8a260c5e125b23514250934c8977212c7f18f6d1fea1f0a25bc6fd0dee08ea25ac5ff213d12ae3e7859d067e1f9a18dc63d06da0bc431f8635063512869668c71204611fe36c823a88fb1a3481186b9030911ee3b48c5288f31a148db44778b7a182a23acf6d15ce22aa239c4f50bce152a099c13321bd11c60238e01084219a43e94009801223a2235c009161d119e004939e88cb002477d445f801238ba22cc00925851156004938888a700249c5444f801239e2226c0091969111e0048738888b002491444438012424a218c009248910b60049242885700246f2442780121c42212c00922c510760048ea68817002473844078012393a1fcc0091c290fde0048e5287eb)) (q (ReplayFast.packedGroup 6 0x16f44af833b1c4e0b7c506405d89aa15ca00ec971001a021c00e89b5063e118c02e8a9d0c76298a02ec7b30b82017452f812f0e79017631d85c10f660fcc1f8847300ba275a239c7670c76079c2b1895505b22872231caa10c76299a18fc9af05d60c7c1c2c08713550c7e3d2831f070a118c4a284e313b9118e31787670b821ee40dd81e705c2252c713815908c64cfc36280e70bbe1cb47fb446387da0fcc49288bf0a261e321c2c9e303ce258a097c3f307e201760db85eb2429010627f819d02da477a00ec1bb010e0fb41f985e1003a01743f6804115562a24552838513d617f41eb8a990b7a04bc7ff82e1142d0f5e3db84f70e82426c2c384ae870b1edc0dd838504ea2a621c2c087155617ac1f683f30b7a11dc46e88bd05d6144c4b681590629017604383ed07e6351496d872300ba2aac54c85bd0a2222f446e80870c1e2aaa02ec01d00ba0e1453e877305c2284202ed2db003a021c231805d0b7a0cec54e83d714c501766a292d90cc6131c6a2872307e60fb496d84630a2222f446e80f3010e017454e43859a8a0e1496c446394f22a3452d83d78bf61bda02ec05d13c501063fd87ed14d5007604383ed07e200743f68aab0b7e0f5c54c909b0d8a010425143d78b7e0fb41f983f10082128c36293b7025f1c8c28891bb0c1d0106458812e803b126c2f0808725b2351496d86c50e46010419d801d01e60e144f18a9d0bd60e1a00ec49b06760fb41f983f1003a2a621c2c663098d0c7e2f5831e8677021c1958a910b8a2a02195c5bd0b7e29e218fc1b707e20fcc3d985c110fa237430a400d810e26ac4b8800d0b7a16fc2e089a3133e26bc3a093d71ffe2654170897e82ef05dc0c8c3150405003604389ab07de0fcc00687530321003604389ab07de0fcc00681918a92205c46f9392801b00344d7831f136a1fb40c8431f810e26ac2f385390f6a0c7c3fd89950e5625d40f3832585d624f218fc08713564b6c19d4191810e26ac2f383f307de03cc4ba8e5707ae1d144c7400d801a263c04389ab0bce0fcc1f784730a96063c195897503d20e144ca400d864a1ecc04389ab0bce0fcc1f8831f08c61d743188013001a18b40e98191108a24543ac4473810e026c4d54463810e17bc4d543258f66021c4d585e707da0fcc1f78757131e0c944d1871513120db4231818708e6230c45e85130a220564391929488c70bc404389ab069e0f543958974864b021c4d587b30bce0fcc1f7818313120eb43b88995077a182c1c281d524e6236c46e835f0d8a23047f1897b0a961f0c0c3872306ae1bbc04389ab0bce1cac4ba83d50bb606ec1f78579259626141a7835108c6000415782c9064a0e4c17b824312fe02946c84579810e26ac2f385788e570fcc1f8872a8ee3021c4d587b30bce0fcc1f881e90ebb25d4395c1b72429118e1f683ef0b1a39ac2318e46870b17041d383848ccb1994062438787da0fcc1f88e671cc648521c2c3f307e20e741c283872429199627d840a8c5f079c4ad45f785c2283223ec5d908f917be1f783f30bce4ef22f6c7ff0dd911c62f084710b6e012c19b84210cca4eda2e4c79d0f461f3a2cdc36d252915e61f983f124290cee04383ed07e60fbc1f892151cc63a7c74284610b1d05f61f983ef0a92407429440878c5e07dc043817d12e1021e0438505067613942bc899882fb17bc04385c9036a17b4317833b07da0fcc1f887b50b36220442988bb2656144c28881590e46269c4c4827302f917be2fb89b48bdb17dc19d85ed0be217bc55245ed8bee18bc0f8833b13c617b44f545f78c5e07dc2fb417d8f6a06d40be8757131d021e04389950e5607dc4da85f783e217dc4ba417d87e60fbc0be45f784a226bc19d89a70f6606dc2fb83f307e217bc4b885cf0b3621746dc9347131d1cae04389950e561dc239ec1e913c51cae31789a327ae070c0f881f90e5613843ae472b8e7a06d43da83f307e21cac2f6859b10a626bc87c893c8e571ed419d89e30e56258a252c3ed07e202e42e684a48ee307dc4b8474f887a025a395c5f10b9a1dc219dc33b0c5f021c4ca433b83ee07e40f8873d12e206d42e687970676126c1f683f307e225a43c88945256e1ed42f886c521750cee2e681f107da0fcc1f880b9094a22e445a88530c5e188c19d863b0e561d3c36285f1256e279a395c3f10b9a0fb405c84a51172214c311863b0e561d3e3a78aac8ee30fb41f983f1036a1dda395c7b5036a1cac3b84791810e256c4a087910f2e25a23aec75d139a173454245858be616123ccc54119591e3e3b7872c810f021c39e478d84ea257a309c5cf0c2515e64d18579134d1e06847928327c11cae2f889748e2b0fb41f985c70e5642da0bec7152509021e24d808703a605f41ef87790f010076251801d0a211d365528c0f1479021e3cc8975010e07bc49e417d82fa267c3a6919f02461e323a6c9af0f1e0bac274896d0f6a17c43a6478f8fde021c27481b105ae253a3a7c10114851d362e681b707e60fc443f8881126622bc3c792bd136905f63a7875d074e0fb41f8817d0f4227120bec3bb036e05f436687e30e9a2a223f1c2d705c205f43668a09144e4a6c175895a82fb0b840db83f307e24a342f882eb05ae05f44ad8a89144e4a6c504417d87da0fc40be474f87da0fc44ee874f13711e961d385cb0f491f864258e5a8fa7) (q (ReplayFast.packedGroup 6 0x7861ea920b03c211142da839b2265140e74882f106da4a54931840f089e101c93b41e1888a078423ec49722650fc61f88bee845b0bb411643f187e22b1c5f884b10a0611f46cb8e331711140e2588bf107e22b1c5f985e908fa17046cb860d0ae22e22258cac705b22e72252cb9d06ca2fca23ec1e9168111ce1d6849e87e30fc4101446394c22e22230c2f119410fc61f88ac717e632541748b7287e70be414d43f197de0fcc56385e907e20a1c1e68bf10b822d6c213c7d9209d0fc61f885c10832443c5ce441986ca30e21f9cbef0bd22fc40dc8b8887e3312c8878cd887df0d4c9e281aa870f17fc1c343ed8fda31c41c3c7e70ebe109a0a8c151070d0c860a8800f06420e1e03981ae870b0ddc03b4383a6d623721c0c70927690cde44e84a0865b03f40bec84b1fc605f2192c7f703610c562f086e31ffe123c20c80e71c4e14ac25f417d800e0ecc2e78f6d038e369c0a280350a6d05ae1e487b5036e3f7c496832d10f503ee2e78849123e03ec661412f850e14fa04dc8db199d021e1c08cce802717341e4862518a23eda006c857126232b497c8753030e0d4a003c12f000e00341b387671bda1fb40b58382801b0c94009838507da0c543a98087001a296c0be8a5e810f0e14526817d14a1003619b8325070a0c543a9800d074a021c994835907de05f454a85f7070a0c543a983ef02fa0e1c19287ed01361dcc53c417d8aee05f204dc3850962026c3628577129a28ea1f7c387066e15e41c28aa1147a1fb43a6894d0bba1b142588a7c870f0fbc1c24337864a0e141f7800d0f660e1a18ac007001a0e142e181b507e60fc44fc8ded0fda0e0c3d9831500260e142f38a5f0e060cda1f6c38507da0fbe2f389a687db0034003934f0ed237b41c187b3064a0e1e1c285c3036a0fcc1f8846324290e0e0098a670e060b5c5184325864a19244d7433785ae28ba192c00702d7004c4ca87a505ae267c94c8984810f1ee400381bd001a0e142e181b507e60fc4442808702d60c944d787b31102179c4d382750f4a267a192c649010d05ae0098994810f268c1c2800d000e222c45b808706ce1fb44d788871fc63fa44258f6d0a1a183a043c385001a118c58089a6802715e44da800d010e26bc3d983850b8606d419287b9066e05ac0094007800e25d219bc12f070a00342e183f307e2021c4d787b3036a48542f3863b134d05ae1c285e7010e26bc003800d134e25d40de82750fa5021e00683850b8606d41f983f102d604bc043850308fa179490a4087825e05ac0038385001a021c2f286f70c1e267c4ba81ed11ba24f445884a4810f04bc3f8816b001a0e142e181b5010e0fcc1f783f1242a0e1c7518e8908c218ec2c7416b8af226d4009800708fa180c4ba400782d61ecc00389ae82d700340da83850b8617ac192412f8af226d2003c00703a615e400681c3010e07fc31d89b4802715e42398384800f0e14003801308c5017e2ff847c800f001c009c1d3001a070c043805e800f00341c285c3025e0e0c2f5860b11ba212c0e288bd11b623043df85790c620fcc31683ef066e1d2c2a48759121e20f4483800726562a642048a4c800f00341c285c30c620fb4009800707e6189c0b5872f0a210cde2bc800d070a170c1f78aa5066e1fb4607894d070e3a24751846120d1140e2ec83ed0fe2140c73385231d4515e61c285e9001a170c1f983f125ea3cd204dc3850bce026a263c4c7262212da25ac3d1096a1464213409b801a0e142e183f307de026c2a44337951a28f41c2800d2656058c42688bf066d152e3b58761047514d627b936c8a071fc43e74417882a105c25b8665084a4a446f640f38fda03ca266c0db03a10cee356837c863f17f415981e4801b021c00689aa803b187429d400d92e2003400e84cd063e074c19d446388c6268a266c01d001a24f40f3833b8bd21ed44d189750b7a0cea00ec9b5003a003418589ae897b0354071802a889b10f49e1430b8bfe17843db81bb0fda11346a292d9113a128439b873f0d2a131c2dc8503004a006c0a785b7061603b2006c01d001a26bc32489b4801b007400689af0bd215d4257909b0d8a269c2bd899909be267c258c3ed07e216fc2668cce895f426c3db85db037613dc3968677224222243b0869288ef13dc396871b25be4f0a239c9b5134618ec231c577134d007600e85eb0f66170419dc1b7064b0fc41f983159102413a00ec97503d2079c1928994801b25c400e8385001a0c542e087b5025e24f418fc97503d21de218ac5c10f6a079c0978974801b00344d3801d070a25c418a831f03d225d43da81bb067614d409785bd13450cee4cf87b50b7e04ba18fc971062a00741c281bb03d2279c18f8a850f6a04bc2dd85bd15290c7e00e81b7070a17a43da83f307e216fc90a4315935e00741c28971062a265418f87b7037609d4307815911ba22f419b84190bed0cde1f683f30b7a144a195d2d90f2a4eda18fc5e90f6a0fb41f983f1133e16fc30388db11ba220445884a30d8a4b649db83370f2a391a18ac99512e21edc1c2801d03760cac13a83151c4e16dc2f087b70bd21ed40dd83ed07e60fc418f860b242a237445e833b276e1c8c28885f686770fb41f784bd0962391c2a98e40865700741de838512e217a43da83ed07e60fc4293832b08e2485493983871c8e1e7c3858e4c863f) (ReplayFast.packedGroup 6 0x181410187190dc61abc2ba860f11ba3f8c5fc8bb30f43171c5f6479b881613fc26a93c28ccb310c33246af8c0a080c3578c430386074c0ab8665202d1e5e2cf84ff046d1abe30282030e321d940ee86af01c2077c0ce81a50bfa06ec21a932705fa3b2c35086a703a212942cf85a300664352353d077007a1212350c6a10d4e08ea3b4d3cf1dc91b8e3028ce50bc2181410187190ed21b8c250877988761dac2b746e38bfa112c21e843b0eee149437147778ec21dfc3bc47698c0a080c38c84710bc206740d1878d0f221da4250843b09e21a8470247698c0a080c0ce871903461e343c884710bfa1d9421a8485264e1e4c35087788e3321b42c3872d0e321c6a23dc3d908f51c660dd819d0346077c0ee82b3068609540699124889715bc993877f0ed61de20abc605040617f40dd81570bbe389c24787190b7614520d4c44b03511afe24785fd0d7e1c6627f80010b711afe2fe84af0b76123c83b84bf09961b8436d854b0add12be2dd848f000216e427e84ff20ee12fc37086db047610ec8a1868d0add106635f822e872f13dc223854b082a4f9a127c1a303ba0acc0c2c2552381055e0ab85c10b7e2f8c0c282358b0e12ba0abc18510da18141018157033a0b3a0abc18510da176c27b8605040617f40dd823503ca0e2c1c883b50b72125c127843d00560aac0ab424f89ee17f429e85730aea1d4c5154235830a21b42ed84f70c0a080c2fe81bb1886045408d840b0556055c1cb877700ba13543a9853d0aea093c5ca4185a776181410181850832077c0ee82350f2d1abe0d1819d04aa1da2252c5fd09ba451424b81d106fb03841594235833a06942f485fd0376181414387690ffe083c1be86af0ea640dc11a86ef094a422c3eb46af8e32156421a843b0f561ebc32e86ae846b08d481b471980020e7c17e87190c7218fc99387a90b161aba2e4c4fd19ea15b220cc6050406310c0c284190c0a080c62181850b911e5e2e4841985b210623b4c19d0566060406981d10b4202b20c2c605040606140ce81a30dc71b8c3c641858c0a080c2fe818524160ed498686538bd21da425288db125a1f7432987da8ed31da411a937c830b181410185e10bfa06ec0c284ff0816038428a85b6830b1edc26a85b90ad6017424a81848ee31dc411d479181c200f42db478d830200ac06985b68ef311fc9db477789aa1da2317c4c50b7117262e4862e8ee313f43904769a78615cc2ba875304b91d9630284f08ec70e847f6471b89ee1c6c9e14759a57600aa3a6c2f70c55194e3a986ef23a911f66808bf9176611f45f644778b0e11da008c92d195a3f7c3089043267e1d8c3898653256a004220ccd01199232cc20c8cc68e2b33ec67c85c719bd199616a8ba28c5f0b545c841858ed61e240c245c99a02172416a8b9a8b934eac46e82d51fc6171c5d044a58e0e2f1a23ec2590c1910662e3901927550c6612a839e859f102c0d1829d8566095423e429195f20b3c574425f95fa2c7458c85e907d6422c84e419384be18140c9425f8a1a0fc498083f10a1a0f3c9ae825f0c621dcc01293210e2a129212fc63107e231c43a6850c832700940fe41558ea6294c160412d8bd22fca00bc021002e0602012c3f10a1a178431890231a8a198c56381f70dda106401285b703761edc332862f01ce0a7497e83cd068e0e7c18c857f04be1d949e380f5015e0fc42f081bb0a1a1edc56393d7260217243cd8e0105221c64470931302aa20e426a812d090a064c5eb425f879a097a3a6c3d1070d18c628687fb07e110661f880250b6e14340fb87650bc22b1c3fd93db2436325437684b9083114fe34282c0829b06ec1438515029a18aa012c50d004a072c1f885e10ff6486c4378d44804b14340fb876507e22b1c012838d07a20f9437684190a7e18c2148c7590c19009628681f70eca0fc43b8874d0bc206ec3db87fb27ae0ce49ed84430f96351436b80250302006402b829109be0e7c2c7871906e21da2012c025029a49d23a6cac70a1a1d940fb83f10bc2097c3a64771958e1d941f8850d0bc2097c18a81f70e9b1ddc20cc419278e1dc43a64419988a16fc20c47779a26335c8878c488e9b1d3430685bf1a091dc646d8fdf0a362e723b4c2b51c560d4212fc5ff04bd1d960f4850c86174b6c185415182a20af2304cc71067d0f062df857d07fe18241e084a68ebf08bc11d475d867e1f923acc5bd0b7e33fa3a6c70717bd1d2e17b802a8833106462647458fda31c425092cd08561d943f2473d8fda0cda397c53b24ee1112395c11f0afd1c562e185bf18351bde27785070dc7038402485b688ff1b7c23f46938b7e0d92337d3631bd904f647383a10279199617482e318a918c616c82e3193918be16c82e918c918b61d581c68c4f146c7ef88db0c4b17ac667461d8c72476a30ac7ab1e961ec2199c6c51db9081e1038332882f1ee430180c509f613e41ee84168a6f21ac29b45238a4614da303d231097d17de2f5881f0a350fc65f88ac705d60fc22f7c3bd076e33ca2f2c7bb20fd001e003866e88eb001c23a4207800e081a2e2c0071011005600380148023001c0084579800e22b229bc007119d14ae003914e8a47001c40744b1800e20121f8c3f1158e2f2c25881f71682148c0fb8b4103e22d6c757832517e5148e6cb8b888a231fcc0d843f187e2143656382eb1795)))) (q (q (ReplayFast.packedGroup 6 0x9c63c385c9266500862fc805d07ce0f940dd860524f20084137827119ca46823e5cd01058a017431d85f71a021e461b28b608eef067c12a83448ee34d543d6471986ca2de22e4d1031b0a13c2010c211041e17243c387890a9609fc765871f0e3a0d0c010850b012d172635f827f19ca1eb4345875109fa172487a90aa8d7f1e7c3c986a30d163b2c3b8468b8e3e15a42b6843d2089131e814879f0f0e1a2c98b856e866f1ab427842c583d2017211cc2c5071608e43b38c71098e0cda066c3b312620334499466f8e8619bc16346af853a107233ec31d0cdf088c850465b834e067c0c2465388fe25322fdc3bd076e3102232c5dd08c916a62c384f70bb21d04293909b1ffe3f221cbc5872232161c3b583968aaf33a4687932b1849153e143867c86cf1fb41b345358a6a413a257c4af165114f6569932b161112be56b8b0b26ce2caa252caff06ca2c82167c40b03090a760df920c80bb01749c74185830a035c015425f92462b12038c28b0541017602e87670e5a01c20abc5eb0cb501c602e825f02ae18140388e2709e101c612f805d0c0a080c0a583dd009201c20abc605086a080c2c587670bf60f740ab425f80ba1d9c302820307ba19ba0abc1a506fa14940dd856922e6167c0e881dd0fae05cc99386a705fa153a038c2cf0849017602e815715990176038823502ae017412f829d0cbd10e62f0876b0eee128214ecb23053a4ed220dc79123f90a7637786f5206e2ae212fc157157d01c60ab8acd0c0a01c410141e3877a236c76188e680e3097c38c815715960a7412f815700ba4e6c21c81e30ede2bc443981a522fa14942cf807106aa1e5c02481d083c7055c02e939b04be0a740f183a7077a17a49d4839d0676106a21cc3a7077a17a42ba825d03aa0e743a986c506ae0cec20d8af1034a41841a8806f07260bdc1aa82a088372c442878b0686770d6455d429d8c0a080c0ab825f0bd201749cd860d11ba3f8c38c853c84bf055c566865f03c601748f2815727360a7412f93a91596305c473881d077a0e9c1f0820d0aad097e14e81e300ba479420d81570c0a2c6458a8b1707fe15f412f87ff1f5d0a761b687d084bf055c02e81e3162a4e6c58682210dde097c2ac81dd053a05cc252425fa3ca310c12f429195c2171c56d41e382ae181456682030b1612bc0f18157157e0ef4565858b0c0a0a443ff83a70872221c7f190430e461e9c19d87aa88730f841ab87af0d5a2ad41af8aba8523078c0ab8abf077a17a456583a70b1601749cd86050ea61f6c49889351fc6207499f904307c21b1439187ff06ae3e143d88ab5266e0a420f1c157157e01749cd81e30b5210e20f1c157157e01749cd81e30b530ef42f487531445155e55e835d15690a461af82908a7b2c6458d85c7161110e62c5843906fa1f4c61781d0887314942fe81e50ade4b9c220838d08720d540e880ad089d12be0d285a883c701042c581e303ba15bc220807106aa1f940e844418b3e459202ec3150c0a017410144198dc21b6c11d4185830a00aa02ec4190a7a01742fe8e2701ce177c0dd80010882419c2574441800214f42ef81bb091e154a20cc53d00ba17f471380e70bbe06ec6d98e9102da093c0f2838d2382113c22084391c92086c20f823b0db63b7420c453d9c4e039c329853d1c4e017426f80e702ae0b949d48acd0f96155a329c05d0002177c0ab81bb0aea161c1728acd1fba155e2fe81e5076a49cc37791428a9f3b2c350453d90da05bc127853c85cb17042de8b2680bb181410182e500ba1814713865301ce177c0dd86be80bb181435780010bfa194c2ef81bb0aae153c02e4607a4ba181a357c605040600043028e270ca60b9407385df037617f402486af0f2e4672357c5870a7919ee99992310909194e0ee820285cb389c30282031d2205b420541578c0a080c2fe82e501ce055c0208e91049e36cc71385df1c92194c0f2838d0436470422786af0872110420f867b0db6124425f46af85ca389c0ab80e70ca6181410185fd00823a4412781e5071a4704227821b072239246d985df0376123c26f91430b72107c76e832700f2083404e465382ae0b94748860504060104205447b8e863ffa186cdb31c4e039c0dd821b06220a6c765854b0ade15cc2c58f2c85cb18141018157008217f435787e3061a073c06980e108f600ac2058425076a10f42fe87e91a02194c10687eb05ca0b4466547eb98f20b5c63447e9853e4f623f2c173037601c412a844a861b1264186478b8f2a1e8c18e430d861a07442cf86050406055c3f185fd0ad6132c2fe81d10b3e15ac2d081e5071a02b410c843d08b11b7e3bf878b06390c3618684998b161d92186c6050406055c020817308160c32225c001220d0c3630282030bfa1f8c0ab804102e611ec18681e5071a086c2258459087a15ac9be802f0541112e05692e70932152a186c5e1254a0c342c58cba861b17849ec86d90dbe152c724847f0b6e05cc95287430f6e01042fe81bb08964b9c2208689089e09543d6830d01591f8e3028157040607743e9804103ba0df40e885a104321f5e0d182b304aa02b23e9c17305390df6069837c8d5f47940ab46658b8216fc5f141578c0a080c0e981c302ae405c33286af1c4e039c30282030f970674024824e8f4b2f0c1ac8bb28dc706ec2dd429d8346067414e46af82ae) (ReplayFast.packedGroup 6 0x23e2fc843509be121493c84f724b2472487a408b80ba022c0478001001218147b98287001e326c0fe8421068a487a065c8571fbe212c7f188db0195022e045808f00ba1fec0048605013a1d9426585f9264e10dc23c88070ef215bc19b925908321e1c88d8f2d1dea0394205813a88f307740fe443787ce01721a4cc1d0e31022e047805d0c761d942fc84370692450c344808a886f01740048765011e0f9c04e800100ba181464d81fd084209d457881a3033a41740c28ef501ca1da21a4d0e7069104ee320813a811f01740048605011e3dcc21b4083850e020c8e0820f19ce00aa238c3cd050e400404c804f0dc910de1438a2121b60f341c28001193607f42d885fd23ae186a047c08f06fe10da220c3e5073d10de047805d0012181420d842183fa0f948e5441b80ce0c32047c76500ba0024302808f00db0c443c386a90d46106c11d8419051608bc10782a109b6035c03682b30add106e27e81fd03ba40b2188c37b04fe01bc0fe81dd06220e443b78440849f06fc82d408f8eca01740048605011e1e1c20d85f903fa0f940f28525041e093a20dc0e50835023e3b2805d00121814107808f0837035c183c1fd07ca0c7a047c001011e07f413a830687c716c42dc43b583fa077488c4391a05243742b7437f80ca0c32188c1dd037a0004107879a861b083c04b4307879e17f40f28af106f61fec106827f042240a48e487708013017400487fb27ae1dcc6a285e108e24b6421c873709421b64183858b0d42404421b8485083615ba183c05d00121fec168c7730ec90b165b085f717450ab61e382ad1b010a666318c670b8e316a0b4d17b02d104ae09582d117362e445d1850f174104ae5b38b7116f22ddc9e7850e825304a4776812b1e6d069e26185b8825304a40938ee682932e6c2be8b9681a7162c1bd920f1f0a19ac2a5402f891e17e471385df03760dec1f48391041e09d414e818080430264150869b0dc9002602e802106ee47947248385038618ec1ef85f90012095c0f4838d076a086c01780e70bbe371410686db083221bc2a5843b0f521eac35084790aea450c07a860f11b63f7c06985910b8216f40ed8c4681a7055c80b8365169900be3028ce5004201740048257043647941c68d01060e07a41c2863b0c0a00bc14f84f1034e1d4c2a582990d8500be01091e51a020174004825704360ed41c681e9070a18ec302820d054200bc3728495261e03d40ab82e918620d9461340098bf20174010837723ca39240dd80d301ce177c7138e91091e0f940b6831104363b2c11d843b00020e7c1448255001215441864009887617e43bc800900ce01cc26f91431dca1a141068ef5279d034e3028ce500ba07a401091e51a020ddc1c2863b0c0a052407080d3043610842788435034e1d4c3b7877f0f0e152c2338485092a019498782998dde0dfc2fb93e51745069e21a805d03d200848f28d01070a18ec03690f51b0a13fc9be818706aa1bbc0d3837f0bee34f45d1406da1c201b421e856e829301741f281e900420ddc72481bb0c0a083427881490622086c765854b0d4245c20a4c43523ca086c0e8859f21ea142c3b78787220647f474a413b96ca17dc5a4405581320522010c74f0042015424c809580ba4d7c0f4921b079a0a1c0dd868b0ed61d84708842d0132038404a919b027502563b284350cf50156010805d26be181467285f9004206ec02e829907d20e4402a84f70bb61cb42dc8519092a152a02ac02100ba0a641f48391071a0b140dd863b07c603840e7852d0a6241743e98655012a47f404e843d00ca01549be8483005e4bec3d84655a66a3bd2298c76100ba0b1431d8d010a624c6c3d845318ea6000c3568b5527ca2f6a296c5f90f561ebc38b865d21521d44893858287c701741f4838d058a18ec30282a1005e199c3728495261e4e6448987970fc90a6602e837b053213dc2ed872d0f0a14b432a8530853301741f182c503761c143f1860500020a642d8839f06861f9628584f08fc70a64345470580ba0b141bd83e303761c140e88017208201243cb850b0ec91f4e68087188e2f1eac3d792e70e2e4cb2382c05d0c7618142cf85a10b461f4c3b587610e0a4c3c641891305fa4f0c1cf843d01511c168738c870e091f4e30290f509e11c6638c8b648fa3179420c47cba24e1c1420c8070804300843a7ce27037616ec24785f90bbe000414e85148e3f0b645b2468b8bf21a2c000839e8e3b091c0d3917e8d772fe45d9847317c911f62f48b6086ff0dfc5b0402180ba00841e684691a020a1c162863b0d7617ac30688db0fb211f235dc05d0c762d842f486ba8b6316c438f839e8d772d7c5ab8473169d0dfe2f48d8104420dfc61d849f187d0086010805d07ca11a2336c02b06aa02b22b5c5c10b7e3342234c5db0b0e13dc0dd871b0e5a1dfc1a1852d1d9619b42a543378ae61e242b540558a161d3c9e1402180421dbc02e83e70f9618142fc805516ca0cdc3cf86bb266a07442cf84f108d215a219bc76f066e327c67285c98f5a19ac3b84337a2fe431c77a405580ba00841f383e50c0a0cdc1078211000206ec3028ce50bf21dbc3d687710ea210f402a87770c9d09c627e871f1d9608ea126c54b0e3a3b2a010c05d07ce1f2c162863b0c0a00845b2824d04e23bd404e803f244247f42c58435044e019428590e726f9)) (q (ReplayFast.packedGroup 6 0x161c2238471099e010c2d1853323ae04ac02382770f59019602e8003070a019402e8003079a0a1c00487fb05ca2b342f480790c1a01c646d88dd0fb23f8c038407980ba17e400183cd050e18140de829903d2047c9ac808304321d9421a8001025501be7f1806e80e30a4457140038012000c1698ab880df496c7ed40038012000c55a406d8b0e13dc58f8468805f1bd41314003805e0174001860506f6483c06983e90f7a0e3c24a82790b1610e4991809c80d31ef4929402f8eca0174001860504f20834017402196464f5c9cd40038042137c00140218042000c02e860500d200041e5836f00da320c038806f048a44bc870841922720fca038c76f22fe06ac64d847904ea1454713406d8ede077483083510c9e0bdc0378245041e022a034c06906fe0082034c05d07ca0004010806900de40a440085a5041a083c03c806d0b3a17f4054406d92260cda034c05d07ce0084001860504fe0844106879f00da1e1c1f281bb03d217e435f40218006137c001805d00420dbc1e5876f041e05a2010c065004240a4001805d0c0a482434881430f95019631d805c8043000c02e802106de01943b7824280cb09fc10787870cb60d4201fcae3257e2caa010c5f9086e0004001805d0c0a0f94010803f041a019421d91430d1a02242d2857304ea167c27f8143046e1082032c60500ba000c21b83e5004200fc31d848f0286025c3e592d4804317e413f802108761a148a1402184fe08443c3820d041e17e4138879f0ada15a403a818500d2067435f400380ba1814001808f06de00849cc807100ca01bc034800126ea1ddc6c24065886a17e46419399269201940908069041a07f4055800104664c8c3c6858b0ede1722038c0030042017404783cb00120004038824500de420489790e100d202642f28341064e11fc06e939b15ca183446d8fdf01ea00245668d15156501c6010805d011e0dbc038813522fd01c6000800300424e6407a805d011e0dbc1e580090c0a09fc3c3834d06a20e540c3826108f202ac9918b2303ae2aca010c05d011e181409d876504de0dbc1e5808d014a0244108843500421dec1a6915105ee1d62010c5f903ca01c411d828b0041090e20d835083cb1dd4688413b80ba023c3b286ad06de162c09d407183ca1dd411d847f00e1079668891510485023e047876500ba1814046809107ca326c2408211041a01e487a850b06863b2c2a5408f8eca0794263858b011d079621b93490ec9000e302805d03ca07740f480090ff64e6c31d85fd037a046c107840b09fe0cdc00084d5086a178c04b84a50b0e0c44001911883cb07a431d820f060e0f3c2fe81e503462bc40de8497261e449c000820d0631096e134825b1f05015671380e700a90d3e3db92d90bc20d1c23f4349879617921a2c5f909ae1aba186c00f048e11aa17dc5bf14c1020e1e6828721b6050c0f281a3010639b2168c247001d0ab65978b6f0fbe2dda03fc7b900fd090e23f82a0845f482c0ce831f092e1f5a10ecb6507d62de2045c419011502a62fc8121015202ac1f140198032087488141698cb605a210ec20f063d05a61a8834f05ee090c0c2414381ca035c07383068257475c2d88568814b2bc40fe83550396067c334408b84aa029203cc4ff04aa16c2004c05d0c0a00240458079050e486c9af921f03f901e603c858b01160b4402e86050116002480580790b1601741bd83770b0e15d431d812a80f301740458169001218140fe808b00f201740a1935f06f64174004877327ae18ec30284f1086a36148b981dd261e1bbc9d082e9204a0ab41a241438ec2050a03cc08b00ba01e40b4c6050012402a04ec6ad041a1ec4335816880f3002430281fd011601749af837b20ba01e426f8009069101e6045805d079e0dec30284f1013a01e417d85f909a2132c0ee822f264e1de4403823b043a0b3a17dc5f903ca067416780e5025100ce2cf859d0065050e3b58785028509c62d98270828711fc3e6408b80120174302808b02864a4c10c8299a6b24c8210cc3cd050e162c10c919b061908662c587a325261e7c13f820f047e310c0ce82cf09e1050e004808b25260e4402e83cf0bfa022c3cf87a30f12162c2c385750ff6002431d8605043211e417d809d0286102c27f83b4828717f424181430bfa183c46e8fe3093215cc27e84190d32484c1748298893310ec20c8e490255120e0728f2d076b132c19b414382863bd438f42fb81161e8c3028009043211e408d83910bfa1e7c3ca87890b16083c205809709fe0bec13f83370422136c34b875e84330e44247805d079e17f40de808b0b1600043cf87a30b0e15d43fd81e50aa215640ce81a3228a0614307820f11ba02740a182191fc63bd414cc2d905310e4624c808b8012181404581fc849b4974800408b849a047c02e824d079a17f45788287037a0e142d8808b21ea00048eb424d8116093402e800909be1fec1a4c63b05d20d221a2c22118b9093604580090c0a093423c83450ede36121a2c60500ba1fec1a2808d08f201a4108820d0a161de41f28270868b0dec23c86ad041a09fc037821107221dbc1e585810c9e0ed43a8424d80ba022c3028009068a024404684830d5a0dec000820d042201a40fe85fd079e07940ce824d04aa4a3c3d64319879e482c0ce82fd0631120e57881fc868b1ab41bd813b84fe) (q (ReplayFast.packedGroup 6 0x16dc362815901050486090930681270dcc11e8093269103060608006829b0a443db83d30376036c7f8814d0b6d0a461e981bb050e1744315886d020e042c3a5427988962c0a13bc0f50ba109d61b6922484e3407c113426f82221742134c3711ea5098e1b4807684c30a7401542558b7e22dc44192ac846b4a942ce859f06ee39243a193d70ca6095c3b5838b0f5219bc3448572839f2e3c66281f3168d023e0e78c1c80f73f7c03d4037806e00e200cc08f173208d400c808f0c762f9211ac3650b7a023c00c866527ae2f720e7d3d7274102a60f98b3c811f023c11a8255039e02ec0548ba084731bbc2548487261d02a62df80a8839f095411a81cf011e006411c8b0484ab08d40e7800316f509160f48b5e846b006404781cf046a0b2c11a8003171a16fc2fb824303d22d2a121c7df166108d611a8acb047301842d585eb156607a4558423580062ada10cc435044d073e2738019039e086400c808f039e2e840f985bf0bd6183446e8fe30eb62cca10cc1ed1699073e00c863b011e16fc10c81cf06ca08e20e7c5bf0bd60f1430688db11ba3f7c7f181d9030e0d9409c81cf168e1d6c5fc42198032023c30788dd046a1a4c0f98fe30c7607b410c4235803218ec047824306ee07cc30788dd0d2608d2121c5eb0d261aea11cc1ed16c108de5af92a7169508d65fc8b471fc64a9c0378b8e843330043ad8c4e83cb2cc43ad8b8c83831b343688b8c82671cdc11d408f811e07942df801927ae04cc09c8365029104e65ed857d17d904ce047860509e2006404781e50ff607b430793d703e604cc5d185f911ba212c46d8fdf16c22fb45a385eb078a331499581d9171e2ecc0c38e49254a194c2cf843b0ed615ca099c5bf06ca17e40f6860f11c222a446e88b111b624b49eb85bf172e08645cd86ef07fe1c2438581390946116c24392a8811f162c21a85f9264e00643fd93d703ca1edc0e084e7000608d404781bb026508d62df82c51599070600c81e503d207b400181c1011f17a42df860d11ba212c1b2808e838316fc56681c1168e2e3c119c0b725da213c2cb88b50da212a2099c3390bc24b646a2804d09821a5434d85b9273204cc3cb4227925a3f7c2fc92e125f2089c65642298c1a236c7ef85f925c24f9497c82278b5e1a020e0c1c115ae030c57b4219a4e64af41e38b4c83cb18ec00c41d784aa19b20e7c5870e3502ce2f380b283271fb43044185837a105a0b4c5ff07d9059e2bb852882870f2c865413b8f7613e209bc3bb0bf504d6001819282570a1c510412187a60cf208ec3d30635045e2fc858281ff0ecc27540dd8fda12aa06cc3a50c3102ce2de850880f30eec2a240438d9a4cfa00cc0b300f2010c06c8019077617ac5cc8ba30b7e18349c293b5253e236c47080f50dde1d4c7ef88a903b2061c385847723aa36145cd8423172e052466e40198032480a06cc07900322d32059c0791729027e7f487131156330c05f80b30d921b4c291409588061004291407985ae01e2045cb3d046a2f7203cc09f008701e404a8043011617ac2b5860d11ba3f8c5cc84331741010e045807905c2010c5bd40a5828a001a04ac019169a022e16b8079972a02549c6801900f2000c56e85eb0bee022c58b4079812a4e3400c807916a60f142f5860d11b623747ef8fe303b2061c15f851f0e2a2f3c2398ba680f302549c680a5078a17ac03c860d01fe03f446d8fdf03b22f1c06c85eb01a503669c68293030e17ac30688dd117a22c40918993179e2ed40be81890d9a11cc59c8ba701b637a45e487671b0a2f149e883ff0782128c2cc8513006a059c41f8014814b00645a94095972a0274021c7ed0471006606c8043014a025406c801917420e9c5cc8ba3011317a424f40198156043c0f38ba10a760f745788089045e2ccc5cc8b93076e1b34005835d00322d9206cc2d7014b02945ca40a98b564a9c36a8597124d029605280a881a72f1c5e785ab170102960528095271a0d945e840a5812a043c0f383dd178e2f3c59c806117020b4c0448b6b041e08ba04ac0d306ce029406c80030129036608781e715e22e8c2f48b3317322e4c2e183a50c1a2374473884b103a023c994876306ba2e441068b648087010c55c40d385ae0292055c2e116f502960528b948153010c55f40a586ce027e5e3869317a102761668b80812f0b4c5b54095a6ae2ae2047cb7b198a2cca045cb1b0b562bba044c3dd01b2033c098831e8107478428940438106000c021408380064d5a03fce490e8e08ea03cc157270a32da038c44f0b6d0196916805da6ae010e5c082cb172900861148049008a16da004d23304fd000e302805d0006010c00483cd07d20a1c90d8055053207f2004c05d00864d7c02e800300861814032811f03fa047408b85f919360f341f4828706ee486c2d8807900120d2c7089149203e18d431e85730dca4114315400980ba00240108003079a010c1f483770c0a07f40d88ae519360a1c38086fb069e19d4566809500e2027a03cc3cd050e400400080e1039e0d14920822680cb010c00185f900ba181464d83cd07d20a1c86d800f0e020f341bb921b0b624a2c80f8136808f16c403f404380ba000c1c2806500ba000c3028043008d01b66a69138808f0f3403681fc808717e408f8c4326b240dc04187010df6003c1f381e9037a13dc1e682870ff6) (ReplayFast.packedGroup 6 0xc8c2748bbe86470c8c2748bf4864713a45e680438b960e9c762804286432fd42198bcc826f2f445a38bf9026e1e9434340fb97c22f8c5e38be5167a2ee45ab85cf01f60ecc1de8cf7170a0b5c7628bdf17324cfc36283211752400410680af16de0d747b84321a6ce0d643098bdc85374b5c35e829b20990c6e2f492ea85330a34015429586da1182148c3d104ad09f60f98024832f216c4998196846719442db422fa70237a2115c3dd02a214ea10fc111047a4b4a06ec7ed0e86253463886d901b9006617883d5037a18ac1448ecb0031078614386288237370435e904c822b21b42ed81e103ba046c08a840b055649aa10dc7430b35079646d88dd125a3f8c62f8aed254e2c4a0d5c3eb15f5015e1a981ab00ae01cc874925082ab047c1908c428117436c1a58d49049211fa038c23d02aa4d9200cc36d0e86086c11182b5088a4932008c01103ca2f1c115801103ca2f1c11c8019253600440f28bc7045600445f2822f00e2170c2de808a80e3004411781e5178e0064088821f07460e941d08b85167a2ea406d829109de178403893d8843f006400881e5178e087c5dc823316ae022411c4233802207945e385e9046509d61738b6e84730b845c2422f802208bc5dc81e5178e2f8c1d386650bd21ac4110423383c6183207dc0fb074e3b140b58295198508be00881e5178e087c115c00315860b7c5c2421f802207945e380190ede0b9c0ca8b6e81272f4c0498b6e833f1dbc1e981bb06da04741788e4904ea1c74861823b033e47dc10f821180560a3422541e58022181431d8be50bd207941088003170a06e45f187fb27ae07a46a292d917ba2d5c39f8737009a1a542de83c90dd2055c35c936e842307cc0f2c0110c762f942f48b3d03ca000c56192ed17090796008801903da2d5c0478b3d0c762f942f483cd14c218345c288db03720ebc8778be326022ee2060c7fb2549027e2de93e881232e1456192ed167902261ec810d2396068c0ce8af1050e09f4117820f243d004604880110032181404480110122074c04f80c10422070c0f282df202d07960088019042207a404f809126b2030405d811f0b7e181416f8707176a079446e4211813e004404880c1017616fc1088233168d084604f8019002202449ac80c10176047c2df86050bd21c1c97688dd166e079645886d104720882060cacd0bd2021c55881e905c22afa04fc01100324d6408f8091000616fc3028ab716fe2e3c11085e90e0e1bbc46e930f11623f8c24385a1013e07a41758b80813f000c55b85bf0c0a0814598809f27b602e48cb4091802200641ec810d2396068c0c381e703da2bc42df8091259e16fc06082e116622dfc5c781b5074a0edc11087b50bd24a7c377860d058623744738281103a202c191802281832f4459c8b810bd2021a048d29b206a02443778bd104422ed2048c287206a39b415e86ef041a08ac9da8bb306622f0a044c5fd188611b42b18703023e4c3c0ce81a30ace156c2b084f1092a125c0158521011219cc9694089882602443558484810717f408f843b09b9004600880c116a6020c0018ab305be2d2a041c083259e0062041c011003203040448b5316c217a42df86050c1a237445888bd09ce0b845aa8b4b0b522d642be83ff010607fa044cb6101122d7a069c5ab169502265a983a70111030631d80c10022000c5a582e3156503060088b61003203040f28011169600442f4808701a507965b085e90b7e07cc59693d7070a2d645a783830c19034e0f98b2c818300640088b610bd22d7c2df860d0b5623745a581f3200a2cb2008c0c10c0a080c31d80108183004431d80190182159406941cf83ca2cc2069c5bf0bd6183446e8fe301a60b840218b8c8183004494d8018802318140e78203039e17ac2df801900222f44667938511ba239c07a8fe3103a010c1708bf9171e17445e187631766014e173820d16f1004631288db125a32b43a98fdf1a2a03d497c88e11152048c0e785eb00320a8c00882110532014c36882e113262ed40c4847709ce2f245e280c10781014e49692bd044e11dc2738423170e2e0c1ff857d00a50a669b2829905c20c1e16e8b6a85332e04138c2e716c50846473881d11ba212c46d821117022cc41d2802303c609b61ab92af16fd084666281e585c22ce2008c62511b624b46568753257a1bbc7ef8d1501ea073c00c8ecf206a0b041c5801103ca0a1c4968cad0ea64af43778fdf1a2a03d497c8187044e031c80f847f0d86084411d41e589fa287a008c62511b63f7c68a80f5003224b495e86ef05823b3c656875325f2016429c86050ffe004414882990c86089c23b84e7203e421c106826d19d9073e0e7800303ca2b34134c2e3171d07960e785eb0b7e1814306830711b5073e2f581e5199e237442581cf0bd6079466788dd109600641c286bb176607cc9eb8b4726562fb20f2c62511b624b400c83cd0fb20e4c7ef861711ba3f8c0f2826926ba09c20f2c3cd0fb20a1c2f581f3013f0c6c0f2401191b63f7c97c88dd1fc6212c33c85bf00222ce44c98bcf176a062404f401191ce207446e8fe311b600445e08b45064f0e940f1431b8b7e18342d588dd272e2d1218cc37525f90c4619c81fc860f086427842c587a6432a14cc0db20020a4437240719c9201c4216847f04960b02148c28701b60262041c0db2002))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc45be8b870dea058c79c4173a7ae040495b86c509ca05cc1668b911736404c5cb4173859a2cca026d2b7009a001433186e90d721af43fe921b079a4c047084043970a0b345cc403b807605cc5c084e9008505ce2748102824f17347db410385c2040a01dc621001600ec0fa80970ba6128438085f525b604040dd90230f9e1edc09381cb0a2a21bc0a782410b7213141604127853e16da061c7010d2e132c16040a5850e0f4c3a6403b801613a404b81fb0ba6408c362803b0f9e198c3db828707b20d1c395405380a62d941738b94812f025c5ca82eb1571025e16b806185b22afa029c2d7012d002e005805317c22fd40528b8b00c22d0c0f982e315910296061805317ea2f8400580a502e62b246948baf26d2247c0938bf703d20f945ae910f173e073e14387d882e702940f9800a814b002c0298bf517c22d0c3ef8ac9024e2fdc5ff87df0149049e06187f5001503ee12b82a68187014c3768ac917c22fd400580c3171601840f98b428187014c3768ac9001607cc02986ed1592002c0f68b5d17ea2f845a180c317ee029675780a48187014c00581b1173e0a9c10682d316e9014e005805301f6030c5c286cf03f22b0c41681728187002c07d86eb00a6188409340bb818602ec05c8b30824f1b340fb81f901de3d1c06180bb0485030e55880c3156d03ee02981f901f6049c0ccc1f116ad049e56181270fee2f948878b991d5e05ce0fb8b3c824f07dc5618b3d024e2f94757910f1731049e56181b105b22e6207dc05303f2049c07d805303f207dc0b981991666443c55841998fbe02920b9c1731666062616c8ab082e71f7c3ad8acd123e3f7c1cc863b157a36e4563413785a62ad207dc05303f203ec093c3df03e2234c3ef8ab281f70a1c1e6805301f63abc3ec891f26d2049c0fb86fd1669049e02983cd050e03ec3ec891f26d23abc0fc92fd03ee2ac459a837505d20ab207dc1f900a603ec3fb8acd0fbe07dc5a340fb83ee06c456687df168d02962f886cd07661d6c4199003123e24a405f89831fbe206c97c8d15014a3db2029c62103f22b2c5f18053171a02ec0e086eb03323d1a029c1f91596004c5f181f91596014c5fc81f103ee2d7c5a285cd01720a1c97e83cd0fb221243168bb106ea0ba45bb405383f22b2c192801385b22e82005c00b17ea2f3c27483428017002c009805317c20c84495881d05ae2e7c6ee83a7177e4ca43b182e120922ebc1068b8a80a7002c00984e900a60e9c6d3892910360b5c07d8137024e2d3455c8f9703d62cca09bc3a71b4e24a440d813715662adc66281eb156104de1d38da71252206c7cb82df166207ac5a5412781f60bac7198ab282070bac55b40fb874e369c16b82eb157203ec1cc8abc81f7247c7ef8db9158e1fcc968401380162f340098b39178e1f7c2748abe802707d4009404385c62afa009cabf0a220b645ca400b8016004c5fb8bd105d607d456640138016004c5fa81f50689004e00581c30026010c5e680fb11a62afc09f8bc7176a04dc55f910f172a1b342e584ef031222bc48f93690f822e9c39181731266216c68a8127094e0ff40818bc907fe13945e241738be6175465692bd0ea61bbc3968bc909ca00045e283ff094e128c057848727c20a740b9844f083a4b520c4c5f3176a2f1c7ef892d044e4be468a8cad086a10f40c3832f01ea1d4c5e285850b122f243c08d1925ce0ffc27f81d7041e407c65d8f7a81f7070c4698abf01f604fe1718b8081f72afc8878b951a1a0ba45b540438026002c029813f05d62af4564804303d62aca009c00b002607d45e640138016004c0fa8be08027079c1de82e1074e369c48f82d705ce24ac40e83e106ae004c0fa8b5d00862efa009c01301f64abc0fa8b5c802707d45cf400b8016004c5e88be5168e2fe403087df171e2b3416b8ba3050e0b9c3148b788027002c0098bcf17ea0bac56582e1171a06240f78b5e83130b5c5d08d0d0311004e009813f067a2f1a09fc2eb05c22adc16b82e715722ad4686812b023e2aca009c013179a2f1c59c875b00c2247c5c0813f03de2d4a09fc92d1d9e4afc5ca401380262f841708b85027e07bc5ab413f85ae2e64686827480270e9c1de86cd1b4e0b8448f892912560b5c173881b103a0f841ab80fb00262cb40e78b331a1a2cba009c5cb1066071405f801281f703ec0f7810d027e2e2a07dc1ef173d004e7ef812300264abc5a581e11691004e5a6898325f2029468a400b8026002c5f08bc703de014e1758ac28017004c0058bf717a20bac0f78acc8017014c1a2833d0d9a0ef417582e115622af455b82e700162ad4106833a80a7004c02981ef17e9014e009805303de2d0a029c05303de2efa029c0fb0eb624ac40e805300c2008c0f78b8b041a4122029c05301f707bc5e640538ec607bc5d7401381f6014c009834117a20bac566434186820d165e7834385d62b2a1a0c341157a1f7c59b434180860cf655f87df1671004e009805286632fc4191cbf919ee2f0209bccf700862f2a029cb5316c22cb45af86cd077a01840058b4b05ce43b41068b48802704dc0098b37176a2f040308b7f05ce08345b4401380a62fe45e78b450026030c5c6820d03130b9c5bb405383122f441708053171d062609185f10d9a010c4c98b390eb60ecc419891f200602fc7ef92f91a2a06240034137826e) (ReplayFast.packedGroup 6 0x8bc04292e3005e061c0c78bd1057e2ed212ac061007e014400c860504aa07fa135cb531b722ed212ac605045e094c16b85e10a7218140428bc90b7a059c27a938311ba0c5455f88bd178e13340ac84e70a260ffc5e2425385ae2d4a0d5c2e1170d06265c081b9179d01365a3804d166d05f65dc8cf717c903ae2de857701d505ae5dd8cf717d9049e6678bdc81d74b8c0c78bb505c22dfa030c08900a100fe0288061007e03ac093869301562fca093c13509c62f7a075c051007e02e61668b8880df126c075884b1fc60bf46628cc315e900fe0378343007d01ee18d81c4807f01840288019024e181464d863b002216ec01f807b0bee17042de910f1a1d01ee1488010807f181464d8011024e16ec01f807b05c900fe31d860503fa049c00885df1936000c1e285eb27064b9430592e311b6061c4968001007e02e455b8acd05060ec40b581aa824f0304008407b8bd601ec755406f80c2014400c81270c7600440608b5f03e60ddc5b083eb12623f8c01c8b4b00de2cb2093c2d91565032e1d980ca81fb138c32f408b8d9e0ec404540bf8b860f142f592e325ca182c02c80fd11ba3f8c466817c80c30144030834305ae2f2a00ac3a50b860eec2f58ccf11b6237447393851fbe212c40e82e70c2236e409383e100b2062c1b180a1017e0052029c295001901465c8805300322d34028801117322e742f58377199e236c7ef8db917260f2c1788f5301562e8a028c0c1169a0ddc0558ba309c62e842e085eb0312000c9f2860d00da014446d40ab87a20c3a028c3cb00a1014e5ca80ab041a014a0c4cb7b03722e8206ec5c10b7a335205cc0f507960bc40a1835304d60ba43ba855d2412439c360825280c3197c00cc0dd00c200640f68b94803301845c8818900c20c841a3801115722e8c5cc801917421f7c8154019973a179c55c833907f64f5c59986c504ea02e412a83411266006413d434781822e8455c8ba30b8217a40f48b331b2e18345bd88db11ba04d4496829504f50d1660a8c090652304a060c5dd01810c86190818886832ae459992f116f5062603080dd172901860c481ed00c203745d3418980c20b6455d406784fe019c004409d91ba059a030c18901ba0274030420b88be494204ec1ed03ce2ce404e820b179e0ecc1a18bcb0bce127c1a0434389c6004204ec1ed01390d062718bc6867b1704387860d0d8a23743f08edc8677137c5ec4333893e2e12197c8ab198602bc199406183120c8403043259b2e2e1a01bc03716610c861ee830f86ee1fd41f442ad859a2ada030c0dd00c1062606e82ad031207b40f38b3883130ab406e806103d20622185c577167d0c262de836485fb2b5401c8ace85d316d470c42ad855a037415a81ed0bd20fac49988b709c6333c5e342d398be2ed2160c03917010ad60f68bd0855b0a2c14fc2d915990a4626f93a88517170c1b242898aee2fb2128c3f10bce4e9410bd2f11595037606e82d71721037616b821704a203740f38b3281bb00441d28b99173a179c1448ba307ba021c24f8b7b01ba2e82144cb9d0bce0e942e183bd010e127c9f48b7b17420064036427b98be2e4a13acb9b0aee2e7212bccc5171105c63a484fb02e21e2c8d1425189c6085a126c1852541091e3ab8c5f118a1532121c75727d108f62f383f0846b2ca462f8b10842f0f7c04b420b87ba0372104c57d09be2e0a0fdc749243107e62ee92a483ef0b5456641f595760b7c5be41938482044421682c082631fb43db83dd0c0627e40c986d90516475c09882a083e312342e2401b803608ea0f7c5fd07ad04861b6874305e20ad409041eb8c7a1bfc3ae41e189c600120edc6dd08c900862f092ab0041075e1c982f50afd0056838801483671f1c8f14023836e0e941de87b50046221c03185f1074a17341de80231ee201e413d8885017e05147ef800703b5065e3f6819682671fb409941998fda0c2a0cbc3db0e8a167496387e70df2064a0bfc28707b61744098810b0366400404c85e508fe10ac12486b682d321546dc410985120422099cc71113a05a439e838b02fe424409987cc82ff167c36c847f0f92064c39041738412082c43d412b965a063c59b410187660ec459840fb875a0ecc59a408b8dea085a044c2d7013901b65c987571739006e1e9823d06e60ad4688400b876612ea002c00b000a006c3fd806d173e0f3407d406d8ff61bb456481ed0ff62d741538339059a2e2c9af823505222efc5f78bf7009b36e437a819680770a1c05283490492091c1aa847f2001006e0028bcd00360bac564401b800a002c00d803b037a2f3408782e705ae2dd45cf812b07b20a1c621808900870544315403b979a07fc2f084cd02b20b9c16b8b75173e05341068bbf175e0e841ac876305da0c24443401b800a2f341708b8a800b002c01d81f70086006c12881f902024f5c0028b9917ca2cf45618ba917ba4cac4248fdf1c120662002d3d703ee04040fc80430036001439192b70d8a013427282d916662e5c5c88b9b01720ffc7f38622809b2ac455d825f158a173427292571582213c42683ff116a22fc25185990a2d006e00292b70cc61ff42e987b703f20f3414392fd00da18ac1a381f7061e11fc216834b0116090417e801b19c60932021d2b7000a198c37486b9009a07dc021810127ae05fc12881f901de02ec0b98b7b171e)) (q (ReplayFast.packedGroup 6 0xd5c17f803f0c0a310c158921f040a15546fe828701da036408c80c30206021208cc5750f46183c0948d4503c903661bb850d06da0d5c3ce81ab018501de17f803f023e002400882ff007e181406c81bd1886046403b83f505e211142808f6101dd01de62182b107b2487c0a88077050e088410291e304a20c740e693d90e6904663a3873b085a40dc11240d98012004417f803f011b0f640de8c430aaa0fd4178822300c31d0c0308fc10861010639d823880130bfc01f800903620bfc01f860507b2002402080d909c6023206cc2f107b206f428190c3086102361b681a280830bfc01f80d91d2202341bc8119225602341bc80d905fe00fc0208119850e0152020c009011a0bfc01f80d900820c5c74883790c0a089402687a709be163a089c25b22dd0366302808d06ee0c42047c605010a4e940d58b410bde0362046c1d7041a075c00481f905fe00fc302820b0082177c748808f011a1ab435186a90b1e107c3d5877d05ea18749b9831c811b075c17f803f04163a44047840f080e49dc233823f0012010430287b10b1e023413f408f85fe00fc0eb820b0082177c1ec81bd0e8e1cec04786a3000208ec1fc84910c021932047c73b0e8e002417f803f03ae0c64105804103ce00940d58e9107b206f412081130232077422f845900020e7c1fc808f05720adc26c8291053106ae30280850aee06aa14ccfc70e163f32148c78308de1a62120c73b05fe00fc020800904821ebc3be902f248d090630282ff007e01042c783d9001207e439d8747037a000418983f909020a42105c2ff007e00240eb83190c0a0c4209cd3d1276a04e20ebc2ff007e0f640de81d704160a1c2258e268417075c74882ff007e010400483d90416090412887a90442487a128c04d1c860e4c17a902f0585082e0898119089e082a120c747044908861c9822083af138c0eb42218cc2390a0ebc2ff007e0f64004860503470fa4102419d84a22d12055c7470e761dfc05540cd84464c12004c4e3001101fe2aa8224805b4eb459d8bc5005a2f6a004c2ff007e1814004807f23a60afc10281dd1d221cba03fc07f03d2140c3a187fe80ff0db417881bd07b20814861843104e6088c97f4067a2621a62019cb7f18be2e3a018c2d317a1002617f803f25320bfc01f83d90c0a002429c80310b1e019c0f485df1d221ffc3a193d908f61b74019927703ae0334112837908ce103c1638e2303961bbc0ce807f1dc906765668ac5157a16f411040cd8aee15ec5ea40c39dca2afc5668ab7158a2af41d182a480ff43fc621403185fe00fc302806703d2177c74887ff0e864f6423d86dd006200ce08981190066119a018c60503d21ffc2ef93d90dba11ec74882ff007e49dc018406780120bfc01f8605040a0e141bb80c1009e183c46e8067023e14e41ec81511885019e0338ab119422b2a033c2fd10964bcc6508b8c809f14e42bb93a5167e0c9456240458c1e033446e4031806200ce1bc822480631d0c2338225047e02349a4400985fe00fc08f84df00121e2417f803f0c620104302820501820ddc09a83d92396068c0ce803105fe00fc1ec8215009e152a004c2ff007e047c30282ff007e18c4020820501820ddc724813507b2472c0d1819d00ce00c400487ad0d461aa41a3400981820ddc3c98061001209047e0807e806339b414c8343051e0184022807f00624b74061803280cf18c417f803f07b2472c0ce81a30c0a010410283770f2a1e7c1a18067048218c417f803f07b2392410a83478476013e0278fc0868739b414c8393044508e618983f88337066c11c4299853239b214ac3d902a2428414a41e5958607945664341965e2dbc6628b62852f0ebc2e181c484730dac64b421384722f1a0d0c6eb1e863f2c14b8340833728840d0819b051a084c015434183822e12188c4e304090336066831105fb00dc5a240cd9fc6212c9ea80cd05f90c4646e884b11b624b42e180b71156328c62f8cb085370a6c33e42b18ac6411c969422b87260bc4115429587b206f486182b106390a4612086a504fd01de03b83d903d207662aa930502a30e4c0a840cd91564f2457a40ab885637b2047c11902260f640de827f056e084c22a4061809e1b9a020c3d900823a442039277063d013631c86350ef900fe00c8051007e018405583770bce0a44091808f009a0f2c17881f3064203342828311078a07642d340cd864214e4066834106860034017829506150d0e4d98b47051202fa1a0cbf9274a00ba066c5e716be2d845968b59019a41d2172c5e717ca0a2446a8b8e809b179c0f9832106220c8c172804d0af60ecc19c84ed093e05f219ccbdb19ee2eda188c3210f21023e06083390ff64f5c047935f05d2059c2bb88db05ca24b483a8b60852302ac1bb85e70c0a0c441a3829107960bc41a088db02ce0d0c0c183210c190a461a385e705220c8c7ef85c1209d0d1e5af81c916c1076646d88dd1fbe3d4c42581d91b9626cc5a38bf9031a062c23a4343958a443c5f643419fbe3d4c7468acc864317042e18b4485d305ac5ac42e5878a179c30592e311b6063c496907517850a466dc851b157909ee3dc85ff233909d60c7812484ab2ed467b8bd080c300fc028801900c2095416b85e716a6264c5e7806b157e09d459c80bf076615ec24f8bc509da2f1a13acb53179e17041e285390c0a) (q (ReplayFast.packedGroup 6 0x30e0dc8b8e81831704050933d01570ba49ce861e814317ac0c781b916fd015e13e82ff007e0f3402988db0c1e4e942bd8da317b1014e1bb8fdf1b722f0417893411ea62fe2020c02d006a3a4400d82ff007e18ec8f2819f273a014c2e085eb0082183446e8fe3007208245c340418b82177c30792e511b6237407a8fe324ee00e45c7848f0bf2089c21e804080a7177c5f58bf90b7a0f246c081570dde03d424785f925aa49dc020c00104c100d600480c30036002417f803f16be2d2c0dc933d08f900b6004860503fe0bfc01f800900f6006c01693c7006a00340688b8e801b0104080800d17122cc467b805316fd003617f803f079a00e4367891f1fc607547ef892d001a4be4656854121de2ef2020c2ff007e002403d837700362fc45a28b8d06460bc4964800d0082212c14b805702b21b7a01ad3c716be06e45a5402d80360bfc01f800900f60c8405585eb01822e3c5988b8d12fa0f241d9802d0636056426f81c703f62e0c01a8b87019615f40ae81570e1e36049ef92f901421b2c35986f30e4a016429140c1801202ac2f580c101a306e45fc40c18bd606e419085eb168a03042ba84df17b215f429a8bea818317ac271821681572d7c5a5832916c101ee1e6830e805b17041d9807a80370bfc01f8009015600b40609211003600449e380d10185006e3a193b703760f4c17890c30cce006a068c011015a033466788db125a0b840198b88819b00440be8bde818701fc5a940c185fe00fc00480ab2405006e08e836d05e21d0c00d8e4281570ddc896402d8e86002417f803f0c0a0bbc06085dd005a19c436b8121015605dc06180cd01a202b41dd8bf301d62fb2068c0d1171233dc5bf40d185c202b2066c605001206440b68e9105fe00fc724823b091e107421d85f9085a1372061c00916a60bac2718ab2815b09545e540ab81820024901408f846e2d5a046c01116b62f7c5c485ad17e101fe1708b4a80ef00445ef8257168101ce5ab8b2d198a2d2a02bc3d306d20fa2027c28d020e124c06880ac80830bc402b402d8c6a18dc0ed402980020b12004c00905fe00fc0de8028803f170c2df8b3c801301cc17f803f003e00440868009045614ec0d8856325a623fc36f400980e6007c0f681e7009e179c020836d06f20024332802c801301cc00882ff007e310c020836d0aaa00241bc92b925ad010617f803f1886002400f81e700e600440f6810d0e920f640de8605008201dc0cd815100fe1ffc2598f8517060b845e2407f8f6e01fa03bc74907b201dc3ff87b10f56088482382bc80ef1edc03b404185fe00fc6218073003e07b400481e7009e179c008810d0e920f640de8575000201040cd815100fe199430588db125a00cc170803080ff0a6c1cf4041801200042ba82ff007e310c039801f03da079c02785e70022043430280770ffe1994375860b11ba212c7f18341008207047cc826502823cba03bc3d90b264b5c0d9811b02a101ce271801e80df4c7446e401f80120bfc01f860500e6007c00886650dd60fc42f3860d11b6237449688b100ee03bc048806f017607042808f47094e081427887f507fa16340bc82e30a0e00ca03bc01f00e600441f885e703d2040c0c4401f80e606f400485bb05fe00fc621811f2532175c3a483d90c0a007c0f481831b463a443ff815100021ce48718635082a0854330910b251603a40d4811316d9007e24781bd0b761804621811f0bae1d241ec820506ee0fa403f807723d206bc0a884dd003e0c740008231093901fe179817080ef0f640de82f124c609cc111821080e7002417f803f0c0a4f5c62186011cea081421f8527043608ca030c5d9037a07ba027c011179601361708b88808b013c5c7402d8c1a236c46e892d109600cc06c834080130bfc01f81bd001200a614383f5041a487a004c2ff007e0114086800900220f640de8605005a00a415e869103ce310c30086fb00e601341bc819b0aaa06bc14a8153042a178c21687bb034d013662183d9057a487c94582f108620332020cb8517c6233459e402d85fe00fc022810d001200441ec81bd07260e6c0f38c43005a0de40cd866f0aaa428410a831d00821cec0c9402d808a07b417f803f1886079c1c9810d0012004430282b100c203341b6855500fe18d4026928b24f244ac95c802d0ffe10bc3d3402d85fe00fc35a8c4303ce0d5c08682b1274207b44a687a302821bbc27384c9027200b2030c2ff007e01140868c43056207b40f3828d001200441ec86050e461d0c03087ff03b215541ab879d01e2023c0d0404f97ca16ac5fc404580ee083430282ff007e0024008807706f2047c0468c4307b2013c81e82c3057a288411f8dfd02a206bc0a58215058e10b41f887bb0bce0114076404f8c0a0bfc01f8009002201dc1bc811f011a310c1c9828d088a013c18e8201029600ac278823f2691013e00480110e8608f417f803f051e002439187470e861cec218866507ee183446d88dd125a3f8c02780ab03d5013e004801107e2199401980c3279a07a40ce4045801201dc00882ff007e06f418c81e90ff6050c3188091009e02ec02240ed88a6081206cc5e70c1a236c49682db0061030e008850d0bce199430688dd1fc64f3456582df179d01de004801100ee0db417f803f018643ac62140c385fe00fc08f8009002201dc1bb850d06da) (ReplayFast.packedGroup 6 0x55c6c093e911b6237401688e08047044401180710281008e00f8cf7074216fc1e482a30bd6048c149826f166e26340114059820a007c065813900b20b5c5cc4059803e16fc05e85bf021e007c2f5812300a2260c1d08ccf05c2055c6c093e911b623744708709005b1bc4379870b1fbe028c308805901a1008e667802302ae36049f488db11ba238438587090de21bcc7ef80590c21007e0088009003e02245ab8b5b169e179c02f847316be01cc5b081f3032e00b2039c08916ae00445ad85e7199e237442588db125a00245a7847316be007c02f8c5f16a209bc0f9807280bf007c0f98089169a00445ad85e716ae00245a7801f165a1a4c667847316c223745af884b2656017c5ac408983da007a03fc12717c9013600880cf0235007e0048011003e01345ab8b5b16a62d3c2f38089169a11cc6678b5f11ce20743b18b51029a01fa044c253009b079c00f4043821e2fca013cbc901a62f3a00fc60503fe007c0048011037a02241ec810d009a2e9c59a8ba9175a0e9417085e716fa127c0138bb10dde010c9da853b1765013608683d9002201345e3811d1672179c2398ccf010e2f3c46d8b810ba2044c49681510a7600c2026c0110172013405c815d042605042f38ccf010e2374473884b103a1d8c5bf82e7043e0d020aec0b90282043410980718bce333c46d88dd125a212c6628b8f006601c4138414185c22cc205cce330171033e2398bf08173009c377801f002202e49da8bf2817302e401386ef003e179c0678141276a049e2398bf8819f0f6408681bd0022010c62140b9804e1bbc08683d9037a007c0088b3d1682179c2398b45276a010c29d8b468113049c067808917020b345ca4089819e004405c8153019e179c04481319732021c5bd40cf8012033c0ae8bc7023a179c2398131179d0576008815d02c70b5c5ce415d8bce052c004813082a70b5c599414b85ae05165cc84731741033e082810f019e04e65e386931729043e0088b9d0d26046a067c1050286007c067410582522e8a067c5e7019e043c1d081b50022183446d88dd11ce24b4425881d038a02041af8301043a041409c83d5041e11420a1cb3d16661a4c5a3414197ca195c5f14139973a2e545d1807b172502e605c8b9c82530b5c5e84043850e17440214127807e00645a74125875623746eb88e6820b0f1c3da82a880b31ed402c81b70a86062c3aa887d0916041441a82850a5612c4405840506061962090c3a70b8217ac1c088a0801b15dc006411d80222f2a01dc1bb0075046e0088bde81071c0404140578bae015a065c3bb019504669dd8004814b06fc0524113837a153a084c665000900fe17f803e819f033c084410b877e081a083c6a70301040697590f881d3183446e884b1fc60cbc00540ad807203a405640fd8fea12d2078cad925da2ff2077cfdf25f2108c2a3822707e101be1d5806e80fb15f403e40ed8432247a037c5bd02c601ba075c6f103e101f603e869d08b903a6051891e80df17ac037860a81bf0f249728541140503462f480d081b315ec47088a911b623042a48ec108b5034e12c816681a30ef41ce40cb87920f1466540a19262215c46e80a10c15030617683891b7102f69c282af276902b62f585c30c1600bc003c8db1fbe4be446e884b0b860ebc14b93c9017a05147ef81b70f6a0f240b9800681473f7c49680a18f324be200ac35900290236398860c80f7317c428876280f3236c46e892d1fc600cc62f80391781015e0df84fb04f501560c7824680a710b420e82c280371a843d64007a5f2001c68a4015831e01e2006c5bd02ce13d48e74009801a0bfc01f80630012181400a826303fe0f4c14381bb04f1005600682ff007e018c94d801500f60034004801b00224f1c1068057019a02b4198804f874e127a00dc605002a01ec3ff800d05fe00fc031828701be013c10682a101321b6c00d8db30bbe389c276805510de113c30a810b0b1e39242a580530831006e302807b0035015e5a982e71691005600682ff007e018c143863300f600243028197002a036c117820d0b6e4eec0ac808d05d215dc0b384f511b623747ef88bd04d6144c02b80cd07fe139c19c408d80222f2c1738b72802b004400f808d01420334056827500290286046801f16c22d4c5a883bd0485023600893c716b62f7c5e58bbd17e62d041938cce80f7003417f8385007d018e006800905fe00fc30283850405015e5b0869f16a100564c68015166d014e3d4824b0a7d01165dc8b37198a2dfa020cb5b0af62d52014c1b70c16236c7ef88dd079249cc5158d1525f2018c35986790eaa150c2bc92150146123200dc00903fd0036004801b0052003401a808d0bce06241d382e1066500d65c682e1179d003617f803f267a006c0148009011a179c01a8041001a19940298183014204940224053803600a4004808d0bce00d402082ff007e0f341bb82e519ee01141788f5311b6059c09340458bce05f42d58b7e8083179c17f803f079a2f8c029809a806b2d5c0698b5e801b0024014801b05fe00fc03d8011278e00b40068044805b2d5c5968087169500a600480fd003600b401a804100ae170413e8e9100120bfc01f8029014203046d1933d273a0ce42bd92e280530bfc01f83cd06ee17ac0dd800905e24d04861843104e600a41f7828d0ea6119c951818721ee)))) (q (q (ReplayFast.packedGroup 6 0x5c5d3401f800e005c00c8062802f0164003801f0206005a01ec5e701a606e45c3401f802e0bac00f803d026a179c031847300ae2b0a01ec063026a179c00f80d300ca005c17f82d7007a2e6a032c47317b9007e00b82eb00c603cc5654017800e005c0018013259e019200bc063002e004c28685e701e601cc02b801f03722e0202bc1852532180c0dd813b00ae123c2ed83dd01ce045443684bf05760b3c21286e10db6106403a833f096e019a01ec3dd0f72389c143824f0a29005e00980630c0a021428680f300e2179c17f8073002e007c06981b9194d007e00980f3179d005e2ef81bb04f6389c0738017029e0b3c959803d1bda137c268801e80e72f1c2398bce80e32c6c0698b1880df212c04e406980d22ce43118bc680d314f458c40638026197a02cc00700264e3a02ac00917622df46cb81e9166900fe0048bb116fa1a0c5a74013a67a004a016c2e317190056143900122721f42009c0130fe20f441c3873f1919004e01f81ed007e07a4016800307e2179c01f801905fe180c1e8832100aa1fd484a8c9501921d4c00980fb070e192c306847301a6228446e86c50d8e212c00a8b33028a2e6c0e3848f082a175c8bc401585fe03ec2f3860d01a6236c46e887100b22cbc00a8b3680b33f8c3e187270e46212c93e9257038e05640b0815b060a02bc058810b177209345dd40559572325409b403f805a01540f9800307e2179c01f8b4d1742170430688db0fea3f7c6dc8eb9172500fe016805503e6000c1f885e7037600fc3dc805900c601ac5a780d308e60eb45ac8b571142176c71380e70d8a17fc247849c80c707cc00183f10bce2aec0698473192a2b14561848f0bb621b4073860680b300b402a81f300060fc45af8acb1d1a17dc7ef810911b614bc19d402d805a07a4016805900c62ccc5bd8d9703da2ae2031c02d03da00b400c80590c0606f43dc82cd16622adc9b387df170e2e140c285bb018a0fc42f3833c80b300b45c682e303da2b2a016c7f51d7218ec004806300aa00b45be8bb1169e2eb402c8ba4805b06b40168b5f16962d6c1d686cf0bce2282016c02d0d0601ac0f98ab680c72d345d08b93173a2dec02cc169007100b61e28b8d17e22f0414183a9031e37ec0164055800e47fa027c063157501162f3812c808743cc7d981d0806b02dc9958cae805f06f42eb80690cee13dc2c38397088e133a016c1b70181007e2c78ee4802b0d6c116400789c6004400f85eb000e00b400a802f015200bc0118015006a4cf45cc40358046005401780091752001c5f187f501a62f744ce801f024602fc2ba85ff1d7203f40648bb906ae0cd2017c009000e005400f85eb005e2ec424f81f301f500be0118007002a007c2f587f508e617ac6678eb911b60d845e04023803e008c00385eb002200b6004804d1759008e00480070212005400f85eb00460f340168ba9176609d46678ba511b60dc4998402d800e007c2f5807f002a008c0f98015000e007c091802d17c62cf40568eaf170900b62f582fb08e62d140438b8c804700240118ba917661a4c0284023800e007c2f5807f002a007c00385eb028a008c0f981428047007c003810902461a4c4ce8be30dea4afc0458d3d1262063419680de800f005400f85eb0022001c0f980090c92008c08d8bad16822f9c1c18cce8047001c00a8649001207cc00f8043004617ac0998ccf11b623747ef884b1b720112003c015003e17ac0088123005a0a8c9eb930103e60464066802f17e62d04667800708c500be00481d3015605ac13a812b0aee01bc5d2402d802a007c01a93d70232010c0b5802d04ea15dc0178bc280874c0400a40358022010a016cba3172601545cd402397522ee459e914117b9005600a801f03a604745e385eb199e236c7ef826b00122e9c2398bcf0812008a00ac009003e17ac01a80151752013c5d84015806a00b400f80230bd60e84026801500b237745dc4059803e17ac1d08035009a005402c8473178101660168ddd004500d6016801f077600242f58011006a2ea45d685bf199e0b840ab88db16fa03d47ef85d11b722e9201ac02d003e008c2f58011074200d45ef8015177205fc1094035803e17ac667813d0b7e007c011802d07420eec2f581570c1a03d446d88e71fbe20743089309030e0d5c1af803505c2065c5bf403582fe325c1708b62805b0164016801f0bd6052a016c01102c60024011801f006a00b42f583a1002a01c40cc815280e317ac09882c908122dfa02cc2d700a100d60998023803e17ac008800900b2008c5f28bf317a22ecc2df83bb074200545e1847305c2055c5fc8277171d008e02c801f0bd60f240118bc7023a16fc67b8bb5199e4fa446d87531d9e06541838b8080470164004801f0bd600440118109006a2ea45ef80cd0742017c44288db2612182c1af857b012500d60118009003e00d40908bb0806b008c02c801f0bd601340398071024200d2039c121064501c600f85eb1d9e026a02fc0a3255e0d5c0684023803e016401180cd04de084a011c01f00b200240088023175a33dc5d2826f005b0b845be4023803e17ac00883a10046333c17088db03c62e247678bbc80470e842df801f004600b402f85bf003e17ac827405f99ee028c06882e104d900b600f83a119ee16fc1e482a30bd6048c14980db029a40044c686c5199e) (q (ReplayFast.packedGroup 6 0xec1ec81e9174e2ed45c083c3075200c40128061179216f49f48d810ea61bbc247811f1886020c904905f022d00c60048ba7176a0bb41e187b70f6a004c0188757126224cc9f488b70b2a16f4297860f10162f245e2857505021d0420880388077011400d8021004e17a40048123001a00ec9eb87fb2436110c0288ba5169e2eac67b85bd00d60092028cd450e46006c0068123025e126c013805f004a01d40288b4a80eb006c006812f004e0b8c2f48b870b7a01ae21d822880bf017c5a88b5907861d5c04f405f8bd21ed400981b7079233dc0b5898d0b7a13d4059857702ae360490a816502be03e407b80ea80b743bc827405783d22d3a028c2dd1691008600d812300220094013804500a207a4009803100422f1a028c01b02460044012802700a21fec6a2800d079a17849ae92fd00b621ba028cb5319ee2ed2022c01b008a01440f4813e80a31bdc0064045a60200ee837801a807345549f340278026009c5b0845705d6006a013c5eb0072004c5fc80c3002600245d9803917f20eb4013800d050e371436281468073006c009800d004e04bc13440278bd6004c0048bb317ca049c009801b024600440128be50b7e17ac30688db1fbe36e45e1800d04d2074c091860504060f4c0dd82870bca02943db803b061a0d2c216841d01c20262010d08b0e0d007e0048027174d006e00381bb0036007c563801103d22acc0108acb0b76004c566804f158a143c2e380ed2751008600d801f026a2adc00687fb24360b7455a401f8036011400f8ab70036004c5668021158a4f5c56585c100a23f8c01c4021809e007c00480d300422b2a00fc01b003e01160f48ab2803f006c00f8ac527ae2b2c2e0800d050e0f340098acd0bd2109a00fc01b001a0a1c1e68013159a059c46d81e90fb22aca00dcabf00ae2afc0228abf003e2b140098acd009e01ec55e801b1596017c08a8ab280bf004c566804f00f62af42e083a1001a343455a835f00be2214040401b957e006c02bc1350089006e0098acd157e013c03d8abd003601161708ab6803f004c566804f00f62af41de83a1001a16f42bb80d104ba49cc1ab835f0ea61bbc3888ab480372afc0098acd001a04bc56185bf276a0b9c3778d07156900662c6801a801b015c2f487b5001a18040228019037a01ac03f81ed00ea021c09a8085003e260c599849b036a170c1d5860d11b62374496884b1fc6317c3169257172602d4058815b0a3a137c5d08001172e1c3c3e18371018a15ec36586c70e461c9c279832f242a0ff4256848d0a6e036421485c4810f2dec9768b32810b01ac022800d00322ccc0378b9a80eb00340f6807480ff011403f82eb172901fe0038075808a2ae2035c00d03d200340f3809680af011402b4067a5da2e32022c06b00ce011403a93d706420d9203ac28b06122cfa038cb4526562faa035c0670c0a41440354067801a07a403a800d00e2048c02281bd00ce00942dd82d506122f22033c07500e2011416a84df07d62f14033893280eb01c402282d5027101c600681e900d7001c16b8abe808b004c022829f00260ad4006404580e2004c006801900ea01ac5a3936717da175c2e083b9024a01fc022860c80ff003400c83ad05fe004c27b80ff0b0e221c43987a507c1008e00980230f7e00441f885e70b82340c2578101184501d6009807117f20034094801308922e3c16581ed159901c6035800d00da0062037c06f265501b60368013004600445a38be5159a0114046406d8026170c2df8c1e80d7003400981e703ee070c0e98013202d0036003800c80cf22dc297406396b2034c5a740518bd60282020c0130b8616f4611401f80a22e643998b32801b01ac2f48041026a003400f806301e230ca031c3650b862cb200fc04100ce018c00f4041803e00340358b4d0a720fac49988b70c1e137c020406b801a0162033c00d00b22d341b285bd16b101660098b60803f004c0068b61169a1a4c5ab400d80ce016400f800d00d604d403683f100e217ac00980750dc60d12038c5eb002601d41a285eb079203742ef81bb0c1a236c6c086ef02ae03d424785f90432089c96a80010292154c14e84bd03a24614772406d8c0a07f4036806b00c60032036c00d00d6019c02c806d079217ac302860d27d2055c6c088db0ea61bbc03881fc80eb4bb45bd40719fbe4be40c380f50c0a009410180c7088501ae03387b500b20144006849b0bd601ac5d085c1075a051c30680298d96236c051802880d7191c033801f00b201440358b9b01a62e82035c06b00db16f45cd406b8a720f249f482eb00da4c045ca406780ae016600f910f003e17dc03585bd00b101960098b4680c706ec2dd802480b3004c30280590c8a2fe202cc01317d9007e55c8017001a007c0e48aca803f0d949ea83150559005e0098acc801b17ac0088017003e014400687b30f7e17041d683f10c1a236c46e8fe30f861f143948059014611cc014405980a2004c2398cd2801b015c5cc805100221ccc00680251821003638388db1fbe4be41e485bf02ae03dc07c8d8127d219e402887330f6a17ac0db80130eaa028c0c58543242a12245d0898302860bac2f081390ff64f5c3e78b9b0e460254006405780262e8a00fd10f0c4e004c5f240179572004c56686931585004e004800700ae005c0fa801f0026181471b40578026) (ReplayFast.packedGroup 6 0x8400a8d97170500562eb85c3002900a62e185e900560032011c0270016004400b801b001e4d9c2f48023026a06e455b40238b8615d429c937f00462b12007c5e91596003c09a8066801f2b2c29c857b274a2f642e185e90032003430292ed05d62e345e7860d14c2236c46e8b5f125a212c0de8c5f24ae2f040ac804106e24d7c6cd800f0efe0152013c0170bd200440218039004e04d400c81b91661009e1d685c10bd200640dc82eb11422cc43068b3911b6013401e401b802e004400d80290e66009c08485e900320034048802b8ae21832014c011002e006c01385e908e62b0a013cbe30e662b2a00dc5e900322d142398b3c802f0044005801b005a011400b8027026a004c6cb8b8e804f170c2ba80130bce15ec1448bdb0047175c00ac41101d100460038011001600343fd93d72436005401181351fa1008e2f3857700462b143998bdd0ee600862bb8b8725da2b1200ac01127ae002c00c830b026a00ec5584011800e00d2005c007004200fc00a800b0bd200442e1860b11b62374496884b0052014401583f1004e175c07f402b8026317c01992f3157900a62f485c30c16236c4968acb17824bc462f81351719004600585e9004200fc00c80430b820eb430588dd10963f8c3e1872300220fc401384f70bae161c8e893e7009605ec0df85ba802300fc00a800b008617042f4860b11b624b400c80288017008401f8019005a170c022805100620fc400884f70b0e175c00588dd0c1617ac0178058802b00fc0108019006a00dc2e183ab00a617a430588dd10963f8c3169257015e056400a805103aa3fa405d86c50e46015c978802b1709015e7f18fe90e46212c2e1862d003202ec92b8159015e2b0c015cd21254100562e185e90c162374425862d015e0dc400683d300321814565873325e22f8c5c6802b050e0054370863f0eda09242bf805588f20d42029c021007e00dc2e1804500a200c41f8801109ee161c2eb8873001642c402c4051801a04d42b88b00808b004c5fc4037806a01141d6802d03aa013400c8036809b1b1400c800d0c0a00ac3668b3c808b00fc021c01916890106143834904921064015c001005500fe01093d7006900c600985e7159a4bc45c7402b805607f2010c0190042308400680310bd2182c46e884b007e0eac3169257265602bc038825f03aa367c3629001170d00fe00c8021006200fc59f402b837a0f4c1439001073e039406b82f7080e0b44015403f803230842f4860b11ba212c28780708063008401680230062214c49580130f422fe201ec92d0053317c59b4021805217a4010803d026a00642e1860b11ba212c92b932b04be4bc45c3403980322ac2010c039005217a4010803d00de2b145e492f108922e1a01ec0350042112400c8ab1003200ee1718b3080730f7c01a40238026008a014c267005100d600c938e805300a40168031826a00640208013006a2b32016c01900c900a600c8013168e008e0378bec8043006400893a100420fc42f3860b11ba212c011801107e2006403880d3167e2b143998bdc80470064009855701a6008a010c0192742006c2f4860b11b62374496884b00420e841de825d01a249cc3a9835706be1bbc0138c5f0032004c01482eb046a01bc5684029801a1c441758ab4804300649d0801b0bd2182c46e884b0042009e00c813500ed008600c93a1003617a430588db125a317c0108b37157a1ccc5dc402180364c04010402582aa044a010c019274217a430588dd109601a200dc06d0033006c1758021004e17a400d802d031200e401680190042009c2f4801b0246004c01285c1037218345bf88dd00f20f0c7f183f127d2171c3a9872d170d009601380210032006c012800d0bd200b40c483cd024606ec5c68bc1075200a41f881e916be16ec9d1805a8053009c00c80210bd200b40c48013005100962f48025009900b600c8021004e002400d8123026a00b45d88ba50b820f0c121402d8036048c09a8021004e17a4006802501ce00b41d68901114100b600d8123026a00840098bcf00530c8c12240258bd2042430688db125a317c5e084731771006600d81230032009408140198042009c2f4801b004a062401c801b004e17a4010802503120064091802d03d200a43c783f08053126c01385e90f6a00c42e083ad037222843068029169500c60108b5f0bbe009c004800d2592010a016c0270bd20084012818900324e8c30688dd1fc607a401681b90b8e2e1a016c0270bd200849d1860d11c222a446d892d0036048c0068beb16be4b246568b7709be03bc03e8bd8804b0064006801f87a606ec14385e51c4e039c04c80010092093c029401980360bac0108109004e17a430688dd1fc600b400c82c1179d00661b8802d003e008408480270bd2006c30688dd1fc6009437581090bd2048c30688db125a00341e98605195a19fc7a9875304920be47e084f1088e0062016c0210212009c004800d005a2e9c5308056805b003414380210212009c2f4860d11b60f4c03987d903d22d7c2398b56804b07a4047401f8042006c0918011004a00b4175801e805b008408480270bd2006c091860d11b60044012800d07a600c4016803980aa00fa016c03d005900c60108027001a0a1c0f487d90012018c5af402180360bac006801b0246008409785e10f6e009c00481bb008a))) (q (ReplayFast.packedGroup 5 0x4a003c0250006048c0e18007221e008c75780208007006401383df00061ffc3ea803880070f7c091801d04090006017801500220004009800319ee0092001c02f00220054000801318be24c47f1884b000a00d4224800d03d207b40078cc30d8a003c1d985cf038e02bc800801e800300bc0008009004a000c621801f80760082004c1d3006a00bc0028011000600240fe910f003e0082003c031001100060178001000e1fec0144001801a00cc0de800303d20024015803100460b64010828702aa00042204033800a00cc27181ad000a00240fe801f05b20082019c033004500ee16c8008807300bc008c011007600e40118003267a002416f80188077004401d803d00121034013403da53600e201dc011006a38cc01780398006008400480270fea0b5c00c4035806a00bc0114035805e00ce00182e30011004600284e10021002e00582dd004500ae0138008803b002400c8005003a008409782df0045007600482d50031005e00b81e9006e06f401a802b0f720f74347801d000a123c2ef855126c5007600b81e9006e00d401587b90d1e1d9c2fe81bd003a134c019855f0b72177c0024033802e07a401b803500561d9c00e8007259e1a3c26980330bfa15a42cf81a507ba06f402381d106fa029a01ac033002e16dc2f087b7006e009c2fe8005091e0354071829d056612f421e84b906564edc3bf856e806700dc01983dd002e07a40158033002e00d41ec81e9006e048c278831500b900d60198007006a00dc2fe84350b16009c0ef83370ade13fc3c381068067012400380352606005c2fe81bd00660c7c0e680010c5d00d600b85fd037a13dc2ed858702ea05bc0e5840b006a0c7c24b932f257500d60ba816f0816072c27b838d03be4aec22682aa802f001401a8017037a00e42dd801a80734d9c0074017800e005a01ac00d006e009c3fd8034806f000c00440078006001a01ac003040900ce27b84ff030100c66cb800e800f001c004402f89c20012016c007002d000e00181e08057000c2f6402980060a9a013c0030dd900960018b5c8047000c5c5402180062e7a00dc00317d100660018bcc802f000c5d7401580062fba009c003177d00460018bf6801f000c5a1400d80062fd2005c00316e900260018ac8800b000c00240079a52000e0048007001e0044001800d0016365c5be400f801e00440148002801b002c02740038022170c00785e9001600345d8804f25da0bac5be8ba7000629840128b4e8023002c00c8b34801f004c5d9800b800e004400580170036009c0078023002a0fc409a85c30bd200842eb80ff1e6900869b38324802b15ec2f485750052) (q (ReplayFast.packedGroup 1 0xc01680270ff60034000800500720eb400b8025079217c4003800f037616ec00d85c7123e24b468e87db0fba00843a986ef079a073c005870d21de) (ReplayFast.packedGroup 0 0x2f006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36362 : (runProg 6 (evenMask 217) (s36362,get4 s36362 0) p36362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h82 h88 h94 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s36362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z827 80),Z4312,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1729,Z5072,Z1729,Z1729⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6410,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3595,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1042,Z4603,Z1042,Z1042⟩,⟨(R u104 Z1862 104),Z5381,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2590 49),Z6594,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z321,Z3829,Z321,Z321⟩,⟨Z1310,Z4819,Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z5800,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6830,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4064 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6106,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3080 124),(R Z7617 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4381,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1763,Z5176,Z1763,Z1763⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6448 u64 64),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4687,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1943,Z5441,Z1943,Z1943⟩,⟨(R u124 Z2662 124),(R Z6650 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z347,Z3874,Z347,Z347⟩,⟨Z1362,Z4867,Z1362,Z1362⟩,⟨Z2175,Z5966,Z2175,Z2175⟩,⟨Z2942,Z6864,Z2942,Z2942⟩⟩,⟨⟨Z555,(R (R Z4088 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1501 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6152,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3096 124),Z7736,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3422,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z4464,Z969,Z969⟩,⟨Z1811,Z5257,Z1811,Z1811⟩,⟨(R u113 Z2513 113),Z6533,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z266,Z3716,Z266,Z266⟩,⟨(R Z1197 u88 88),(R (R Z4741 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5531,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2720 113),Z6681,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3979,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1401,(R (R Z4915 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2199,Z6010,Z2199,Z2199⟩,⟨(R u124 Z2984 124),(R Z7008 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4140,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),Z6206,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),Z7789,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z998,Z4532,Z998,Z998⟩,⟨Z1846,Z5330,Z1846,Z1846⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6564,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z290,Z3761,Z290,Z290⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4777,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5618,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2779,Z6721,Z2779,Z2779⟩⟩,⟨⟨Z476,Z4024,Z476,Z476⟩,⟨(R Z1435 u60 60),(R (R Z4936 u12 12) u76 76),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2231,Z6052,Z2231,Z2231⟩,⟨(R u124 Z3028 124),Z7285,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4228,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5024 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2365 109),Z6258,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3321,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4335,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5088,Z1734,Z1734⟩,⟨(R (R Z2457 u16 16) u40 40),Z6422,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z167 u12 12),Z3616,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1076 93),Z4619,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),Z5406,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2604 113),(R Z6599 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3848,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1328 u18 18),Z4827,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2150,Z5841,Z2150,Z2150⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6839,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z524,(R (R Z4071 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1483 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2274 124),Z6126,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3084 124),Z7690,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4388,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1785,Z5196,Z1785,Z1785⟩,⟨(R u49 Z2494 49),Z6500,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1152 24),Z4704,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1948 u40 40),Z5466,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2669 124),Z6656,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u24 Z359 24),Z3878,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1369,Z4888,Z1369,Z1369⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨Z2964,(R Z6868 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4100 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6160,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3100 124),Z7748,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3451,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z980,Z4476,Z980,Z980⟩,⟨Z1821,Z5298,Z1821,Z1821⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6542,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z270,Z3724,Z270,Z270⟩,⟨(R u24 Z1203 24),(R (R Z4746 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5540,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2742,(R Z6688 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z429,Z3988,Z429,Z429⟩,⟨Z1406,(R (R Z4921 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨(R u124 Z2988 124),(R Z7106 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z696,Z4164,Z696,Z696⟩,⟨(R u29 Z1569 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6214,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3201,Z7825,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1008 24),Z4548,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 Z1850 104),Z5339,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2556 113),(R Z6568 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z294,Z3765,Z294,Z294⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4786,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5652,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R Z2783 u120 120),Z6738,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4043,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1440,(R (R Z4940 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2236,Z6066,Z2236,Z2236⟩,⟨(R u124 Z3032 124),(R Z7361 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4248,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5037 u12 12) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u45 Z2385 45),Z6270,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z922 82),Z4347,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1749,Z5109,Z1749,Z1749⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6430,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z183,Z3632,Z183,Z183⟩,⟨(R Z1091 u81 81),Z4655,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1905 109),Z5418,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6634,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3854,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u82 Z1341 82),Z4842,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2157,Z5855,Z2157,Z2157⟩,⟨Z2893,Z6846,Z2893,Z2893⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4076 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z6133,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3088 124),Z7699,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z4415,Z954,Z954⟩,⟨Z1789,Z5207,Z1789,Z1789⟩,⟨(R u49 Z2502 49),Z6512,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z249,Z3672,Z249,Z249⟩,⟨Z1160,(R (R Z4733 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1960,Z5508,Z1960,Z1960⟩,⟨Z2681,Z6664,Z2681,Z2681⟩⟩,⟨⟨(R u80 Z381 80),Z3882,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1381,(R (R Z4906 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2185,Z5994,Z2185,Z2185⟩,⟨(R Z2969 u60 60),(R Z6880 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4116 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z6172,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3104 124),(R Z7758 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z985 u81 81),Z4491,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1828,Z5313,Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6548,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨(R u24 Z1207 24),Z4756,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5557,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u56 Z2750 56),Z6696,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z4925 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2219,(R Z6025 u64 64),Z2219,Z2219⟩,⟨Z2997,(R Z7157 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z722 u94 94),Z4188,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1583 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2356 109),Z6228,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3208 u94 94),Z7835,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1019 82),Z4568,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1854,Z5358,Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6578,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z3774,Z298,Z298⟩,⟨(R u93 Z1281 93),Z4803,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5696,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u56 Z2789 56),(R Z6763 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z495,(R (R Z4051 u12 12) u76 76),Z495,Z495⟩,⟨(R u124 Z1446 124),(R (R Z4945 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2240,Z6078,Z2240,Z2240⟩,⟨Z3037,Z7578,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z813 80),Z4268,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5045 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),Z6280,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z926 82),Z4368,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1759,Z5158,Z1759,Z1759⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6438,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨Z190,Z3639,Z190,Z190⟩,⟨(R u82 Z1127 82),Z4671,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R u109 Z1917 109),Z5422,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2626,Z6644,Z2626,Z2626⟩⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,⟨Z1349,Z4852,Z1349,Z1349⟩,⟨Z2164,Z5958,Z2164,Z2164⟩,⟨(R u113 Z2928 113),Z6851,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z538,(R (R Z4083 u12 12) u76 76),Z538,Z538⟩,⟨(R u93 Z1496 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z6144,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3092 124),(R Z7726 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,Z4436,Z960,Z960⟩,⟨Z1800,Z5229,Z1800,Z1800⟩,⟨(R u113 Z2508 113),Z6520,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3679,Z262,Z262⟩,⟨Z1190,(R (R Z4737 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u104 Z1966 104),Z5522,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2708 113),Z6674,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3946,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1394,(R (R Z4910 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2189,Z6003,Z2189,Z2189⟩,⟨(R u124 Z2975 124),Z6913,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4123,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z6194,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7779,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z994 24),Z4520,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1838,Z5325,Z1838,Z1838⟩,⟨(R Z2548 u18 18),Z6556,(R Z2548 u18 18),(R Z2548 u18 18)⟩⟩,⟨⟨Z285,Z3756,Z285,Z285⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4770,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u103 Z2021 103),Z5575,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2769,(R Z6706 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨Z1414,(R (R Z4930 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨(R Z3021 u60 60),(R Z7247 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4212,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2361 109),Z6244,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3233 u64 64),(R Z7848 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3585,Z139,Z139⟩,⟨(R u82 Z1029 82),Z4595,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1858,Z5372,Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z6586,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z305,Z3797,Z305,Z305⟩,⟨(R u93 Z1293 93),Z4813,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5718,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z6811,Z2828,Z2828⟩⟩,⟨⟨Z505,(R (R Z4057 u12 12) u76 76),Z505,Z505⟩,⟨(R u124 Z1454 124),(R (R Z4951 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2244,Z6088,Z2244,Z2244⟩,⟨Z3044,Z7590,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z823 80),Z4288,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5056 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6290 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R Z828 u76 76) 80),Z4316,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1730,Z5076,Z1730,Z1730⟩,⟨(R u109 Z2424 109),Z6412,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z164,Z3613,Z164,Z164⟩,⟨(R u29 Z1044 29),Z4604,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1863 104),Z5385,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3830,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1311,Z4820,Z1311,Z1311⟩,⟨Z2133,Z5801,Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z6832,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z510,(R (R Z4065 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1472 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6108,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3081 124),(R Z7622 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 (R Z931 u81 81) 82),Z4383,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨(R u49 Z2490 49),Z6494,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨(R Z1945 u40 40),Z5452,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2663 124),(R Z6651 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1364,Z4869,Z1364,Z1364⟩,⟨Z2176,Z5968,Z2176,Z2176⟩,⟨Z2946,Z6865,Z2946,Z2946⟩⟩,⟨⟨Z556,(R (R Z4095 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1502 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6154,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3097 124),Z7738,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,Z4467,Z970,Z970⟩,⟨Z1815,Z5271,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R Z1198 u88 88),(R (R Z4742 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5532,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2731,Z6682,Z2731,Z2731⟩⟩,⟨⟨Z406,Z3980,Z406,Z406⟩,⟨Z1402,(R (R Z4916 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2205,Z6012,Z2205,Z2205⟩,⟨(R u124 Z2985 124),(R Z7021 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R u29 Z1566 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),Z6208,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3181 u64 64),(R Z7793 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z4535,Z999,Z999⟩,⟨Z1847,Z5333,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6565 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4782,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5620,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2780,Z6722,Z2780,Z2780⟩⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4937 u12 12) u76 76),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2232,Z6058,Z2232,Z2232⟩,⟨(R u124 Z3029 124),(R Z7286 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4231,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1638 80),(R (R Z5027 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2381,Z6260,Z2381,Z2381⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4336,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5093,Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),Z6424,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z173,Z3618,Z173,Z173⟩,⟨(R u93 Z1077 93),Z4620,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1880 45),Z5407,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2605 113),(R Z6600 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z3849,Z332,Z332⟩,⟨(R u82 Z1335 82),Z4837,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2151,Z5842,Z2151,Z2151⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6841,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z525,(R (R Z4072 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1489 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2276 124),Z6128,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3085 124),Z7691,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3359,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z936,Z4395,Z936,Z936⟩,⟨(R Z1786 u39 39),Z5198,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2496 49),Z6506,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3665,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),Z4707,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1950 u40 40),Z5474,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2670,Z6658,Z2670,Z2670⟩⟩,⟨⟨(R u24 Z365 24),Z3879,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1370,Z4903,Z1370,Z1370⟩,⟨Z2182,Z5988,Z2182,Z2182⟩,⟨Z2965,(R Z6873 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4103 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z6164,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3101 124),Z7751,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,Z4480,Z981,Z981⟩,⟨Z1822,Z5301,Z1822,Z1822⟩,⟨Z2522,Z6544,Z2522,Z2522⟩⟩,⟨⟨Z272,Z3726,Z272,Z272⟩,⟨(R u24 Z1204 24),(R (R Z4749 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5541,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u56 Z2745 56),Z6690,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3991,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z4922 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2211,Z6020,Z2211,Z2211⟩,⟨Z2989,(R Z7127 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z708 80),Z4168,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),Z6218,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,(R Z7826 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1009,Z4551,Z1009,Z1009⟩,⟨(R u104 Z1851 104),Z5342,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6573,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z295,Z3767,Z295,Z295⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4789,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u104 Z2067 104),Z5666,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2784 u120 120),Z6741,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4044,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1441,(R (R Z4941 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2237,Z6068,Z2237,Z2237⟩,⟨(R u124 Z3033 124),(R Z7382 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4251,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1659,(R (R Z5040 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u45 Z2386 45),Z6272,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z923 82),Z4352,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1754,Z5113,Z1754,Z1754⟩,⟨(R u80 Z2468 80),Z6432,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z186,Z3633,Z186,Z186⟩,⟨Z1095,Z4656,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5419,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6636,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨(R u82 Z1342 82),Z4847,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2158,Z5856,Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R Z6847 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4077 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z6134,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3089 124),(R Z7704 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z957,Z4416,Z957,Z957⟩,⟨(R Z1791 u39 39),Z5208,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2505 49),Z6514,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,Z3674,Z256,Z256⟩,⟨Z1165,(R (R Z4734 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u104 Z1961 104),Z5510,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2682 49),Z6666,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3885,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1382,(R (R Z4907 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2186,Z5996,Z2186,Z2186⟩,⟨(R Z2970 u60 60),(R Z6882 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z564,(R (R Z4117 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1510 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7761,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z986 u81 81),Z4496,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1832,Z5318,Z1832,Z1832⟩,⟨(R u49 Z2527 49),Z6550,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3738,Z281,Z281⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4757,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u103 Z2015 103),Z5558,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2751,(R Z6698 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z447 65),Z4000,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z4926 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2220,(R Z6026 u64 64),Z2220,Z2220⟩,⟨Z2999,Z7165,Z2999,Z2999⟩⟩,⟨⟨Z724,Z4196,Z724,Z724⟩,⟨(R u93 Z1590 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),(R Z6230 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3209 u94 94),Z7844,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z4584,Z1023,Z1023⟩,⟨(R u104 Z1855 104),Z5361,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z299,Z3780,Z299,Z299⟩,⟨(R u93 Z1286 93),Z4804,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨(R u56 Z2792 56),(R Z6778 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z502,(R (R Z4052 u12 12) u76 76),Z502,Z502⟩,⟨(R u124 Z1448 124),(R (R Z4946 u12 12) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨Z3038,Z7582,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z817 80),Z4272,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5046 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),Z6284,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z927 82),Z4372,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1760,Z5159,Z1760,Z1760⟩,⟨(R u104 Z2478 104),Z6440,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z191 u76 76),Z3641,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u82 Z1128 82),Z4672,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1924,Z5424,Z1924,Z1924⟩,⟨Z2628,Z6646,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z344 103),Z3866,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u82 Z1353 82),Z4857,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2166,Z5960,Z2166,Z2166⟩,⟨(R u113 Z2933 113),Z6853,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,(R (R Z4084 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1497 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),Z6146,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3093 124),(R Z7731 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3405,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z962,Z4443,Z962,Z962⟩,⟨(R u103 Z1808 103),Z5249,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2509 113),Z6524,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨Z1193,(R (R Z4738 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1967,Z5526,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6676,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3950,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1395,(R (R Z4911 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2191,Z6004,Z2191,Z2191⟩,⟨(R u124 Z2976 124),(R Z6970 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4124,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z6196,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7780,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z995 24),Z4527,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1839 u40 40),Z5327,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2549 113),Z6558,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,⟨(R u24 Z1212 24),Z4771,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2022 103),Z5592,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2770,(R Z6708 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z465,Z4015,Z465,Z465⟩,⟨Z1415,(R (R Z4931 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2225,Z6034,Z2225,Z2225⟩,⟨(R Z3023 u60 60),Z7250,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4216,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),Z6252,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨(R u82 Z1030 82),Z4596,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1859,Z5375,Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6588,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨(R u93 Z1299 93),Z4814,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5723,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),Z6812,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4059 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u124 Z1457 124),(R (R Z4952 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2247,Z6090,Z2247,Z2247⟩,⟨Z3045,(R Z7596 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4292,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5057,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),(R Z6291 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R Z829 u76 76) 80),Z4320,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1731,Z5082,Z1731,Z1731⟩,⟨Z2435,Z6414,Z2435,Z2435⟩⟩,⟨⟨(R Z165 u12 12),Z3614,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1065,Z4615,Z1065,Z1065⟩,⟨Z1868,Z5397,Z1868,Z1868⟩,⟨(R u113 Z2602 113),(R Z6597 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3842,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1317,Z4824,Z1317,Z1317⟩,⟨Z2136,Z5806,Z2136,Z2136⟩,⟨(R Z2835 u120 120),Z6833,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4067 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2269,Z6118,Z2269,Z2269⟩,⟨(R u124 Z3082 124),Z7625,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4384,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1773,Z5192,Z1773,Z1773⟩,⟨(R u49 Z2492 49),Z6496,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1149 24),Z4691,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1946 u40 40),Z5454,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2664,(R Z6652 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨Z1365,Z4874,Z1365,Z1365⟩,⟨Z2177,Z5978,Z2177,Z2177⟩,⟨Z2952,Z6866,Z2952,Z2952⟩⟩,⟨⟨Z557,(R (R Z4096 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1503 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z6156,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3098 124),Z7739,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3428,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z971,Z4468,Z971,Z971⟩,⟨Z1818,Z5279,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3719,Z268,Z268⟩,⟨(R Z1199 u88 88),(R (R Z4744 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5533,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2734,Z6683,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R Z4919 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2206,Z6014,Z2206,Z2206⟩,⟨(R u124 Z2986 124),Z7029,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4155,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3182 u64 64),(R Z7795 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1006 24),Z4536,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1848,Z5334,Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z6566 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨(R u24 Z1218 24),Z4783,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5638,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2781 u120 120),Z6724,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z479,Z4028,Z479,Z479⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z4938 u12 12) u76 76),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2234,Z6062,Z2234,Z2234⟩,⟨(R u124 Z3030 124),(R Z7352 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z776,Z4232,Z776,Z776⟩,⟨(R u80 Z1642 80),(R (R Z5028 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2382,Z6266,Z2382,Z2382⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3324,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z920 82),Z4343,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1736,Z5101,Z1736,Z1736⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6426,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z177,Z3619,Z177,Z177⟩,⟨(R u93 Z1082 93),Z4651,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1894 u39 39),Z5410,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2612 113),Z6630,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,Z3850,Z334,Z334⟩,⟨Z1336,Z4838,Z1336,Z1336⟩,⟨Z2152,Z5845,Z2152,Z2152⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6842,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z530,(R (R Z4073 u12 12) u76 76),Z530,Z530⟩,⟨(R u93 Z1490 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2282 124),Z6130,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3086 124),(R Z7696 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z941,Z4396,Z941,Z941⟩,⟨(R Z1787 u39 39),Z5202,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2497 49),Z6508,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,Z3668,Z244,Z244⟩,⟨(R u24 Z1155 24),Z4731,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1951 104),Z5479,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u124 Z2674 124),Z6660,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3880,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1376,(R (R Z4904 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2183,Z5990,Z2183,Z2183⟩,⟨(R Z2967 u60 60),Z6876,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4104 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),(R Z6166 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3102 124),Z7752,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3454,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z983 u81 81),Z4487,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1826,Z5302,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6545,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z273,Z3729,Z273,Z273⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4750 u12 12) u76 76),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5544,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u56 Z2748 56),Z6692,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3992,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z4923 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2212,Z6022,Z2212,Z2212⟩,⟨Z2990,(R Z7136 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z710 80),Z4183,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1581 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z6222,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3206 u94 94),(R Z7829 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1017 82),Z4552,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1852,Z5353,Z1852,Z1852⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6574,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z296,Z3769,Z296,Z296⟩,⟨(R u29 Z1255 29),Z4801,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2069 104),Z5675,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z2786 u120 120),(R Z6747 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z491,Z4047,Z491,Z491⟩,⟨(R u124 Z1443 124),(R (R Z4942 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨(R u124 Z3034 124),Z7390,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z811 80),Z4252,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5041 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),Z6274,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z924 82),Z4364,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1755,Z5114,Z1755,Z1755⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6434,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨(R Z188 u76 76),Z3635,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1099 24),Z4667,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5420,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),Z6638,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3856,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u82 Z1347 82),Z4849,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2159,Z5954,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z6849,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4079 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),Z6136,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3090 124),(R Z7717 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,Z4420,Z958,Z958⟩,⟨(R u103 Z1796 103),Z5211,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2506 113),Z6516,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z258,Z3675,Z258,Z258⟩,⟨Z1167,(R (R Z4735 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u104 Z1962 104),Z5514,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2687 49),Z6668,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3886,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1383,(R (R Z4908 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2187,Z6001,Z2187,Z2187⟩,⟨(R Z2972 u60 60),Z6894,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4119 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R (R Z4991 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7762 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z4508,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1833,Z5321,Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3739,Z282,Z282⟩,⟨(R u24 Z1209 24),Z4766,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2016 103),Z5570,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2754,(R Z6700 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),Z4007,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R (R Z4927 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2222,(R Z6027 u64 64),Z2222,Z2222⟩,⟨Z3011,(R Z7166 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z742,Z4200,Z742,Z742⟩,⟨(R u93 Z1591 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),(R Z6232 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,Z7846,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,Z4588,Z1024,Z1024⟩,⟨(R u104 Z1856 104),Z5362,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2578 49),Z6582,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R u93 Z1287 93),Z4811,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5700,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2796 56),Z6807,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z503,(R (R Z4055 u12 12) u76 76),Z503,Z503⟩,⟨Z1450,(R (R Z4947 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨Z3041,(R Z7587 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z818 80),Z4276,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5049 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6286,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z928 82),Z4379,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1761,Z5163,Z1761,Z1761⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6444,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨(R Z192 u76 76),Z3642,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1131,Z4675,Z1131,Z1131⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨(R u56 Z2647 56),Z6648,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u103 Z345 103),Z3868,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1356 u94 94),Z4858,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R Z6855 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,(R (R Z4085 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z6148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3094 124),Z7734,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,Z4447,Z967,Z967⟩,⟨(R u103 Z1809 103),Z5253,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z264,Z3708,Z264,Z264⟩,⟨(R Z1195 u88 88),(R (R Z4739 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z5527,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z6678,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z3975 u12 12) u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1396,(R (R Z4912 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2197,Z6006,Z2197,Z2197⟩,⟨Z2979,(R Z6991 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4132,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z6198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7781 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z996 24),Z4528,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1843 u40 40),Z5328,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4773,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u103 Z2029 103),Z5593,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2777,(R Z6710 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,⟨Z1418,(R (R Z4932 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2229,Z6038,Z2229,Z2229⟩,⟨Z3025,Z7258,Z3025,Z3025⟩⟩,⟨⟨(R u80 Z755 80),Z4219,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2363 109),Z6254,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z160,Z3591,Z160,Z160⟩,⟨(R u82 Z1031 82),Z4599,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1860,Z5377,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6590,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z314,Z3800,Z314,Z314⟩,⟨(R Z1304 u81 81),Z4815,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2121 109),Z5768,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),(R Z6817 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4061 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1460 u76 76),(R (R Z4953 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2253,(R Z6098 u64 64),Z2253,Z2253⟩,⟨Z3051,Z7598,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4296,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1712,Z5059,Z1712,Z1712⟩,⟨(R u109 Z2421 109),Z6406,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4332,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5087,Z1733,Z1733⟩,⟨(R (R Z2456 u40 40) u64 64),Z6416,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),Z3615,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1070 93),Z4616,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R Z6598 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z3843,Z329,Z329⟩,⟨Z1323,Z4826,Z1323,Z1323⟩,⟨Z2144,Z5838,Z2144,Z2144⟩,⟨(R u56 Z2841 56),(R Z6838 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,(R (R Z4068 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1476 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2271 124),Z6120,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3083 124),Z7688,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4387,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1774,Z5194,Z1774,Z1774⟩,⟨(R u49 Z2493 49),Z6498,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1151 24),Z4692,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1947 u40 40),Z5457,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z2668 124),Z6654,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u24 Z356 24),Z3877,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1368,Z4887,Z1368,Z1368⟩,⟨Z2178,Z5980,Z2178,Z2178⟩,⟨Z2953,Z6867,Z2953,Z2953⟩⟩,⟨⟨Z558,(R (R Z4099 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1504 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z6158,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3099 124),(R Z7740 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3430,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z4472,Z979,Z979⟩,⟨Z1820,Z5296,Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z6541,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z269,Z3722,Z269,Z269⟩,⟨Z1200,(R (R Z4745 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5535,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u56 Z2736 56),Z6684,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u1 Z421 1),Z3984,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,(R (R Z4920 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨(R u124 Z2987 124),(R Z7030 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4156,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2335 45),Z6212,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z7822 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1007 24),Z4547,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1849 104),Z5338,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6567 u64 64),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z293,Z3764,Z293,Z293⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4785,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5645,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R Z2782 u120 120),(R Z6730 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4032,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z4939 u12 12) u76 76),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2235,Z6064,Z2235,Z2235⟩,⟨(R u124 Z3031 124),Z7355,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z805 80),Z4247,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1651 80),(R (R Z5036 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u45 Z2383 45),Z6268,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z921 82),Z4344,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1737,Z5104,Z1737,Z1737⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6428,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z179,Z3620,Z179,Z179⟩,⟨(R u93 Z1083 93),Z4652,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5417,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2613 113),Z6632,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3852,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1337,Z4839,Z1337,Z1337⟩,⟨Z2156,Z5852,Z2156,Z2156⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6843,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4075 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1491 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2290 u76 76),Z6132,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3087 124),Z7698,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z953,Z4399,Z953,Z953⟩,⟨(R Z1788 u39 39),Z5203,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2498 49),Z6510,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨(R u24 Z1158 24),Z4732,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1956,Z5493,Z1956,Z1956⟩,⟨(R Z2677 u120 120),Z6662,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨Z1380,(R (R Z4905 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2184,Z5992,Z2184,Z2184⟩,⟨(R Z2968 u60 60),(R Z6877 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4115 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R Z6168 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3103 124),(R Z7753 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨Z88,Z3455,Z88,Z88⟩,⟨(R Z984 u81 81),Z4488,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1827,Z5312,Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6546,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z276,Z3733,Z276,Z276⟩,⟨(R u24 Z1206 24),Z4753,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5545,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u56 Z2749 56),Z6694,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3995,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z4924 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2217,Z6024,Z2217,Z2217⟩,⟨Z2991,(R Z7144 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z712 80),Z4184,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1582 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2339 45),Z6224,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3207 u94 94),(R Z7831 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1018 82),Z4564,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1853,Z5356,Z1853,Z1853⟩,⟨Z2575,Z6576,Z2575,Z2575⟩⟩,⟨⟨Z297,Z3773,Z297,Z297⟩,⟨(R u29 Z1266 29),Z4802,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 Z2074 104),Z5688,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2787,Z6757,Z2787,Z2787⟩⟩,⟨⟨Z492,Z4048,Z492,Z492⟩,⟨Z1444,(R (R Z4943 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2239,Z6076,Z2239,Z2239⟩,⟨(R u124 Z3035 124),(R Z7396 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 Z812 80),Z4260,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5042 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6278,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z925 82),Z4367,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1756,Z5150,Z1756,Z1756⟩,⟨(R u80 Z2474 80),Z6436,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z189 u76 76),Z3637,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1111 24),Z4668,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5421,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2617 113),Z6640,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3857,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u82 Z1348 82),Z4850,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2161,Z5956,Z2161,Z2161⟩,⟨(R u113 Z2927 113),Z6850,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4080 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6142,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3091 124),Z7725,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,Z4432,Z959,Z959⟩,⟨Z1799,Z5223,Z1799,Z1799⟩,⟨(R u113 Z2507 113),Z6518,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z3677,Z261,Z261⟩,⟨Z1186,(R (R Z4736 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u104 Z1963 104),Z5521,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2693 49),(R Z6672 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3922,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1391,(R (R Z4909 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2188,Z6002,Z2188,Z2188⟩,⟨(R u124 Z2973 124),(R Z6900 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4120 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6192,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7776,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z4516,Z989,Z989⟩,⟨Z1834,Z5322,Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6554,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3741,Z283,Z283⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4767,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u103 Z2019 103),Z5572,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2768,Z6704,Z2768,Z2768⟩⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,⟨Z1413,(R (R Z4928 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2223,(R Z6028 u64 64),Z2223,Z2223⟩,⟨Z3018,(R Z7171 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z746 u16 16),Z4211,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),Z6242,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3232 u64 64),(R Z7847 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z4593,Z1025,Z1025⟩,⟨(R u104 Z1857 104),Z5368,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z3794,Z302,Z302⟩,⟨(R u93 Z1292 93),Z4812,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5701,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),Z6808,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z504,(R (R Z4056 u12 12) u76 76),Z504,Z504⟩,⟨(R u124 Z1452 124),(R (R Z4950 u12 12) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2243,Z6086,Z2243,Z2243⟩,⟨Z3042,Z7588,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z819 80),Z4280,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5050 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z6288,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z929 82),Z4380,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1762,Z5164,Z1762,Z1762⟩,⟨(R u80 Z2480 80),(R Z6446 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R Z193 u76 76),Z3644,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u82 Z1140 82),Z4676,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1942,Z5434,Z1942,Z1942⟩,⟨(R Z2652 u60 60),(R Z6649 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3873,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,Z4862,Z1360,Z1360⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R u113 Z2939 113),Z6863,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,(R (R Z4087 u12 12) u76 76),Z554,Z554⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z4974 u12 12) u76 76),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2314 109),Z6150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3095 124),Z7735,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3417,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z968,Z4452,Z968,Z968⟩,⟨(R u103 Z1810 103),Z5256,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2512 113),(R Z6532 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z265,Z3710,Z265,Z265⟩,⟨(R Z1196 u88 88),(R (R Z4740 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z5530,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z3976 u12 12) u76 76),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1400,(R (R Z4914 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨(R u124 Z2983 124),Z6996,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4136,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6200,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z7786 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z997,Z4531,Z997,Z997⟩,⟨(R u104 Z1845 104),Z5329,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2551 113),Z6562,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3760,Z289,Z289⟩,⟨(R u24 Z1215 24),Z4774,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5599,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2778,(R Z6712 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,⟨Z1424,(R (R Z4935 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R u124 Z3026 124),Z7273,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4220,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1606,(R (R Z5023 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2364 109),Z6256,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3237⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3593,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1040 u88 88),Z4600,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1861 104),Z5380,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2589 49),Z6592,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z317,Z3823,Z317,Z317⟩,⟨Z1307,Z4816,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5796,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6829,Z2831,Z2831⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4063 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2263 u60 60),(R Z6100 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3079 124),(R Z7604 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4308,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1723,Z5068,Z1723,Z1723⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6408,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3314 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36362 ok36362)
