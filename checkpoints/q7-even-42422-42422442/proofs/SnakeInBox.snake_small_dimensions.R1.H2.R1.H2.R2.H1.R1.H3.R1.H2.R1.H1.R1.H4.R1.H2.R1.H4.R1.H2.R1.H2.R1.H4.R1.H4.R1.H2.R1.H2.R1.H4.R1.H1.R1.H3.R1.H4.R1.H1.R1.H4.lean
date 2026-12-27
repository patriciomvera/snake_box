import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s38934 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408225) (lf 882787995705966614) (lf 90119)) (node (lf 97318121808009) (lf 1080956280149770270) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 1008916279774150728) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1130500274633703462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 963857187447791646) (lf 1071953475720052784) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1008893184392724510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 112163071623244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 130852286480464) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 112163071557699) (lf 9076897090125446414440) (lf 14161191059)) (node (lf 1007677) (lf 138549740404820) (lf 1007677) (lf 1007677)) (node (lf 1135030266232406172) (lf 738675560167014408) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 9335178535360133824700) (lf 1153003977105915912) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399822) (lf 8264925057125391384604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 9372026947921477763116) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 1062934733740933134) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 7969660050658608447502) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 1153051257046138902) (lf 4630585349)) (node (lf 11745452171) (lf 819750800296624158) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097415308) (lf 1135024765922148438) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 140748629696550) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 138549740724348) (lf 1153052358302613552) (lf 10537246853)) (node (lf 132503030849705) (lf 105564660367404) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510288969) (lf 1135030264285593696) (lf 6510288969) (lf 6510288969)) (node (lf 134706416615604) (lf 1098997064589541464) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 123151745450051) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 9297942734051098345516) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1062934733338279944) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002353) (lf 9002893888271801679880) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 303139) (lf 918834390011314204) (lf 303139) (lf 303139)) (node (lf 1892553) (lf 1008906383766847534) (lf 1892553) (lf 1892553)) (node (lf 16040911015) (lf 85222083919892) (lf 16040911015) (lf 16040911015)) (node (lf 3506477) (lf 1071934784022380558) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 1098968476817162276) (lf 13221798021)) (node (lf 130303739125901) (lf 1008905283181477918) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 918844287360794696) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1130538758212337712) (lf 1974385) (lf 1974385))) (node (node (lf 1215997189164187654) (lf 100067235446819) (lf 1062968266563715152) (lf 1215997189164187654)) (node (lf 12282405043) (lf 12215287976) (lf 12282405043) (lf 12282405043)) (node (lf 1827037) (lf 1080976068271833164) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 1071986464089030764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386419851398) (lf 7526983236581629083676) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091061) (lf 1080963977670688812) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1130494775330652172) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1153051256106614792) (lf 3187075) (lf 3187075))) (node (node (lf 99517145063557) (lf 900805693018800156) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852041) (lf 918829987132964910) (lf 48933703852041) (lf 48933703852041)) (node (lf 1049465172316979368) (lf 85222218137622) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195205) (lf 7231871355800711905300) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 1071947978161913894) (lf 11208417415)) (node (lf 61026184060943) (lf 1008911880251244574) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 1080981570527821910) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 1130537660042870852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722761) (lf 123157382692931) (lf 8707908156658962727000) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 112163072311372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 1135030259721961556) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 1152999579059339272) (lf 2089211) (lf 2089211))) (node (node (lf 1286299) (lf 810742501396021276) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 8265060173910305767468) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1107970729880502284) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 1153018271025725452) (lf 3178765) (lf 3178765))) (node (node (lf 127005338443943) (lf 8855401011470265925660) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906121) (lf 9298239972726016966702) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429613) (lf 792723704772952100) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391829) (lf 8560262109091584475156) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 972859988790345750) (lf 1335429)) (node (lf 792726454291169416) (lf 810742501530239006) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344237589254090412032012) (lf 963882482523619404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 137999850012710) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 1144001175226966046) (lf 8707836077074692112432) (lf 7453250302387237781643)) (node (lf 1450033) (lf 8855401012569777553438) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 1135019269169315916) (lf 5973401685) (lf 5973401685)) (node (lf 16577880243) (lf 135250333057104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 123158188548192) (lf 1153056760375722092) (lf 1220629)) (node (lf 417835) (lf 1080987067146436704) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 792718755695558664) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 7231871349203642138632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966579351) (lf 100067639001116) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 918833291707645998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1130537656418992142) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1153011674090078222) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 747687703466000420) (lf 2483200005)) (node (lf 1417261) (lf 783713202218582046) (lf 1417261) (lf 1417261)) (node (lf 1826959) (lf 1144037462735044704) (lf 1826959) (lf 1826959)) (node (lf 132507192058031) (lf 96767425773616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758603405) (lf 98967590559788) (lf 1098986069003206724) (lf 13758603405)) (node (lf 106114751766697) (lf 1008900885806055468) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159866687688) (lf 1144052856703139964) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800679) (lf 140751984590875) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838659591) (lf 1135024762163740739) (lf 5838659591) (lf 5838659591)) (node (lf 2056347) (lf 918833291573428268) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 1098963530357309448) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358904001) (lf 1062924286098538504) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1351843) (lf 1080963976596946972) (lf 1351843) (lf 1351843)) (node (lf 1892567) (lf 900825490267897902) (lf 1892567) (lf 1892567)) (node (lf 1908841) (lf 1044920335634071572) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 1153040261392826382) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 8707836070477622345764) (lf 1543577607)) (node (lf 130304812916909) (lf 105565331374110) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 1144024268729729096) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 972885277557686299) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222795) (lf 900815593925050414) (lf 140751984590928) (lf 11745222795)) (node (lf 16308953267) (lf 123157383282784) (lf 16308953267) (lf 16308953267)) (node (lf 1810587) (lf 9371909871923351961676) (lf 1810587) (lf 1810587)) (node (lf 974965) (lf 1130538762238869612) (lf 974965) (lf 974965))) (node (node (lf 5972877333) (lf 8855148809891132719132) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 918839888643194924) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 5534689831825006821388) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 918820091528314908) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039078920) (lf 9298077843139431333934) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040960235) (lf 1130522263792844822) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 7969786154746709934100) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899020807) (lf 85767544659996) (lf 1153040263003439142) (lf 4899020807)) (node (lf 91277957943850287122169894) (lf 7527172388865490616350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151126) (lf 1135030263614505056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 140750642249755) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879440521) (lf 139650057355331) (lf 1153049062452035672) (lf 11879440521)) (node (lf 135801968418967) (lf 131954281611376) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820749) (lf 9298167937122211463254) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 666607517010395144) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 963864884029325356) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 738675560569667598) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 1153029266142167052) (lf 3211535) (lf 3211535))) (node (node (lf 127005875364007) (lf 9298167905236374257692) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 112162401321036) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 1130522264732368932) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359063) (lf 1153040261795479572) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 8560262110191096102934) (lf 1204363)) (node (lf 1044931881915957384) (lf 7527046288075924013086) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306960629957) (lf 1144026467618766924) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 1130531060959739942) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42333143932933) (lf 12886278307) (lf 8707908134668730171440) (lf 42333143932933)) (node (lf 167133284016174) (lf 9298167906335885885470) (lf 167133284016174) (lf 167133284016174)) (node (lf 729175) (lf 131954281152596) (lf 729175) (lf 729175)) (node (lf 8389566579) (lf 1044953871208480856) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704491029) (lf 131954281152579) (lf 5704491029) (lf 5704491029)) (node (lf 1548459) (lf 1144052855092527228) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953151) (lf 792708306576998408) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1581215) (lf 98966516170780) (lf 1581215) (lf 1581215)) (node (lf 125907571875973) (lf 1080962878293278766) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 698140415546802196) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 792711605111881742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1153018272636338212) (lf 10000343173)) (node (lf 59926403915789) (lf 9297942726354516951070) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418185) (lf 109964049170504) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 1044931880975925296) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552835717) (lf 105564659540012) (lf 8781623064364780814404) (lf 112711552835717)) (node (lf 16174686381) (lf 100067236446254) (lf 16174686381) (lf 16174686381)) (node (lf 15034163400) (lf 9371864833728054919240) (lf 15034163400) (lf 15034163400)) (node (lf 135805995245751) (lf 1062977065811017832) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 1144052852273938499) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 1080962878159061036) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 140747891343368) (lf 15101321433) (lf 15101321433)) (node (lf 141304224555201) (lf 8707836055084459556872) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351717) (lf 918839887569453084) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1008911881324986414) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 1071941933398343700) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277107) (lf 6493929535256949604372) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 1153051257985663012) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 1008906382693105694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327403610181) (lf 1080976072969683020) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 1044942876092203076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745353871) (lf 12886376611) (lf 1108013059601662032) (lf 11745353871)) (node (lf 134702322573461) (lf 109963377967176) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 9298239989218691383372) (lf 1826971) (lf 1826971)) (node (lf 7852597337) (lf 1130538762775740532) (lf 7852597337) (lf 7852597337))) (node (node (lf 172041) (lf 100066833694748) (lf 172041) (lf 172041)) (node (lf 12953575607) (lf 1080969475228827692) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1130522263121756172) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 7969669056758351577100) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113556504708) (lf 9298077833243826683932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 1144009971320127534) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 1130533258909286422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 8560172037099036901396) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13490004103) (lf 1134992876326379548) (lf 882802289357127728) (lf 13490004103)) (node (lf 131403519221927) (lf 9371846796239801221150) (lf 131403519221927) (lf 131403519221927)) (node (lf 16577667287) (lf 1144052856032051324) (lf 16577667287) (lf 16577667287)) (node (lf 141303419347121) (lf 118753162035227) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1450125) (lf 112162400469027) (lf 1153052360986968152) (lf 1450125)) (node (lf 135801968320663) (lf 1080973873006903368) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 9372081014206750490710) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719085) (lf 9002677715489687502856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 9371720694350722990108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248559281) (lf 1144008871808499756) (lf 17248559281) (lf 17248559281)) (node (lf 6778560549) (lf 882790748645785614) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 140746884251660) (lf 3391773) (lf 3391773))) (node (node (lf 8486322021408760414342) (lf 9372080982320913285148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 112163072409676) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1071946881670430756) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359067) (lf 1153051256911921172) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 8707908120375079010326) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 8855211861385427648542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 138550545711188) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291503) (lf 1130534359494672422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537246859) (lf 11275624532) (lf 8781713125362212110384) (lf 10537246859)) (node (lf 11879702701) (lf 9372080983420424912926) (lf 11879702701) (lf 11879702701)) (node (lf 5973385289) (lf 1080981571198910550) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 1130533263338471512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85771907383428) (lf 139650862661699) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564843) (lf 7379481350381815316524) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 972862740790706184) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 882780299124572168) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15101075613) (lf 1135006072613863452) (lf 15101075613) (lf 15101075613)) (node (lf 1026932878649892996) (lf 900819992709759022) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908967) (lf 792718756500865044) (lf 1908967) (lf 1908967)) (node (lf 3326247) (lf 7969876223440722624526) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 972867685371740196) (lf 11074117765)) (node (lf 97318390292645) (lf 900818892124389406) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513271052884082760) (lf 123158188703840) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773452463) (lf 1071953478740197424) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 1008900880973791267) (lf 9003074065242245660740) (lf 25840603750411)) (node (lf 16174817457) (lf 95668786593838) (lf 16174817457) (lf 16174817457)) (node (lf 778323) (lf 9372026963314640552008) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 1130537662458789992) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 819742003734659206) (lf 810734804814512156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 918834391085056044) (lf 12953559197) (lf 12953559197)) (node (lf 17248821469) (lf 1130484879725854732) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124213952) (lf 1153040260990173192) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10773348923200854310916) (lf 1080969474155085852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 7527172397661583638574) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789159081) (lf 792718756635082774) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506491) (lf 8781325800401094754324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3506559) (lf 1153018272770555942) (lf 1122439)) (node (lf 8707709976289488437388) (lf 900825489194156062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632900) (lf 131953610063956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 1130533261996294212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222795) (lf 12080283683) (lf 1108015258624950352) (lf 11745222795)) (node (lf 846776247694688404) (lf 123157517500512) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 1080981565829988436) (lf 2056395) (lf 2056395)) (node (lf 1693418338862825560) (lf 5460866824533992112136) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1261056275651919880) (lf 1080956280015552540) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292319) (lf 8265042159511796252716) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1130533258238197772) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1153011673955860492) (lf 3211529) (lf 3211529))) (node (node (lf 10847144907794593103878) (lf 1080949679992766492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012041) (lf 9371909855430677545006) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 140747891458070) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342673) (lf 1044916484390387732) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900812293645844612) (lf 105564056305694) (lf 1153029268558086192) (lf 900812293645844612)) (node (lf 131403384971407) (lf 8855355976573503766558) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134423) (lf 1008916280579457096) (lf 14430134423) (lf 14430134423)) (node (lf 1153054011731804336) (lf 127553751547984) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1543675923) (lf 139650191573059) (lf 8781713156148537688168) (lf 1543675923)) (node (lf 1107986125593821334) (lf 1080976072030158924) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 698134917183275016) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131228) (lf 675614716265152520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 7379481341585722294300) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9371909854331165917228) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 972862741193359374) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 1153040261258608652) (lf 3522845) (lf 3522845))) (node (node (lf 128104447402149) (lf 105564391850014) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 131954281709680) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 1107975678689460260) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490139) (lf 747680006884605974) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 7969876227838769135638) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 1134999475678314526) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162573) (lf 1135017069340753992) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 882796796832153638) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 1008893184392585246) (lf 1098975073886928944) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1080950779504394270) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 963882483328925772) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 138004682096720) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 12885590083) (lf 9076870070726705397868) (lf 12013723795)) (node (lf 516147) (lf 1008923975550238806) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 738665111048454152) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 8855220867485170778140) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943860034904130) (lf 9372080991117006307372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1130533258372415502) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 7969669057857863204878) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1153052356557783062) (lf 1409392645)) (node (lf 15772016811) (lf 864786796570329118) (lf 15772016811) (lf 15772016811)) (node (lf 1958091) (lf 1144031965176905814) (lf 1958091) (lf 1958091)) (node (lf 132507192090799) (lf 140754334040102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988677) (lf 139649252352126) (lf 972885277557784644) (lf 11610988677)) (node (lf 12953460911) (lf 900814494748966956) (lf 12953460911) (lf 12953460911)) (node (lf 794713) (lf 1144037463540351072) (lf 794713) (lf 794713)) (node (lf 138554908639412) (lf 1130537661385048152) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2080563219) (lf 138546787287107) (lf 2080563219) (lf 2080563219)) (node (lf 2056371) (lf 9371729710346070769708) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1130533257969762312) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 1153029265873731592) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 319523) (lf 100066027798556) (lf 319523) (lf 319523)) (node (lf 1646727) (lf 1080963977804906542) (lf 1646727) (lf 1646727)) (node (lf 2023655) (lf 972862741596012564) (lf 2023655) (lf 2023655)) (node (lf 3359023) (lf 140747018469390) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 1107975676206120996) (lf 7231862348606289805445)) (node (lf 103915728511141) (lf 1080962877219536926) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 1008916279908368456) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 140749300785200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1215997190170861578) (lf 105564793585699) (lf 1071975465952673872) (lf 1215997190170861578)) (node (lf 12148170899) (lf 12886376616) (lf 12148170899) (lf 12148170899)) (node (lf 1810643) (lf 1135019264605585484) (lf 1810643) (lf 1810643)) (node (lf 1144050110474928310) (lf 1130534364192292972) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7896026205551422750854) (lf 711654508668895260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 1135007173199233068) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 792718755963994124) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 1153052355618258952) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 8265042150715703230492) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 7896125293534955274286) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110232232) (lf 137998776270870) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227973) (lf 747678907372978196) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 98966986522652) (lf 140748629082150) (lf 1237127)) (node (lf 61026049810447) (lf 1080969474289303582) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254295) (lf 1135024766056366166) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 1107993270875504708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171597) (lf 138550546030716) (lf 8781695132953935151192) (lf 1171597)) (node (lf 1098981675319459988) (lf 12886278228) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 1144037459110920276) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 5534689829625983565832) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 819749700650762268) (lf 1302683) (lf 1302683)) (node (lf 9371810785588483047582) (lf 8855355984270085161004) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 1130538755796418572) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 882782498147827724) (lf 3195149) (lf 3195149))) (node (node (lf 100616656707719) (lf 9298122869240100470812) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874296242312) (lf 9372026949020989390894) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 882795697320525860) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424597) (lf 8707836061681529323540) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1044917583902015510) (lf 1138823)) (node (lf 1044931881915957412) (lf 819749700784979998) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947084) (lf 1008918478797406284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 972868789379727398) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 94569275613228) (lf 8781623053369664536624) (lf 1155085)) (node (lf 62125695688749) (lf 9298122870339612098590) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973401685) (lf 1144026468424073292) (lf 5973401685) (lf 5973401685)) (node (lf 16309182643) (lf 138005219033168) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946329107) (lf 123158187999299) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558540946620442) (lf 1135030262674980960) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1130500272620437512) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 747672310303211528) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140077751713934) (lf 105565197139996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 98967724130350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 1107970730014720014) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 747675608838094862) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 1153012775078117412) (lf 4630683653)) (node (lf 26941055082509) (lf 7895990176750040891422) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958031) (lf 1135039059573309552) (lf 1958031) (lf 1958031)) (node (lf 17114734831) (lf 138000521101360) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758734477) (lf 98967589773356) (lf 140750642348100) (lf 13758734477)) (node (lf 11879686313) (lf 1080958479844114476) (lf 11879686313) (lf 11879686313)) (node (lf 15034163414) (lf 918844280784126024) (lf 15034163414) (lf 15034163414)) (node (lf 8523800663) (lf 140751985139800) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615985488019) (lf 1144031961552699459) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 98967589912620) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1130537656016338952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358772929) (lf 1098953083654373384) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368227) (lf 1135007172125491228) (lf 1368227) (lf 1368227)) (node (lf 1761415) (lf 918839888777412654) (lf 1761415) (lf 1761415)) (node (lf 7584161865) (lf 1130531059751780372) (lf 7584161865) (lf 7584161865)) (node (lf 3178801) (lf 9076861011850404134926) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1153040262869221412) (lf 2617319431)) (node (lf 130304812884133) (lf 918834390145531934) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 112162400534604) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 972885282054144068) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171595) (lf 918829992434565166) (lf 1062977062656868432) (lf 1171595)) (node (lf 16308920467) (lf 138550546071676) (lf 16308920467) (lf 16308920467)) (node (lf 1827027) (lf 8855446073854818779212) (lf 1827027) (lf 1827027)) (node (lf 7986815065) (lf 1099009161364930670) (lf 7986815065) (lf 7986815065))) (node (node (lf 188425) (lf 9297870667660967264284) (lf 188425) (lf 188425)) (node (lf 4228243487) (lf 105564659679276) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 85221547048972) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 666609716033650700) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 7896125283639350624284) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098593320968) (lf 9371864819434403758126) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15906726091) (lf 1044920335768289302) (lf 15906726091) (lf 15906726091)) (node (lf 3457353) (lf 1153018271562596372) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899020805) (lf 963856087935901724) (lf 9076861025044543668262) (lf 4899020805)) (node (lf 91277957943850287122169870) (lf 900806792530427934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856315822102) (lf 1144037462869262432) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 141303419363505) (lf 140750642962500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1450127) (lf 12886392995) (lf 9076861052532334362712) (lf 1450127)) (node (lf 105015642742935) (lf 138551351378044) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 9371954913417183887446) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347516) (lf 7969660047360073564168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164980977407000588) (lf 7895981168451274506268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559217) (lf 1008900880974118956) (lf 12953559217) (lf 12953559217)) (node (lf 7315693605) (lf 747682759824424974) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 972854491232206860) (lf 3244303) (lf 3244303))) (node (node (lf 6715398561535624495238) (lf 9371954881531346681884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 123157517598816) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 1044925283906158628) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408215) (lf 8707908119275567382548) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 8781623039076013375510) (lf 1335435)) (node (lf 1044931881915941000) (lf 774706002963824670) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121509793800333) (lf 117659824472148) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1062940781927301158) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 12886278211) (lf 8781695110963702595632) (lf 42334217805837)) (node (lf 167133284016172) (lf 9371954882630858309662) (lf 167133284016172) (lf 167133284016172)) (node (lf 53332287332425) (lf 138551351017556) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566565) (lf 1044953869060997208) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516339626131) (lf 138551351337084) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 810743601981407276) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 85221278613512) (lf 1843423) (lf 1843423)) (node (lf 141304358887647) (lf 7969786148149640167432) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1843359) (lf 963869286773473308) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 1135006073821823022) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 738675560972320788) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 7969786151448175050766) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 882795692287361060) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 9371729702649489375262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 112163072426060) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 1130531061630828592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552966797) (lf 900814494413422636) (lf 9002983993249698086980) (lf 112711552966797)) (node (lf 12953460905) (lf 105564794585134) (lf 12953460905) (lf 12953460905)) (node (lf 778333) (lf 1008916274136907848) (lf 778333) (lf 778333)) (node (lf 140204310323415) (lf 1130533264412213352) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532423) (lf 756691609286066204) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107741) (lf 1135006073687605292) (lf 8389107741) (lf 8389107741)) (node (lf 17248821471) (lf 140754333794312) (lf 17248821471) (lf 17248821471)) (node (lf 141303419248833) (lf 8781623031379431981064) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1315075282931302404) (lf 105563585937436) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933703852101) (lf 1080969475363045422) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388489) (lf 738675561106538518) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326259) (lf 675621313334919188) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 1153052357497307172) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 1080963976731164702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1135019268498227276) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722499121) (lf 1044942873944719428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302671) (lf 12886376515) (lf 140753058463824) (lf 1302671)) (node (lf 103915996881045) (lf 112162401222732) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 9372026965513663807564) (lf 1728715) (lf 1728715)) (node (lf 958569) (lf 140753863925876) (lf 958569) (lf 958569))) (node (node (lf 5972860937) (lf 105564391833628) (lf 5972860937) (lf 5972860937)) (node (lf 12953575599) (lf 1135012670757371948) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1044920335097200652) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 1153003977374351372) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 9371864809538799108124) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 8265105211006091182126) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1071941933532561430) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 9002893894868871446548) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11342520453) (lf 1144000075715338268) (lf 7969876242132420296752) (lf 11342520453)) (node (lf 131404458762415) (lf 918821191039942686) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384919) (lf 918844288031883336) (lf 14564384919) (lf 14564384919)) (node (lf 141303419314353) (lf 118757658394704) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1450121) (lf 123157516910627) (lf 9076897081329353392216) (lf 1450121)) (node (lf 855784546461073558) (lf 1135017068535447624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369885) (lf 9298240000213807661152) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719037) (lf 1153002877594271752) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312397) (lf 810743600907665436) (lf 10537312397) (lf 10537312397)) (node (lf 1153027620231151792) (lf 8265105209906579554348) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 1130511268139532302) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 8560262104693537964044) (lf 3440925) (lf 3440925))) (node (node (lf 8486322024707295297670) (lf 774711505488019486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 12886376532) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 1130534359360454692) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391835) (lf 738672807629848598) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 872488965) (lf 3309929) (lf 8781695096670051434518) (lf 872488965)) (node (lf 11745468587) (lf 9297933719155262193694) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 139650057355348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143666995246) (lf 1098969578946330662) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11610988683) (lf 123156577386531) (lf 9076861030542101807152) (lf 11610988683)) (node (lf 132503030849709) (lf 783720904437121068) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973385289) (lf 1135024766727454806) (lf 5973385289) (lf 5973385289)) (node (lf 138554908754148) (lf 1071975468972752984) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 98966516703378) (lf 1080973872671359048) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1130522262853320712) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 7969876220142187741192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843393) (lf 1144013271868620828) (lf 1843393) (lf 1843393)) (node (lf 125357748953220) (lf 918834391219273774) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638257831) (lf 882786895388696596) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 8560172033800502018062) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1044925280483409956) (lf 13221601413)) (node (lf 130304007577771) (lf 918833290633904158) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513271053890756684) (lf 131954281726064) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040911023) (lf 1130534360165761072) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750407) (lf 1008900880973979692) (lf 9076861041537218084932) (lf 25840603750407)) (node (lf 8855301943827497320616) (lf 1008901985317683246) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 778315) (lf 9372081006510169096264) (lf 778315) (lf 778315)) (node (lf 1144050111280365782) (lf 1130538761970434152) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963857191810515078) (lf 819742004069253148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 100067101540396) (lf 16980123837) (lf 16980123837)) (node (lf 17248821465) (lf 698140415009931276) (lf 17248821465) (lf 17248821465)) (node (lf 1157564758318907584) (lf 8707908112678497615880) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 99517413531813) (lf 1135012669683630108) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 900815588623450158) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 882787994900324374) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 1153003977911222292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 11275624515) (lf 882796791798988838) (lf 10134610055)) (node (lf 1433647) (lf 918839887703670814) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 138550679928916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 1071964473856475204) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 96217938911367) (lf 12080930900) (lf 140753326932048) (lf 96217938911367)) (node (lf 1098981675319574692) (lf 131953610522736) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 1135024762163740756) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 5534653800828964536328) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 1134999475544096796) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 8855337969871575646252) (lf 17114325175) (lf 17114325175)) (node (lf 1089999768121016482) (lf 1071941932861472780) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3227913) (lf 1153012773467504652) (lf 3227913) (lf 3227913))) (node (node (lf 1324114368157466630) (lf 1134992876326518812) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107668906181) (lf 8855446057362144362542) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 140754333909014) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227987) (lf 1062930883168305172) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1138699) (lf 105563720015902) (lf 972874282441506864) (lf 1138699)) (node (lf 131403384938639) (lf 9298077834343338311710) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577716439) (lf 1080973874617516104) (lf 16577716439) (lf 16577716439)) (node (lf 1153054011597586608) (lf 138004279394384) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3422740499) (lf 109964049014856) (lf 9076861061328427384936) (lf 3422740499)) (node (lf 1107989974220062870) (lf 1144026466813460556) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353229) (lf 1130480481410842632) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 7969669054559328321544) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551816850382935736334) (lf 7527055294175667142684) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130522263255973902) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 9003056020057410568204) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824393) (lf 92369580621854) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 138551351476348) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 140748495478820) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539291) (lf 7969786155846221561878) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 8560172038198548529174) (lf 1106053)) (node (lf 128104447385737) (lf 1144006674933071902) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1144024268595511368) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1130511269750145062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 1080950779504255006) (lf 140749300170800) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1134993975838146590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348821) (lf 1008918479602712652) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662515) (lf 134150821412944) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 117660629778467) (lf 1153052362329145452) (lf 14161207443)) (node (lf 516139) (lf 1135024765116842070) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 747682759421771784) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529118) (lf 7969732104954111623176) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671546511) (lf 9297942725255005323292) (lf 10671546511) (lf 10671546511)) (node (lf 97926090784102505085681668) (lf 105565197287470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1071941932995690510) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 1153003977508569102) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3211631) (lf 1153055655092715542) (lf 2483134469)) (node (lf 15771984011) (lf 7379481342685233922078) (lf 15771984011) (lf 15771984011)) (node (lf 1663119) (lf 1080987067951743072) (lf 1663119) (lf 1663119)) (node (lf 140203907735783) (lf 882802294390292528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758472325) (lf 783720904101576748) (lf 1044942872669454404) (lf 13758472325)) (node (lf 132504104607919) (lf 918828893258481708) (lf 132504104607919) (lf 132504104607919)) (node (lf 729161) (lf 1135039060378615920) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 1108004263844298840) (lf 2023543) (lf 2023543))) (node (node (lf 2080563207) (lf 139646433132611) (lf 2080563207) (lf 2080563207)) (node (lf 1400987) (lf 105565197271084) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 1071941932593037320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002305) (lf 972852292208951304) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 352291) (lf 963870386285101084) (lf 352291) (lf 352291)) (node (lf 15503909065) (lf 1135007173333450798) (lf 15503909065) (lf 15503909065)) (node (lf 16577781927) (lf 972858891627593748) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 8560262105793049591822) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3416479) (lf 140748494864420) (lf 1105927)) (node (lf 97318390243469) (lf 1135006072748081182) (lf 97318390243469) (lf 97318390243469)) (node (lf 102158438002440724053245970) (lf 1080973873946427464) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946257) (lf 107762542051396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1215997190170861574) (lf 105564794544174) (lf 1098997064119550032) (lf 1215997190170861574)) (node (lf 16308936883) (lf 109963243749448) (lf 16308936883) (lf 16308936883)) (node (lf 1810635) (lf 1144026463994544204) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 1130537662727225452) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675913) (lf 7895918118056491204636) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 1144014372453990444) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130500272888872972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1153055654153191432) (lf 3219847) (lf 3219847))) (node (node (lf 125905424130181) (lf 8855337961075482624028) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745161) (lf 8265060175009817395246) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992018976014504) (lf 972862741730230294) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3293509) (lf 7969741118750436147220) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 105564056289308) (lf 8560262118987189125158) (lf 1368199)) (node (lf 61026049777679) (lf 1135012669817847838) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856315822162) (lf 1144031965311123542) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507192107185) (lf 1107993268728021060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879440525) (lf 138550545711171) (lf 9003056061838852423768) (lf 11879440525)) (node (lf 100617327796375) (lf 117660630450262) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 1144046255204073556) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 6493920521460625080328) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 864785696924467228) (lf 1269907) (lf 1269907)) (node (lf 12953575601) (lf 9298077842039919706156) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 698140415144149006) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 7969876222341210996748) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 9371909845535072895004) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1130511269615927332) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473749) (lf 8781623037976501747732) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1062931982679932950) (lf 1204359)) (node (lf 8560081976655523119240) (lf 864785697058684958) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871749) (lf 1080976072835465292) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1130522264866586662) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42333143932939) (lf 95668787241006) (lf 9002983982254581809200) (lf 42333143932939)) (node (lf 167129056133164) (lf 9371909846634584522782) (lf 167129056133164) (lf 167129056133164)) (node (lf 6510288983) (lf 117660629778516) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 17181139024) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509587) (lf 131954281152547) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564861) (lf 1144037461929738336) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 882780298318929928) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 7969741112153366380552) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302685) (lf 900818891990171676) (lf 1302685) (lf 1302685)) (node (lf 125907840344261) (lf 963869287981432878) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 1130538755930636302) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 7969741115451901263886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 792723699739787300) (lf 4630814725)) (node (lf 59926672416805) (lf 8264925058224903012382) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528078) (lf 1144046258828066928) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 972874286937866288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293049477) (lf 100067101212707) (lf 8560262135479863541828) (lf 95118293049477)) (node (lf 132503030833321) (lf 1144008874627416108) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564376776) (lf 8855355999663247949896) (lf 14564376776) (lf 14564376776)) (node (lf 140204310421719) (lf 140751984877656) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118208171532435) (lf 1135030259721961539) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 963869287847215148) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 1107970729612066824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224686305) (lf 140746615816200) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1400995) (lf 1144014371380248604) (lf 1400995) (lf 1400995)) (node (lf 1892487) (lf 105564793897006) (lf 1892487) (lf 1892487)) (node (lf 13282160193960349040712) (lf 1062934734143586324) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211569) (lf 1153051256509267982) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1153049058962374692) (lf 1543626759)) (node (lf 130303739076749) (lf 100066162016286) (lf 130303739076749) (lf 130303739076749)) (node (lf 133055269986450) (lf 963882482657837132) (lf 133055269986450) (lf 133055269986450)) (node (lf 62129856716849) (lf 972885279906660420) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222791) (lf 95668451049518) (lf 1071984262045827152) (lf 11745222791)) (node (lf 99517816152213) (lf 139650057699454) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 9298167931624653324364) (lf 1827019) (lf 1827019)) (node (lf 974953) (lf 1130537662861443182) (lf 974953) (lf 974953))) (node (node (lf 5972877321) (lf 9371657643955939688476) (lf 5972877321) (lf 5972877321)) (node (lf 8523341871) (lf 963875884916981804) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 137998105182220) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 7969660049559096819724) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 8265060165114212745244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485861384) (lf 1008901980485746734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 1130531059885998102) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 882786896194338836) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188989884648439812) (lf 963856087936163868) (lf 1153051258119880742) (lf 1188989884648439812)) (node (lf 91277957943849737030778894) (lf 8855337962174994251806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564384979) (lf 1135039059707527280) (lf 14564384979) (lf 14564384979)) (node (lf 141303419347177) (lf 140750642700356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155209) (lf 12886392899) (lf 1153051261475323992) (lf 1155209)) (node (lf 135802505322663) (lf 139650863005822) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 9298239994716249522262) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675216444) (lf 8707529810309797806088) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164998020038606868) (lf 8264916049926136627228) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197728433) (lf 1080958476085788716) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 1130494775464869902) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 1044912086343876620) (lf 3424537) (lf 3424537))) (node (node (lf 8486322024707362447522) (lf 9298239962830412316700) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1925323) (lf 139650192015486) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 1130531060825522212) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424599) (lf 1153049057888632852) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 9076770944255903072278) (lf 1335443)) (node (lf 1400875) (lf 7895981169550786134046) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 123157382692948) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1130533259983028262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797112474035109892) (lf 109962438402120) (lf 9003056039848619868208) (lf 9887797112474035109892)) (node (lf 97318524526761) (lf 9298239963929923944478) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510288981) (lf 139650862661716) (lf 6510288981) (lf 6510288981)) (node (lf 8389566549) (lf 1130531064315183192) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626117) (lf 138551351017539) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 819750801236148268) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 137997836746760) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887615) (lf 8560081958509419560968) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1581213) (lf 1008905283047260188) (lf 1581213) (lf 1581213)) (node (lf 125358017413317) (lf 1144013273076580398) (lf 125358017413317) (lf 125358017413317)) (node (lf 16040927463) (lf 747682760227078164) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 1153018271159943182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 100067639017502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 12886392916) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 1062946279485440048) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980775231620) (lf 918828892922937388) (lf 1153040265016705092) (lf 7527046286980775231620)) (node (lf 132504104607913) (lf 900815594260594734) (lf 132504104607913) (lf 132504104607913)) (node (lf 761939) (lf 9298167929425630068808) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 1071984265065775208) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782210711) (lf 6346391615862070296604) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 1144013272942362668) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 698136016963354636) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124345056) (lf 9002983960264349253640) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10773348923200854310916) (lf 963875883843239964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 1135012670891589678) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 747682760361295894) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 792724799251415078) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 1135007172259708958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327403610133) (lf 1144026467752984652) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129454063665) (lf 1130531062973005892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433743) (lf 109963243708488) (lf 1071986461069115472) (lf 1433743)) (node (lf 134702859460757) (lf 12215189588) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 9372081008709192351820) (lf 2056403) (lf 2056403)) (node (lf 958553) (lf 140754334679156) (lf 958553) (lf 958553))) (node (node (lf 729109) (lf 963862689703706652) (lf 729109) (lf 729109)) (node (lf 17114341567) (lf 1144019870012129324) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 738667310071709708) (lf 3383707) (lf 3383707))) (node (node (lf 1324083581831888902) (lf 963856087936303132) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15638143177) (lf 8855401021365870575662) (lf 15638143177) (lf 15638143177)) (node (lf 68726792478797) (lf 1130534358420930582) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244369) (lf 1153029266679037972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490004101) (lf 92369916772382) (lf 8560172052492199690288) (lf 13490004101)) (node (lf 96218744414351) (lf 7896125284738862252062) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 109964048367688) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 118755510911056) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 96766553849992) (lf 123157516910659) (lf 1153055659521900632) (lf 96766553849992)) (node (lf 1107989974220161190) (lf 112161461010508) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 9372026976508780085344) (lf 15101305037) (lf 15101305037)) (node (lf 141304224653501) (lf 6493929528659879837704) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832345237) (lf 819750800162406428) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 8855401020266358947884) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 85221681266702) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 8707836057283482812428) (lf 3473693) (lf 3473693))) (node (node (lf 97318121824421) (lf 783718704742776862) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 117660630548566) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 1098968479434702884) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440987) (lf 1153011674626949142) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1409359877) (lf 3342697) (lf 1153049058022850582) (lf 1409359877)) (node (lf 11611234443) (lf 9371720695450234617886) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464460) (lf 1008923976355545174) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503584176538450182190) (lf 1130537658029604902) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 13758472331) (lf 123156577935456) (lf 1153051258790969392) (lf 13758472331)) (node (lf 106114751783081) (lf 98967590600748) (lf 106114751783081) (lf 106114751783081)) (node (lf 729173) (lf 1144031965982212182) (lf 729173) (lf 729173)) (node (lf 1135041812513980596) (lf 1071975466825269336) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 112155823800387) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 7895990184446622285868) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 1044920334828765192) (lf 2089183) (lf 2089183)) (node (lf 9445881521099197104318) (lf 8560172030501967134728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 123158188507292) (lf 105565331357724) (lf 123158188507292) (lf 123158188507292)) (node (lf 125358017388676) (lf 100067235758126) (lf 125358017388676) (lf 125358017388676)) (node (lf 16577847527) (lf 882790749048438804) (lf 16577847527) (lf 16577847527)) (node (lf 3375405) (lf 972855590743834638) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1062939679261327396) (lf 11074183301)) (node (lf 95119232770189) (lf 98966650388510) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513271053890756680) (lf 138551351492732) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718383) (lf 1130537658700693552) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448981879698046982) (lf 1080958479508570156) (lf 1153051260133146692) (lf 9961448981879698046982)) (node (lf 1466419) (lf 1135002774884286510) (lf 1466419) (lf 1466419)) (node (lf 680011) (lf 963882476215369804) (lf 680011) (lf 680011)) (node (lf 1144050111280365750) (lf 140753058881640) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963870386419851410) (lf 864778000342958108) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 963870387358842924) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 738675560435449868) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157563658807279808) (lf 1153049057083326472) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 95119098552453) (lf 1144019868938387484) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 8855337970971087274030) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 882790749182656534) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 738671708118220820) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 711654507528044572) (lf 7969876236634862157862) (lf 11208351879)) (node (lf 26941189316623) (lf 105563720155166) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 139650191573076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 1130534361507938372) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11745222791) (lf 117659824472099) (lf 140753461166160) (lf 11745222791)) (node (lf 1098981675319574676) (lf 139650191917182) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 1144031961552699476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 7969624018563054534664) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 1144006674798854172) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 9371846803936382615596) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 792710505600253964) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 1144000075715477532) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 9298167915131978907694) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 747687708499165220) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342675) (lf 1107966880113098772) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1006739467) (lf 918821190502998046) (lf 1044931877553176624) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 9371864810638310735902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14967038103) (lf 1135017070146060360) (lf 14967038103) (lf 14967038103)) (node (lf 1990771) (lf 129752774836304) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 109964048269379) (lf 1153051262549065832) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 123156577386580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 698136016694919176) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 8707538817509052563464) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960965571011592206) (lf 783712102706954268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 9298167914032467279916) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1044920335231418382) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 9076861010750892507148) (lf 3408159) (lf 3408159))) (node (node (lf 128104984289447) (lf 963862689837924382) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 139650863104126) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 140754334023716) (lf 132507057627309) (lf 132507057627309)) (node (lf 3318163) (lf 8560081966206000955414) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 1153029266813255702) (lf 1204357)) (node (lf 128104984289417) (lf 6420241643651337650206) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947140) (lf 112162266316876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 91269867634726) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 1134993975838007326) (lf 8560262124484747264048) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1144001175227105310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106603593) (lf 1080976073640771660) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880275) (lf 138005084799056) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 117660629778499) (lf 9076897092324469669996) (lf 7748434236364146507923)) (node (lf 1007679) (lf 1144031964371599446) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 1130494775062216712) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529086) (lf 1153011673687425032) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095703) (lf 9371729701549977747484) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 900818893198131246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130534357884059662) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 738668409583337486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 1153056754604359702) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 7527055295275178770462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1958111) (lf 1135030263480287328) (lf 1958111) (lf 1958111)) (node (lf 16175194343) (lf 1130511270421233712) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611119757) (lf 98967589584931) (lf 1062957271447371844) (lf 11611119757)) (node (lf 16174686383) (lf 94569274966060) (lf 16174686383) (lf 16174686383)) (node (lf 123709622509769) (lf 1144046259633373296) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800691) (lf 1130538760896692312) (lf 8523800691) (lf 8523800691))) (node (node (lf 5838725143) (lf 1008923970718318659) (lf 5838725143) (lf 5838725143)) (node (lf 2056363) (lf 900818893063913516) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 1130534357481406472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 1044909887320621064) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 417827) (lf 1008906382558887964) (lf 417827) (lf 417827)) (node (lf 14430052487) (lf 1144014372588208174) (lf 14430052487) (lf 14430052487)) (node (lf 1892519) (lf 1130522263658627092) (lf 1892519) (lf 1892519)) (node (lf 3457327) (lf 8781623034677966864398) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 8560262117887677497380) (lf 1006706695)) (node (lf 130304007577765) (lf 1144013272002838558) (lf 130304007577765) (lf 130304007577765)) (node (lf 16309215443) (lf 1135017069474971720) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 138001863278660) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480971) (lf 900815587817930787) (lf 1108004263508508752) (lf 10671480971)) (node (lf 12282388627) (lf 12080971860) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 9298122895628379537484) (lf 2056413) (lf 2056413)) (node (lf 7986913385) (lf 1108015261108060268) (lf 7986913385) (lf 7986913385))) (node (node (lf 188437) (lf 8264852999531353325596) (lf 188437) (lf 188437)) (node (lf 16980091037) (lf 900825490133680172) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 882790748511567884) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 1153056753664835592) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 9371846795140289593372) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593321028) (lf 8855355985369596788782) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7449976939) (lf 972859991139221526) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 792714903646765076) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 105563585798172) (lf 8781623047872106397734) (lf 1122313)) (node (lf 91276186993368266130636814) (lf 1144019869072605214) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12617996333166656897046) (lf 1080987068085960800) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303419363561) (lf 1130538759554515012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171593) (lf 139650057658494) (lf 9076843038133824847960) (lf 1171593)) (node (lf 135801968418983) (lf 123158188589152) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 1144052852273938516) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 7231790284410349322248) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 7379472334386467536924) (lf 1269899) (lf 1269899)) (node (lf 141300197744817) (lf 9371864818334892130348) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 1130485979371716622) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 8560172032700990390284) (lf 3162383) (lf 3162383))) (node (node (lf 100617059360903) (lf 8855446047466539712540) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679563) (lf 12886393012) (lf 1679563) (lf 1679563)) (node (lf 139104396091627) (lf 972867689868099620) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539285) (lf 9002983966861419020308) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 140747555340310) (lf 1335431)) (node (lf 1044928033423917192) (lf 7379472335485979164702) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 1135019268364009548) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1044926383417786406) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888517) (lf 12080971939) (lf 1153040263674527792) (lf 24740957888517)) (node (lf 1369155862660497452) (lf 8855446048566051340318) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6510288983) (lf 123158187999316) (lf 6510288983) (lf 6510288983)) (node (lf 2007157) (lf 17181925456) (lf 2007157) (lf 2007157))) (node (node (lf 1946329093) (lf 131954281570416) (lf 1946329093) (lf 1946329093)) (node (lf 1548467) (lf 1135039058768003184) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 882790748243132424) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953183) (lf 7231916385199915925512) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12953313437) (lf 918833290499686428) (lf 12953313437) (lf 12953313437)) (node (lf 112713432342661) (lf 1008905284255219758) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 140747891392526) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 1153012773601722382) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 7969786163542802956324) (lf 9463472261)) (node (lf 59926672416781) (lf 8855220868584682405918) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395977) (lf 1144052855897833596) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 1130522265537675312) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479093893) (lf 105564660326444) (lf 8707836088069808390212) (lf 112710479093893)) (node (lf 12953460909) (lf 98967724818478) (lf 12953460909) (lf 12953460909)) (node (lf 123159866687688) (lf 9298077857433082495048) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421687) (lf 140754334449752) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145171) (lf 1144037459110920259) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 1008905284121002028) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 1130538755527983112) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224686273) (lf 8560262102494514708488) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1466531) (lf 900825489059938332) (lf 1466531) (lf 1466531)) (node (lf 126458200129670) (lf 963875885051199534) (lf 126458200129670) (lf 126458200129670)) (node (lf 132506789404841) (lf 1130533258775068692) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 1153052356020912142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 9076861023945032040484) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 963870386419318814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972369477) (lf 1008918478931624012) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695761) (lf 1130522266879852612) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171591) (lf 12215287971) (lf 1099005860212703312) (lf 1171591)) (node (lf 134702322573477) (lf 12886393000) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 9371954907919625748556) (lf 2056415) (lf 2056415)) (node (lf 974937) (lf 1130538762373087342) (lf 974937) (lf 974937))) (node (node (lf 729111) (lf 98967322066972) (lf 729111) (lf 729111)) (node (lf 8523341855) (lf 1008911881190768684) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 972862741059141644) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 1153002877862707212) (lf 3449251) (lf 3449251))) (node (node (lf 8412526037914533249156) (lf 8855355975473992138780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1135002771931168814) (lf 14564270277) (lf 14564270277)) (node (lf 16040943787) (lf 1062934734277804054) (lf 16040943787) (lf 16040943787)) (node (lf 3457357) (lf 7969876226739257507860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11342520455) (lf 1008892084880957468) (lf 1153052357631524902) (lf 11342520455)) (node (lf 97318524477583) (lf 9298059819944828796958) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967054551) (lf 1144046258962284656) (lf 14967054551) (lf 14967054551)) (node (lf 132507057856689) (lf 140754334285892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879424137) (lf 109963377926216) (lf 9003083083436616695896) (lf 11879424137)) (node (lf 135802505322647) (lf 918844286421270600) (lf 135802505322647) (lf 135802505322647)) (node (lf 8389369933) (lf 9372026971011221946454) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050138345532) (lf 8781316786604770230280) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164998020038606860) (lf 8855211860285916020764) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248559293) (lf 1135001672419541036) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 792718756098211854) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 1062926485121794060) (lf 3375389) (lf 3375389))) (node (node (lf 8486285992611741450374) (lf 9372026939125384740892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 109964049154120) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1062939682415673380) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539287) (lf 9076861015148939018260) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 729663413244969092) (lf 3211625) (lf 1153040261929697302) (lf 729663413244969092)) (node (lf 3154485291) (lf 8264916051025648255006) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464516) (lf 131953475846228) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438324271) (lf 1071947981182058534) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 112161461657676) (lf 1153049059767681072) (lf 9887797121270128132100)) (node (lf 106114751783085) (lf 9372026940224896368670) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288981) (lf 1008923977160851542) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 1062968269717995608) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 139650862964862) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 864786797509853228) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 972852292208517128) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106334) (lf 1153018270757289992) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843357) (lf 1080962877085319196) (lf 1843357) (lf 1843357)) (node (lf 112163609419908) (lf 105565331505198) (lf 112163609419908) (lf 112163609419908)) (node (lf 16577798375) (lf 1130494775867523092) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 882783597659455502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 1153029267752779812) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 105565197156382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078755400) (lf 117660630564950) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718439) (lf 1130533260654116912) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 963864884028997667) (lf 1153049061109858372) (lf 1171471)) (node (lf 16174686377) (lf 918829992770109486) (lf 16174686377) (lf 16174686377)) (node (lf 761931) (lf 9298239987019668127816) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 1130534363923857512) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145159) (lf 6420178592157042720796) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 105565331488812) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 698139315498287116) (lf 15101305049) (lf 15101305049)) (node (lf 1157564759124345024) (lf 9076770936559321677832) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1315106069256880132) (lf 1008911880117026844) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535120437257) (lf 1144019870146347054) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1130494776001740822) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391803) (lf 8707538824106122330132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 7969786164642314584102) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 1144014371514466334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 123157516910676) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1062957274601717828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96217938911371) (lf 112162266251299) (lf 1099008059235991632) (lf 96217938911371)) (node (lf 134702322458773) (lf 117659959361622) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1008923970718318676) (lf 1728667) (lf 1728667)) (node (lf 860249) (lf 140754334695542) (lf 860249) (lf 860249))) (node (node (lf 729097) (lf 1008898685977493532) (lf 729097) (lf 729097)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1062934733606715404) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 7969732107153134878732) (lf 3178761) (lf 3178761))) (node (node (lf 1324114368627269666) (lf 1008892084881096732) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14564270217) (lf 9298122879135705120814) (lf 14564270217) (lf 14564270217)) (node (lf 68726792478765) (lf 1130538756467507222) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293521) (lf 972858889278717972) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13490266249) (lf 98966986539038) (lf 8781532981377116962864) (lf 13490266249)) (node (lf 131403384971431) (lf 8265060166213724373022) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650899) (lf 963880284305670216) (lf 16577650899) (lf 16577650899)) (node (lf 1153054011731837104) (lf 138003205521488) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1204243) (lf 138550679928899) (lf 1153056759033544792) (lf 1204243)) (node (lf 1107989974220161174) (lf 1008918477992099916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 9372081019704308629600) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 7231799291609604079624) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 864786796436111388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 137998239399950) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 9002983962463372509196) (lf 3490077) (lf 3490077))) (node (node (lf 92919941079177) (lf 100066833711134) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 123158188687456) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823917) (lf 1130537657895387172) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473755) (lf 7231871356900223533078) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 2483101701) (lf 3244397) (lf 9076861016248450646038) (lf 2483101701)) (node (lf 15772000427) (lf 810743601041883166) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 1080981570393604182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 1130538757541249062) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112710479093899) (lf 131952670957680) (lf 9003083061446384140336) (lf 112710479093899)) (node (lf 11879702697) (lf 100067102228524) (lf 11879702697) (lf 11879702697)) (node (lf 6510288969) (lf 1080987068757049440) (lf 6510288969) (lf 6510288969)) (node (lf 138554908754100) (lf 1130534362850115672) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 98966516703364) (lf 117653516222531) (lf 98966516703364) (lf 98966516703364)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1130531058946473992) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 8707745983091911983112) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 900819991501799452) (lf 1335331) (lf 1335331)) (node (lf 1761481) (lf 963870387493060654) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 1130511268542185492) (lf 1958119) (lf 1958119)) (node (lf 3457325) (lf 1044913185855504398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 1071946878650286116) (lf 13221666949)) (node (lf 130303739125925) (lf 963869286907691038) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078755400) (lf 139650863120510) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 1107982275759226928) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215988393071165446) (lf 98967723819043) (lf 1044953867785797712) (lf 1215988393071165446)) (node (lf 1378164161560985618) (lf 1144009974139043886) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 104576584825608356753915930) (lf 1008918473160163404) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280234678) (lf 140754334580840) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870385950048390) (lf 7379409283991684235292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 1008906383632629804) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 747682759690207244) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 9076861008551869251592) (lf 3162371) (lf 3162371))) (node (node (lf 125905692598437) (lf 7527172387765978988572) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333810761) (lf 9298059828740921819182) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855486620552901755048) (lf 1130511268676403222) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178821) (lf 7969732111551181389844) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 92369916755996) (lf 972868784883367974) (lf 1171591)) (node (lf 61026184060967) (lf 963875883977457694) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400518164) (lf 1008923976489762902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312604388730732592) (lf 1098986069473263684) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745353871) (lf 123157383241824) (lf 140753998102608) (lf 11745353871)) (node (lf 1098977826827436180) (lf 109964049055816) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 1080987063388209236) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 7969633025762309292040) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 6420241642551826022428) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 918828887621337132) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130537656284774412) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 7969786150348663422988) (lf 3326217) (lf 3326217))) (node (node (lf 96218610196615) (lf 8265105201110486532124) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595131529) (lf 9371954891426951331886) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 1130494776941264932) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375445) (lf 140747421122580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9597722763) (lf 86867056287774) (lf 1062946276331094064) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 963857187447930910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577650839) (lf 1144024269400817736) (lf 16577650839) (lf 16577650839)) (node (lf 7986913395) (lf 138004547862608) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 112163072270412) (lf 1153052362060709992) (lf 12013707411)) (node (lf 516157) (lf 131952670539860) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 698139315229851656) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 8781325793804024987656) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399830) (lf 7895990175650529263644) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042086981) (lf 9371954890327439704108) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1130531059349127182) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 1153051256375050252) (lf 3440927) (lf 3440927))) (node (node (lf 128104447402121) (lf 1008898686111711262) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 109963243061320) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 792724804284579878) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375457) (lf 1153018271696814102) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p38934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182a933c457158d491e9238f0324ce40ea8a9c1ab22a549a69358ff2a4cf16641ec83af24ce11fc82191fb0d9e40e2933cff324ce3fcc1ec82ed24d249ae03c8031028e3ef2934c1ff05f230c40cd84b0a44b1e6481f87bb0b22097c9125267829e40e2932c337049d498e2cb85bca39f07641488791a39e1e42930c31104f9497e2cd81ff24970f7c92552558076495292ec3e70859496e2e385e4a3f716641ea91faa32b09bc8ca52598aa6005a92bc57300760f4492ac415073149162bb9244a4a711dc26e51978a6212ba176c59707aa465a173c2e705da0caa928c1511f7a06148f6524f87a216fa0f8c1ab03e149362cc83d1249715dc2e052498ce6411291cc5772471491e90c903aa48b0f442dd5243a436181a920c6810de21a6a91dc1a30b32076c2c8903f0cce1c342dd839f0d75486691d9218a47f1dc43be51d584460caa3e0d1d50f8148f60d1859303b548ee2cc83d5075e48ae239922aa47300fc1ed839aa46f09740ec523582e600dc8dc5233800a003408c5231a08a48be29d84b0a45348a4257522d80c648ae0a58ff2a45314ec82252278aaa18fa911d22300d94896415861aa44700747de80fd24260064910c1730231487e12f81d8a43b182490dc5550d3548660ab9038a38f0f4c8e352178d0216042ad45358a6a4856258839f095547262c091c8a427007c00d8f54a4231ff43ae520f80aa01e217dc5a300b20eba17cc2f9062e0bea906c5750b8100a60d08028a41701642cf846f075d482634d82c50c210b8e0d182e2a40f00cc902c05900f1480e069813ca40302f48ffc7950ed720d43b551fd8aa247ee23983aea3f3001c0028138a3ef001409d42e38b1a01440ed42df85c60c3c16f515380ca454a8b3c51d0c561c5a351c35f22cd1a7e5fd83311649050626384c106b61c6a09ec141001a04f2308c6a30a961a7a306c6110a9218328fac23523e721243cfc8330f3d47c62e4863ea3df0d5c17951eb8ab2005a867d1eb219e42fa8f6c0fd0275445e2a385490c7d433e36a90ce84d709ac36e9116903b1eec40e4f7b8afa44fa7bbcf7b1eee1b4c7b94f7b8dae1b547bd41b58342009411881b4a3d71b5c36990c48d8703f408e46bf8d7e154436151e9a0fe4204321907c90730c2c41c8840a3cf06ac0f9c5a503e546b61a991aca3cb13d41ce51e38b0a0e728f0c1ad043a005a8efc00f0ab509ce13987150c7d43ce36986d721e54776160832aa3b700fc08c51d9835616842ad51d790161d5a3c4c06d0f12475641f87588f5f20d43d751d38b5a07648e8c80b10291f5e3fe87d6a39f20f43d551cd907a1d5a427c84f10a21f7a8e5c695158d1f8e41d87e2a3930f748e3c03507351a1e2ad86e30d0e1372421c3db0b7520e642887b4837306848a281b88e9b210c3a688010a511d3e3a78838a38b1394374438786ea0e1a8e1c4c909b610628e0c1a103691bae36d86ea8dd31b6c37451bb8dc646ea8dfc3750ac60ed41c351bd8eca1e2a8ddc68309b900a62b28029036d46e607e8118a36f14841b0871ca36b1b8428c86b70e3546ce36e86ab0e0946c619885e30ddd1bfe37083550a2a1cac38d859d067613dc37f91af8b92047a8d5c515235546b610d8297050546ae370872b23530d5438e51a788d21fb43bf445582ba14a422a816ca34b13ec37f411f8dbe1bf437f86810af6156a08dc11b000e047a3a2c03f072d1d0e00187450e85468e295870b234344343ff476d90761db28cfc35f0e3d46762bb8394a33715940da519986b61c628cbc471075d46560d5859b03fa07ba8c9c5750b794646164832aa31f0b0417a518da31a42fc36790d0a31b1b5c8c5c6cd218d45260b09148a31303f409f471f8dc21c7a8c3c1a90082005a6c3c57d08220e52411c83d104536166c38d8509b946162c2804107311f163fe87c4a30720fc3c4478f81fe0caa3a5c74b0f1d02260b38088a293137418a81768ef745243bd518189ea45fe1f38418a2fb06f400b516da2da1dea8bdc61305051d563bd87550ffe14aa8bcc6e103e616842d2871ea2ef16940f85175835607ca8b9c103027145c610d8295050545be06f8282a2db21443ff516b84360a0a8b4d14b0a55459e370851d0c7a1c728b2c1ab0b4e07ca8b1c7c30ecb20d43b2481f906a207a8b0c6810d35457e27a8418a2bb1c943028b4ea2b713dc8acc34122af1b7c37f5155907e1f028a9c5a703e1454640f88350f85453e3ff87e990a21fa28a6c7711001452e8898800a293214442047ed8e9e1fb28a3c29d06e545163e287fd0f19450e19b91308e331b8438c51418f8220fc40b513f8b92182289ec21b04fd44ee2cb85ba8b8b151c35e45c38b86151c2e251398a5e212a418c08b0ba644c23a8c751106144961979124a26f4434420513585fa0c7c1435133835a06bc195513184360952897c6df068a1814380511d8db644723b8c8450ee144b60dd833d049d44ae244844308b944a62218468a24f176c11a512589e6176c37751238582448610d833d0655447e0ae84f302d9447627986eca23716041cd480b907a1e423a0c7411016151288bd1170e154466135911790ae1e9e41987a68f4721443d1511581fa005a889c84510854446428877aa21f21643c1c8090f054436428884e8eef022c12a4753867a0942297c7530eed14b629784b30a59442e2e8832509b9) (ReplayFast.packedGroup 6 0x16f2951c52309554a861ff91bea53f494c21c438588a60e1294ec3e7082d4a6e1ad832aa53313dc37c51d1a3c619548e85177804e45da94bc68123994a563208438a52715b41c452918a3e0d640c5400380060302947c0350aee0e62946c07d2517097442252898cce16ea940c59724d949e60d58016a4eb0b1c083527388ae32aa934c53f070d000e3b58002a4ab07ec02b8842a4a71f543e152518afa474a924c6730b85490602c883aa47714840c5522987d6022289ac357226948763a48796a43310041c35141a28246c28e8d1d1236147fe1f7842ca3c7013c91d51b38b1a07628d8c5630b5946ae2cf83aea337013c12e81d923fe03128bcc5730b7545de20091bea2bb15f41cc512780fa4496060876b0f2a0752885c5770735026604c801690a3444c3de4845818247fc0ec484384e220fe2d081ee907b169c1d7483b8b320eba22ac4e708a91876027861c906b1c8c8ae48338b1a45da414c55f2431204e02091e2902306ac8bc480f8dca442a404c331224d201e023923a8ffb191c94042738cd609ca3fdc1a123351fe636d91b08dff1bfc8d547f78a1646ca3fac577108505b60ae816c82f7057c0bd418182be06020d9c1a1036506de0d081b682df05740b7417182ba05c20b5c15d02d50e0e1ba8382870b0dd41c2438b86ea0e2a0bfc15f02fd05f60af817c83ab068c0ea41d9834607620ebc1a303ad1c1e36e87068e131b7438447058dba1c123dec6db22491bb636d86ec8ddf1b6c377470b8dba1c2a3c2c7bd0f091de63de87788f6f20243db47bb9012201a15fc7bb057d1d7e3dd875e8e931ff43a447cf90661f3a3e5c8330f951f2641d87c88f6721143d9479b908a1e6a3e6c8450f991ee642887b88e8f20a43a34219906a08623eac8350fa91d8e41f87628e7f20f439f4545902615123f9c8110a891fc64078544897f1fec25f47dd8fea12fa3edc7f7097d1ee63f884be8f6f1fe425f47b38fe612fa222c7dd08891ec63ed844486171ee4185479b8f6e0c2a15fc7b3057d1d1e3d882be84331e6c10c40038e8e000a39fc73f00051d263a48002a3fb1bc42bd921ca36f155430451b580c647f20dac56b0369459e3709166a34b1b7c8d251a98dc246a2083c165020d1a36371868c844f06b411347178dc21c5a38dc6e10e351c76370871c83df06ac0f741ed835607b20bbc16102ed07460d481d0839f06a40e741cd835207320f5c1ab03d5174637285d08dfb1b7c37e46fb8dbe1bea37cc6df0df1062e0b1818a8e031b7c380511d86664472819c0612065467e28e919e904b168c412519580ba46528b2c35b236944be37091b6a07301948b24f0389f644ba3ccc31f06320bd212ccf0304b21e6481c83d708e648a2063c0c7002d41062a0861a8f331b5c3cc4ff385a20caa12ccf030f323fcc0a790412071094e129831104b148ae262842ca41701f4060453587ae01642cf920b075e11b4211853509b94106820922387ae11c417d521f8b92181a909c57d24a9448e1ab9122a3a70f9c20e51cd8b3a484a8bbc1a304be192c8e95043a3a216b2819c1ab05e245da816c123017d3c0e78187990eba0ef481983c520720ec4816803f0736151c9398ff3207f11cc923502da4f23c0a814c8010fc321143f0475d8eba40e40ab8f029f0f46ec26e810508991d76781922b0eb91d9e0d1826503b10e261ba83888ebb3c0c3ae80450092011c7f992511f0d1d7693a875d24463c0a3aec767205a3c0c3cc875d0096012402390291fe63e1c13781f320811d763cc875d0ffa1e5c93a903f20831b34821503f8b461e648e6904105e240fc814858903b7068c0ed504586820caa820c7990da64104822868124271c3435d41f380c206ac17881f2a39b1e6436986c10d0241027dec57b24813d5606c80168ecf3c0c0ab8766955f068c90f4767a0723c0c91591cd1e06052c0a88ff31f7a018c07e91ed027e05e41ac81851f0e011c55783af076248d47aa921300fa01b43b380be955f3e1c14485a30b4e167c17a9029050a0b0412e8aaea48f018c1d7523b8b1a48da918c5630b12192c2d651cd8f320a242d482128ecf47343b3481d8ebe20742d65225903a1d7a8cfc63d233d486632885aca3f713d4943447b88f6494a81ec06323f540ee21484dc904b018c23f83ae901b186c2a28825107e20323ccd23120721e6436a90408f3348c481c87990d9e410a3ccd03b0aea1a048229219205240ec2cc924707621e6402c83af08fe3fcc02885c1040e40b42dd86412476199c81e9224a45b00fc1cd47999e0648b4924461d8346164413285c703b61e6430e5249a4323c0c81d924724d24104364904305da40e41dd9033249a49249225269a48e0ec481d8599243215d42e085bb2493492410451a38a0e468a90cd247076240ec2cc8065243207fc2e08575208249a436a9038a4d340ec92383b123f649a290ccf032076019490c503d8cce19b481e528787ce1372942c1ff00f14a0e41e8766904f20d44135281845e15a4202925aa4ff1e4414751cf8346473a93ec03100f120ae30d87998f321eec415527b830a04ea918d247076248c293cc1511f791ed642887b5061549de1d88078a4eb3fcc939c14b1e05491e9238059245a3c0a922c599248949c60788256a07b40fc2e3903ca46f068c91b526f8a2614f2936c6810d7549ae2b985c90cc2)) (q (ReplayFast.packedGroup 6 0x4baa96ec7af051d46ce113832aa213173c1135103803e01b2835c565003e20763ac8541a30606da210d103221243ec96e8421209e15042b285892365150640e901f25ba15047be9103221243ec2c485351e7e206c908906aa5d315942c4864b25d24baa976c01b220f011c0364421a206442487d910725da43ac98a921110364b74881910921f616248d885ad217615740208420a5db44249765315903a407c96e85411efa440c88490fb0b1214d479f906ba62a0114025906b21b219248a090bb26324c04875531988e60f3c41e5315a5ba14d479f854126263df240ed2dd0a6a3cfc2a08f7d003601240369315209e14d479f804925ba15047be9103221243ec2c487592422455440d90d9103a45dc2ae90bb00821b5c875842188420e6a98bc58500820e6a98ac5351e7e012496e85411efa440c88490fb0aca207486c5313803601b2988c81b25c34844036481d80361624324881d00d94b7688490fb0a6a426c79f52cf88de11b426e4541a21243ec29a8f3f0a82426e1e190d88ac30fcc1c34541a21243ec2a0904f0aca440c2c4909b0ac2484440d91b38b5a441e32490d8a13714d479f804701c63eaa2b0c5610a6a01b479f45418ac214d479f80e31f56011c03680e31f56440c88490fb0b121d5c90891071046206c84d864b0a8216b2883c5351e7e011c01c910921f6440c3ab880b25ba41ac7f7c2652365158686c910921f6006429a8f3f003e413c01090bb003a3fbc97091070ac2440c2c486490b5a20643ea843907e646141e792cea5c3161416b839d0156074296ed10921f609140fa81cd0b061b4c88352d1807e446a884c5351e7e442402492dd203d442688492e0a4cf08ac1475109a1b214d479f926726224422933c5351e7e0f041db92d121d54426884909b2206436432685351e7e01b43ac875b22aa1f5498992671ef94c4e989803d007e413c98390baa62710e41f98401217615dc946503b884a40ea557c591155d499e0718fab0a6a3cfc93393118042007485d8fef24724b3a987c5750b754c362b881b6a4cf14d479f80472212426c933910304c21d6c3d790d90c9a0a42933c5351e7e499c0365109a21214d479f9267a1b20edc1e090bb21d648e481e9266a6170fcc984c571070d4bd62c8801b25e94426881910903fa41ac29a8f3f01e23df400d92f901d63eaa8cac56f036d44268ca9108a60314d40ab8f3ea32b4c0482790d9076214d479f80f11efa006c8ca806d0eb2455498383d121754c1e2b89218a60316649808579056216f2982c3e90ba14c0e16082f6a60315e40e6803d25ff3fbc29a81511e7d465629a8f3f0096011c83591951f554bf601d910aa5c34b847f752f98b22012c97ac265249301b48eb81d8a213492488452ef876e4362973c3d50b814b8629a8f3f028a054c80f903d21d54b7629a8f3f207a4b3e0ab90eaa51b0f441cc51638b4e07ba3b0c73f0ec2025a764c7d5087114d629a91631d920f8402c903d24fa499e933901e8a6b3b240ff906b25de14d4079909b009e4b849455267828e3fba764d0fb1d92436292fc04f25193b26079909b22c61b4c88391c9217614d41da865522824b9a29ad1631d923b1c92f90fb0b12442429a9102a4bf458c079909b259e497c8358591220640f4215901f1f56014412e81d4a4bf458c1f085871d923b1c02b925f03fe4b7485d927d241a3fbc16f9267220d4b3e8b183e10a7e3b2476387930f2a460c3b592f520d6015c92f81ff25ba42ec93e904f259e3fba97ad16301e6426c2c89103207a10ac80f8fab00a2097406092e181da4b82975c02504564702967c02b036d4b363f187dca4ef160c0e751639d923b1c8759163209e00cc02c92eb25ea43ec93b906b22a64b3c2d381ef22464b340e652cfa5ea43ec9759163209e00cc87581cf259b160c3689106a4ef4be41e992f521f649dc96792cca5f7130424052f980b24bac8b1904f006601e297bc33d22614bd6975805922c6413c01983d900f14bce055841aa4ef4bac02c9163209e00cc93b52eba2c6413c10292eaa5e3015c03c52dd840a00cc02b92dca5df039c7d552eba5d643ea974d183102e16b28b1d2e922c54bb636b90faa5d30f4c97592e921f54bae36b90eaa5d300d48855163a17600b42b890eb01e6426c07380ed1f5643647be83b30456100403e9162a5cf03b47be52e5805a15c4971874b8f8e1d2c0db52df84564b7a971c45307114b8603e8f7ca59f0ec41e983d9217643ec96790d8a513165494452df8ae247048a28388a5bb166c2bc92db83e207bc0e7912303994b6618c8254a5af16140e652d5848a0732969c51724b94b4691c90baa59f16340708f7d22821954074909aa59b436485d8fab259a47462c691d0a59b03cc84d442187620f3c85d90d90c9246c220dc41b098a10821c2c02b07094b2e2d380d503dd4b262fe867484f709ec2d09174818f03f406391ec907f09ec41f5141a28245da963c44b0d12041a962c7ff0a514b0e2e692aca5830d441b952b58a521ecc40045418a824ad295fc57d257b10541ce52bb85820b6295cc5a503dd4ade111855a818b132c269842c8187031400080c2a56b098430d46f38de61842959c54f0c0d4ac628f818aa55f173c956c081044d4aae8bb8401253d4aa62b4807d004e08bc8b1c09722c60e1a953c52303394a962ca85730cc2) (q (ReplayFast.packedGroup 6 0x34fc0258aae8cfb171c3238d3d0ad600648e09183102e1e1c0d0800906260c849f68d530b3645d44558d4706ea35843a0867d0ab615d42da82db166135862c78d6105da4f42455cd3d034200241898321007e15dc16c855b0cfa22ac58987410b1e18646b086af16694fb62c485ad077a0f146a38d4f007e4c649f5cd37028a34ea9ecc313064a09549ec8aab27be34fa9f3c313064a095493c87fd27a64f349f38d3d0ad600d432385c700324fac8e053e78992136c93c8035083e0c4c19282550ffa4f4c32385c7279a4f9c2b581b527d71e2c40f93dd0bc94f9e01a8de3080a01cc55253d3a79a37c42b58d5b036a1e343e293d3006a00fc69293db82a236c29e9cd5b0032136c0b084c9083e396c2028969070e0e2c9e98d25006204446d853d3876e3a023fed27906260c9412a84db02ca13240b39187083e1ff472d8d5b080a08bc55281c116514f2e2cd81ee8ffb132426d816702ca461c20f927900660064189832504aa4f4c9e58647045e4f6c20285690ffa2c6c5b1882104be1f141c393df1a0a0edc70353df83de166c33a53db845e4f648b18e02a7b3097c54d53d3807a00cc0b38165230e07049e593d31a1e05446ce479184be1644025828f0f2207629eac47105ed4f4e1178405165149e69f293d306260c9412a81650636059c9ea93db27b249e413f53d9a79a05940b393cf27b24f7c760825f24f2384a9efd3cf27be05940b384031d02097c93c8e06a7b34f3c0b281671ab6097c93c8d3ea79b4f649e68d56a7b308ac1178dee9b0b3614130825d1c2d361626d84d10992135c6b5825f1b094f56189832504aa136c2648e3527aa350a9e9c313064a095426d84c927a638d46a193e527ab10746f0823127be100c71453d3a7ca0c6c189832504aa4f54215827d27a605940b393e727b2005a9f4ce0304ba35c29f3cd3f1a6a34f412e822d279d4f669e9822f06260c9412a93d327aa222c2a684db099210749ef93d927b94f960b2816727c14f8e8eb806ca7c306a400b53df82ca059c45a8016a7bb4f7420183ff1a8d4f766a584051c894f4e189832504aa4f540b281671aae005c0d4854d1bde08ac44593d327b2395a9edc4db099210729ecc4db09924f5c20e8398a7af0f4c1e8820ca7a70c4c1928255035237bc6ab822b09b613241bd841f27a622d29eac16502ce49e29e9c4011cf94f460ab8d4ea79f05940b388a5002d4f361168d3ca79700cc01e8cf92793054469b53c7824e05f29e2c09302dd4f0e2f485f50ab54f060968133002d4efe1108282a77b17cc2f3855aa7771a5c34c855aa77314142838c9ca76f15442a386a0a76b453429453b38b024b441cd80af815e05da9d8c4d3099a12029d7c181275345b429442a185424ea29d6c5070a12299a9d5c3b7076a3cf285bd0ab1e460f0c85b53a983ba0a029d3c3470df94dee27f937aa6a70c4418681df26a50fd625e83f508b50a1631e8281850a0c6414053a581aa18bc15382828ff3138c99d87f8a747077417c53a18c5a4e6a9cfc1dd273b1e6413f41d18af207429cdc35f0e394e1e27b9386a7330ae41518bbc83db16940f653978892041a9cac33b22ad4e4e14582170bba024c11a5391904a20f417a538f8c2a4e361a7850f0e154e2e1f78088a71315fc0e6534182124d029c3c73122ad489e2a89226a70b13bc3775383a59e12b28bdc0b722f54e0628e91a8a6ff1e0c3d447a183ba09fa0b8c7a10a5e05c29bec217051608d29bdc34722ad4de627787f8a6ef18bc06a842c88d3110c2448468897312e422e5375824211a29b9c3ef019602229b8c1e723dd4dbe2fb85eb0ab54d36285934ca6db2134986534f868a4d3a9b2c0a326c94dae10d829901aa18f41af8282a6d306ec16c53678c2a1c2a9b2c09b002d4d8e15581bb04114d8616082dca6bf133420e535d8afa0e6a9adc6a502420be29acc4f70df94d3e27b934ea6af16840f65355a21a1c2a9a9c0cd04f94d463bc87e6a69f1cb499e534d8d561c229a5c33309e6174c377534983764d149a3c6f104a14d160dd82daa6870ea42ad53418d1e0b7299fc05d002d4cf62fd9156a677212c3dd8524a67317f40558254a66f176c3de91f304654cd61a6834f14494cce1a787092663443c0c0532fa3761a82996c31f04a14cae18c8250a653022c0b844bb89d61a54376440b8976102a986c69522394c063db8858a5ff1f8c22c52ef849e087c3035293807e4572927c1210d4a0bda920ca190126252288ac1dd04f943ee2b892eaa1d700cc0e650d987b2490285dc577249d42e62ba85772171426e1ea90c0a09f016c88a50458d421a6c1609044a03f1e249754fab8a7e07627bed109065509ee02e827a9e7f007c3c493148a6b16342b286550b591086210842b0a69115e22b9292907f017441f4535a03e43ac29a8f3f1f56011c84d90bb004201b43ac876325fe05a40b98f7d00fa025420090d8a03f43ac29a8f3f1f56011c84d90bb004201b43ac918325fe407c01e930d209d407e29a8f3f25fe052c8dc901ea1d7426c85d853525de3cfa84dd2ff0a6a3cfc7d58047260243ac91c90fb2652413c00f906b21354ca697f803f260243ac2c2931ea137426c03652e3803a0eec971532780720732992c1ef224607c2991c03d0b060b5c0e7532180760e5a98fc3cf07354c761e78396a63716041ce53158aca) (ReplayFast.packedGroup 6 0x4844147806d04560edc6f591871ca14b7e0a88da89e7f006c96f4e89803600846a34e85a37a025a69ec01f003634f248dc5950b750f869f883e102ca059c48d91871ba7374c1de83c31c89374e68983b51a1d246e1f08143123633e46928d010c9608ac98a8d37a7be1e2a48dc16502ce0f141de83c31c8a39cc6a58e8104b2192c11593150f161ebc147825f1c0e06ac98c80171b8200fc0a28da08ffb36c40a28dd287c3050c1f086d70ffa353c6a586551a6e34f42b2801f281a484440d85ad0b124fc46ad47fda7e2136c264816702ca1ff48c3841902860f8474286d70b52246c32a8e891c960f8c2008cac9d13050c36b83e10ffa246c32a94149237059c0b291871ce63a04722864b1d111ff60a183e10dae1ff4a098f3e8ffb050c1f08e850dae05940b38de704b219549f88df10b1245046f183cf12361ff400b4e8587c2050c36b940f0b52136c0b281610992059c7428e731e7e379c0d49187002e392c20c83e3007a1004a028da29e7f3cfc97480471d3610ac6bc4e8582861b5c1f0940f28263a146cc8db3829636ca742c00102860f8436b940f1d0a1904a0ac16502ce06a48c38017007a3a246ce94119b3205146de4e899d12205c8aa941522ee05146cc8dc09d1348c49558e809d0b1904a09801b02ca059c2e486630b3e50443ac921122aa206c6fd81a90afe461ca0a855b1cd645dc8d884570b163a143408e88a82b05940b381a9230e005c01e8da122ee3672a08c01b25da01b40248d992821504e79f92e9008e01246cc8dd3282310ac6b2540f9a9e34dc69e8565003e2074a06c06d0092503269bc16502ce06a400b803d1a6e0514a06cd991a754c4698891b087c34fc469285890286192c1f08d0f19f2450468943e199f2050c000832502ca0c4c0b39187049e340411592e91a4a17241f0940b8cc634c21f0c57d02ca059c3058d130caa2d6c45e838f002d0f762e491d882870f8471886d707c238c41ee8143281634241e18e28a81700d471283b51c5136660b2816308e604ea0a1c3e11c620f749eb80191a86050c01a80331c4a3784714874b22ed050e1f08e3107ba00647168d431a12050c6cc806ca7af158c2b28e250082378271fc1c7049d36663ac918322aa366471291771c513666020803f1bc200a46cc414382ca058c02580491bfe36e4239814305e21b3471f43dd87ba38b28f5c16502c2046233ec16502ce47aa1eec00107c238c40b38165002e15342ab8313064a06a412781ab1bfe163433e83dd07620e6a1eece31035237840d58dff1a8600941ee8d09009641ac03643dd835206ac1ee820b112919f67148d4309b613247128419076a4504320860a883f45dc3e187d508020ed421c43e182ca059c1f0801703520c4c192824f0aae06ac1f080010ae619f420f85b90c164f5c8e1441f83520c4c192824f0aae15cc20f860b0736470aa04c0e7085919f66a181a906260c9412783e124b200040b0888b10be19f4049889707a2470a92cc16502ce4962a02c9bf022232aa57ac54f0c1d0f861f08af51a12055c71653fd82a6366257ad3fd1c4a0f8471680311b32114c6a18e29238610040398af487c316649fe8e250032350c1f08031007a34246f08e29076e4c1c3e3903d0ebe36e4024806c87c336641f08033280a34221f0d3fd000215cc02183e10b76107c00053fd800215cc9fe83db0b32107c2dd54078ae649e633085ba8cfb15cc2df841f8cda390a000d2790cfa38d46a1841f1c4a4ff40208de1046200d46848019036a1e2c3c687652422501c7188e2908060f0c04b800100d9501e1ed84db099210748ce5405a07a05146dc53fd807e366401a94051a11107e33e8d431c6a49e420f823127fa3782a02c1531c59107e33e9279083e4ff6019803d1a124f360a88d98883f132426d837b083e19f46a18e35080a15a493c801906260c9412a93cd1a1237842028569036a1e343e2838727f70edc71453cd9bc200640188d9902c247043c687c527fa0e2a33ec67d24f2501c690803306260c9412a94051cae355c9e68e7d0992136c20f840127f5501e33e9279280a395c00c8d57280e37bc01e9402a80f43ec3c687c5280e4c1c73e5407876e39f2a02c035007e3484a01c1511b594ff60888968a7e701f404b467d86260c9412a92790cfa4fcc9f893fd09b6132401a841f006a08bc9ee93faa80305849ffc96902222d7a9fdc03100660c4c19093faa7fb136c18984c9064233e401a80330062107c9e693dd27f70b6459453f9a53e0e1a9f9d3f30cf94fde0a88da2a7eb055c75553f380ce4fc621580f4a7df054c73953ed870e4f9e3e0806ca5531014954467d864a0c6c33e93d381aa0a0a6b0d1830f5922ae4558041006a3402455cd0f0066378a3fec03f0f2305446c9467da4f20c4c19282550ffa4f349e9864727ce19f468088ab0f223772455c7fd27ce19f46808313064a095493c93d30c8e4f344558d6104254f7e3d78292a7b314249d74d6182ae052c6f3903d1b6522ae9ef8aaa8cfb15ac33e93e706260c9412a92790ffa4f4c32385c7279a06d43c5881f0bca100c689867d06260c9412a92790ffa4f4c2e393cd0c8e15ac0da878b103e179420193dd24f200fc3a0c1511b4119f69f38313064a095493c87fd27a6191c9e684c909a2136c26b880f003234f467c856b23821e1c40593d90cfa)))) (q (q (ReplayFast.packedGroup 6 0xc4c19082d900ea2b1248dc15b12361eb2227c15b0f5a113c48dc1ab02ca059c45ec073002d22ce98a88a5a5ba1e2a227c7ad064a0c6c22748619a9608ac12c4835964e351a3d6c96706260c9448d824f0f5a056c0a18001063609f45ab88611b0a22944658025045622f498a878b0f1a1d943e2883522ee4fa241ac57d006a1e4403b839907e64fcc01a92591a6a15f41e988b3106a198c6c748bd9afa097470748358b92182431f88bd0caa10d441a8ebc9197377412e8d68914b15cc5ad926a90c32d5c18d832504fa0c4c48d824f02b6058454d854d114a218404988cb16b7471c8e14a9b8f5a050c5ab831b064a09f4189891b049e056c00084db02ca13240b38d3508322d6c00b8b5d153608ac6f183b51bd52a6e0398a9a96bb136c2688b5c9a6b05940b38035002d2d6e18d832504fa056c0b2816716b6005a5aed26b08592d6e03a807315692d5e19283131236093c3d6815b0286000426d816509a213240b38d3f1a6a10b45ad8017006a10646a38b5724d647446a94b5b8002134426d815b0f5a0c6c192827d1236050c69f8d3504ba10b4189824f0a9a223403b88c9238e2d5e26d84c90832351c93583b51aa52c9e1158de29237056c0b281671235259e073815a8f5b056c0b281670f5a246e0d488ab8066005a3d6ce071a96056c0a1832506260c6c12782590456039c13e8d7504ba2a6c03993ce8f5710ac13f479182ca059c445801687c3035407a43858ae6198448d415b87c20e140ad8d1d0f22059c0b281ab002e00fc6d481451b964c640a98e908f23050c1f0815b1a3a0e14728816702ca06ac00b80191aa639e43c88deb007a4b7a3c8c3b72289056e1c28001064a0c4c2b9815b0b92198495281f9049e182c92291c2889f458c965828282b700042b983850b4e056c1d8844f0cda16ea227c79102b634c473583b71d19060e0c18e4b076e39ca0c1c3bb078239120adc00102b60f540c1844f0cda4fd2227c18302b60f549e8818302b60f5422781571ce5113e0c1815b07aa136c264879108320e145938143064a0c4c20081571d36193457c81f9049e379c1158b628307056c1ea84db09921e4420c80010ae60e142d38325062634643d58d310daa16f469481f90de2093c306415b89b613243c88419028600040ad8cf91a263494687864d08021eac656415b89a2136c216838502b607e4965415b8286134426d842d016e058c1c2883d09921e4420c8165064a056c18981610636093c96587ad024240f4412871f27a204e40ee88ab0456259c5078b5716ba13c436e93350a1e060c59383fb0efa3cfc20087b3089e39ca593c1571c9522ae0ab8de68f5b134426d842d0f5a22ac0a58d3a915708ac6d947ad816e058c18d8321141e035481c82f70d6e1a945ae850f26651e46000816702ca0e140d5801702860c941898321230e0f4401f824f0f5a22ac16c93c9164e08ac3c84b1982ae368a411c5a7104603548ba48ab828600041c28313064a059c0b29187049e1eb426884db085a059c0b281ab002e00fc4558da127de40f40a28dc09157059c0b281ab002e00fc1e080d520724fdc411c31b06420bb481e82f68f5b059c0b281ab002e00fc8c3837b19f2344c69288ab0c9a08ac189832105b22cc43d5c66d1a610e160a1832502ca0c6c0b38eb5070a33e46898d0516324fc413f8d2504be16443268b5b230e3404012822b051e1eb43d59183104641048e04b5b9a2633e426d831b09920c8420c8d0f0766100468c82ed207a0bf45cd4b19a7e20e146828d1319f23ad40a1832502ca0c4c18d816704fe349412f864d16b6461c1e8824f1a0208ac58c4b5b9a2633e426d84c90832343c2008ab7177216e45e347fd82a6382a1c2c1431d6a00042b984db064a059418984c902ce0e1469f804b0ffa2d6c20c8e8900da1d5c4058aaf1c2e356a5adc7fd070a34fc025814302ca059c8c393f11a7a356c03691d7155d1ff61c28d4b1d6a0edc1e08d471a9e48e481e93ea870b3ad42cc838516b61ff470383c11c1648e481e8d95028a36d23fec3851d6a16645ad93f11d963a041e08e9b247240f43fe4ecb8096006c0a1825f0b222abc3c991831d9619348e74ecb82ce05948c38259045606ca5adc3b10286000426d84c908322d6c76592950096097c55787930f2a460c3d7917924ce0edc87d8258a4cf39146f1864d24cd45e60b281670352005c01e91790cda1d041db8e6aa2f30ec48bc52959c0e0edc7014ecb9d020edc72d4b5b800215cc19281650626059c2e486610c1616fc12781bd27c10e160a18eb5000215cc26d832502ca0c4c264816716b610641c28e178b921984305824f0352005c0de92a4870b006c2cc816502ce385c0d48017007a4f7c025806d0eb21d5c3ad915510161f545578e811cb636c42008457070a3b2c74d83d5252a4c3a9efce1702ce05940d48017007a4ba66ca814502a636d481e8e0a9c2f006c70b8e071c0637748a2d0fb228a4c1a70bc01b009601b43ac87572306202c5578df121f6396a5adc1431d6a000419281650626059c8c383d1049e4fc470b804b16b5385e0b38165230e4ba45adce071c2e3774326822b16b619b471052e9803601b43ab880b02ce05948c38aaf1be208ac1048aa29d6b0f840a18d531a3a39e470792e927e23ad2974c04b003605940b3864d04be2abc3ca87970f5e) (q (ReplayFast.packedGroup 6 0x54ca088e4a8713019c0008d3f07120ec49098dd3071234fc00083b1242639441db8e7887130e243ae8e0f009634fc71887411ca20084000816102ce1f1c002805f0ac235f40368deb0eb21d5c1269155101602d491b83f324d11f1e1c48d3f02ca059c3e38deb035200e400b47c79a7e1d741c48e0f00961f1a3aec3891a7e1d7469e47c78ac21d7601b92de8ac31d047288571004205840b3806d0f121d6411491550ac202d23a0c0010a6b15f401d92bc871334fc033800102c2059c1c485350032008400f8da1016a09343ae4535871234fc29a8741103a34f401d8e448e8334fc29a87411a7a00ec01b80391c4a396c32587c68e830e2429a87fd02ca059c3a0918704b23a047148e070aca1fea3a0c7411c491ff6022806500be38a44038e068a6b14d41c487fd103b381c0258e290856201e6ba93e3100d1ff629a837b07121d0471447fb809620ca3a0c0671d0216243258e0700962a6a29acd3f1a7a00dc3a083899a7e355c29a803b006e00e43fd881d0caa0e2421587c70ffa48c49ed47fd800a206c908806d009205446c88d9916311f1e6f18d9d0aca396c2c485ad0053205c8c18028871300ec01c83891bc635c42b287fc871319540028039006e0e240b187c722aa1d7c40b806d2362011c024858b1aca362c17891f88713158c32a838919f21d640368047009212746b28d991af133e62b1918319f2206c908806d008e06dc6b44cf9a306158c67c81b71b2533e68d8858b2462460c2b1800108ae06dc6f88df91bea1724340857b23b1207669f8d570a6a00e46f093d701c635bc3fec047103a01b23fdcd3f0a6a00dc0028d570ff601b402580491b2a36d46cc87fc8ff734fc29a80390076355c908881b19f2378c6f08ddd0ac619542c685ac8a6b355c69f800102ca059c69e87fb07e6105429a8db300da1d643ab9155101636b48df8de31c0606a4403801700be36026d9c16502ce011402580170352377229acd3f1aae1fec69e8dc1000210541f987592422455440d8dad237e14d470147fb9a7a355c69f816102ce02d41148db30ff61e349088dc180da012c02380e31ad536ce000816702c202d412682291a7a37846ee865500961634430806d1be21d5c908880b1036201c8d88db29aaf34fc03380010032008400f8d3d257e355a6d9c42b1b01355e6ab8de29b5b0fcc20a8e29237e38926c7c16102ce363a6d4c2290169368620a8e449b0305840b38d711b0235a26c7c0190042007c7128de11b0310546adc24d0169355e1088b5a9aa7135c6a5811e89af134418d832109ae1a34378871a9a97172438686630c7d351e2c88aaf03b209946b74d3f80ce050c02f80f49a7745a43774b5b80722d6a69ac4db09a210b2690c59b0b7919a6020866896b715fc12681cc915703b40a14669848e4e22074c0310231025604a87650eb5000673e80e9000203b46ab40e98002355c69d803b01d236044558def1a42007c0238b5b1a7a384c69a806d25f241ac7608eb10cd249125adc8ab1bde348400f8e3501d236040238b5b00da1d5c40580011aae0c9469d803b063634f4709827d0412478c12e8ab507a23ac269ec16502ce06ac03280169a7722ac6f78e570992136c20b80e91b0200046ab816102ce34ec69083b7008e1e2411480b5006e500a69dc325062605840b3802f01de094405a47898ae200b43c491c0915700046ab816502ce06a401c801700c601644558d209a6b34845adc3c3076e0f045ad8eb11cae3a5c6e79239028a36b22a1c03927c903a600080e31aad00060748d210a863604045800100b622aa000c0eb000103a62a18d81011603a25abc5910c922b4e1da91408a87022c2a18d2100b203cc00045438116150c569806502852b4e05b84db09a210b42a1801b01162b4c5ab81f503fa4bb46f78eb119f31d645aec5650a812d5e42180611155150e0458ad325da475c2a14ad389b6132420e83b107860edc758919d1cad150e03e80471c2621147608b5d1b9e068c00d84db0992022c20e831b06424bb43ac875722aa460c5ab825d1c6a167c0ed82e30a863ac43a1866901f236b41798cf91bde080c85d8ad30802395a67cc4db0992022c20e9307232a395c85c803f25192d76709801b008e2d6c97687590eae45545ae880b03b52d7629f858d0b263ac4763882507a2486472b4b5b87860f04758903d1d2d2116132859110892d5e40581d4964f143c0c040e980a603a40004aaba4a60e1a553c03d27c92a962af85ac9537374c9888e4492cf38a47408aaf1c0d246e27983330ddd22f603291629157052c6e74835828620d40678cfc90c3097c93f8aae906b34240a180651a0a33e403e804504ba44923d6c3fb0f711e462b985be889f163492f415b809e4a2a0a1c15b0f5a06ac0b281671156113c0a187ad1236056c0d58d351c8a136c2648419064a0c4c12788610f222a9403a8aa306fa2a9a227c15b0f5a06ac0b28167117a050c54d86550f5a056c0d58d35089e16840f78967064a05941898167002e00cc1278aab255600cc41a807515452aae32a83b50c5e20d45554a9b80021eb426d84c902b606ac69a8419089e4a940a18967064a059418981671ca2100400b80330062093c6f58da9045650024b3c44f0002246c4b392a51aa5259e3d6891b02b606ac0b28167115606ac69a8d47076a05940b380170062) (ReplayFast.packedGroup 6 0x12dc1fa4dcb809e4bd26a3c5811a8d37061a693669a7f0f9c69f48ef8a0a23ba6dec50d278d36e615893389b6b0cf49a24db380ca4b2a6d8c05b24f536b60258fee9b5300949834da1809e48da3d8c3790f6111161bc8444857f069c15f4747834e1d1a10cc1a5043136761978d689acb143c6b24d998a2649726cac5131a091ff619987fc9b2713d48e94d4b8b3a352a6c8c29f26a5115e01584569b1f01548f64d8b807e4c7a6c2c6cd21e5350e28f8d429b0316042294d7d80824b5a6bcc33b270d35d627f93a69ae30f7c947483d80ca20f26b7c34f222244342878d6502fe1a9409084809ad7138c219852a9ad313c49e24d65869e1c226abc33309e61dc4889816d268244726a9c4eb02220ccc0b64d5183ba47ba6a7c51506b61c6a6a3c39509fa4eca6a1c35d01be062a69fd2510831208e16188229a6b1ca48d44d2d8a3a0d84069871f104a1d2a694c33d02c2029c89184c702ed349628284e70a51343e6a88d4f09b9342609a92909a0b13d429e4d01a34e05fa67fc319061a0aac1284cfd885a131429e4cf98a1a049c0bf4b198a121b7429591a30ffe184c88891ad016e0602557c3e709f6181420e4a9b8a52259e8d0870891df121489448cd86ae4452465c52106c21c6a464c62b225d20d618f830f03760942411c27f050601fc99f481d867a4cb416d4807867a06ec99693448ffb13cc0b747c782de1de442686ee8f2f01748f34789807e4d723aec60523491d563aa81808e970d8491d4411881a104426e4453807e0e721c2c577238d0bb62cb85c0851f01548c440458af6490a014d04303b1006600084db064a0594268831b02ce011400c8029106a342468c838519fa344c14792571a1e0ecc3a58d0504fa09743ae845311920bb400b4453808a0064014828f106a000492b831b070a0c943a5827d1a1233f4682825d0eba47ac6878d1902ca059c67f8453119a0e8c00b475d89b613443ae842c8e97006402280291a32344c14788350002495c68783b31a7a1e5c01b8d0125ca33fa147c019008a00a468c8d131a3a0efc6848655070a33f441a800102c2059c3a58d3d1a0a09748e891e31a1e1e5420a87af016a08a4147474b9a32344c68e83bf106a00ec1f187c6870b01140148788830715c41c24019803200a602c88aa803301140c183b1079e343c1ea8d1d0ffa34f441a803719fe00e46808d090032349401492308033011441a81830ffa34f4052816500ca06ac9b2800107620f3c68783d51a3a158c00c803719fe00e4680874b1a5215ec2e4940b0c151ff61e78d0f07aa34746848d130caa0ec4682858d23a246c467e8815101610ac682858d1a1234940dbc25f03ad060e022883501c6011400081b7030634720dbc045106a00049098dd3008a20d400081b71a3a038c0c141b7808a000441a8d132426343c6848655036e34f468280e323a233f20dbc563000a06dc40b92310b5a34942c591ab08e234b23e3c83506260c8401b803905b2084c56241b7a306158c00c8039036e34021c2c02d07091d2e3a584568f13038c41a456d81da08221c4c02d0ae24702022c3890002136c26880450286017c176c823085901160718045076200041c481838b3215cc93c8d34808b34fc07181831a7a011402580471ad5011618d81831a7a0c9413e82ed02ce05940228017035219f469f83890002495c3fe856d1ae2380c6f1825d003e2324036839f0eae39ac40591cd246e164c731456d83520e240009257030634f4176802100da1d643ab9155101615b43c483f326120e1c4658faa8f13060c69e83890002495c0d4856d004201b43ab880b05da05840b380b504521e2446581d48adb05840b38ddd103a201c3c440459a7e0e240009257030634f4176816102ce0114031805f104636143fe824d016a0fcc477802100da1d643ab915510160e1c2b6853f0f8e076471048ef829636f22b6c021070e14fc2b681d91c35208e2cc85730cc20e8c2dd47fd90461ff4722896700424f8a411c16102ce37c472d801f0f1201b41148759016a455498547fd82c2059c32687fd045202d41f9881d155e3b243ca481d9bba380c00f93e726111ff64308ddd0f12380a3cbc1f916b50e160dc838685db1e5c1d882ed00be35bc0c18d3d1bfe012c1c48001070a38e46a382650f2a1dac3fe920b1a851ff692b93fb1c491e5e176805f1ade060c69e8dff00960e2400087fd1c5a0f541c28e3925ea351c6a187971b1e4b823fec2ed00c62072176c1831a7a0e24000816502ce050c00b92571c4a4fec17687fc903b05346dc480787e636a23fece2d23d64ff2176c31b06420bb481e83d505fa23ba3aec599000a050c192831b0ffa10ac13e4183800a050c01b818327991d0607181428ac3035413e4183800a050c1c4800109b613442cc875d03060f54a0387408307012c2cc8039006e00ec00c80050002060c2b088071b2601b43c487590eae08a48aa880b26122abc1f9926b1b61201e01d8183009600e400c800100da1d643ab915510162abc40392e3070e379c74d83f30f1208a493548078072000429f857103b237c412d87fd801215cc18984c90b9219842ad863f1aa6181c05886088ebb05443ae47c78cda47f23aec389000a050c3ae8001006e2c642cc800509b613441ea9407104610b23aec389000a050c01b92e88e83038c21645619b3a))) (q (ReplayFast.packedGroup 6 0x143c1a7817e964f0d3c5935477806a106aa3ac4a5093a32caa39c62f24b951c62f18ccaa8df148406f946d87ce18f4216409f8442027c914546b8af215d416f54698c2602dc1405467a2a60a02a32c5550a9e1b029cdc57b0c111c669cd87190a32518e2d286c0a8ab1c34a2a546184424e2aa2fc1ad035609faa24c1e726e2016c1404f559eaa5122a2ec7510cb1516e28c871ea6634e341a7850f2661516616c942b03994fde9fb870aa3ab1b948ea54578e1a0caca2ac27705e9514e31a863b0ab5514607e82dca89f15cc2de854f0c115136098812b002d512e030827ca8930a049df81e7002d3a063718e80a88f00dc01c82de83e30a0c13e85a103e144260429108a88b11fc3a55443893a335a057c4fd067e02baa20c3e70c5610b2a1fc5b90cf150f634085c50d3550ee22484dca5230cfc08a9290a87344443d1817b04ce04840e982f29bdf074c6f75437a3761a6aa1ac1a9035e0b6aa19c68f021244aa9a1c42d07da4d0a993d42b264e0b62a18c3e9083950be347928ea49f143c1a7924ea85b210425d524fa2224434927542b85b2160c16e542986b20bd2a13c063027d50962c1869aa7e30f9c216862127e1385e1608e16a84744446de53858a1a122c9c253ef87ce4fbaa10c2db0afe410aa0fc3310975507624d837d08b212f4203541b8416084c02b9174a8330fa4195541785b60b7401e941582020462a09c4fb0bf21c02a08c0110231503e9a688590f0633e2a06d1c30469502e09a936ca80f146c0c551198c2a0d3488c8dc0a80b13b4088849d08bd12e63b78773221a1f8c25c870aa80716ac32f540182224cb29fec5a30d794fee39293d127014fde2978858a7eb0d543948372a7d70d2c1a68a92a3670d549f5408789b2021c1f691b2a7e310b4313855b27864fbe2c08416a7d71ca493f533f8b2a4cfa9f4c4431a03143468053d18c624f429f3c4ed022205b299ac1b126690b3e18f82cf04a14f9619e825305ae05da9f1c8cb225e167408f53e1867a0b5c1268176a6574cac1b953df822244aa9edc1211a8502b619e81c701594c2619e81c726114f5e28e871d0e3618c471253d18c6e4eea9e7c33d0d32180437d53cd8a1e0d3c16082f526da49a6352812124d14f2627586e8a78f0ccc88f53c58d1e0b6a9d9c5d30dd14e9e2cd8212a7134dbc9c3cfef0ab54e162218d00850f18f41435267869e143c933938ca6eb1aac62f510f869e443a9b6c2c105e54d9e258837d21694d7e258908ea6a70df48514ecb86663b2a3e3c33309e61f1a9a2c1491de547468e887fca66f0cf499b53418b5e156a99fc5970e3d4ce618f824ea66f07242ba82daa66b042416c53338b2e1af2996c333223e1de49b6531f869a4d3298cc2cd06554c56425852f1aa54c4680b814b1e714c2e96b8055027d4c26017824ea21f086c13e913d016e184c8878b26903b072440e53078dc6156a887d10f27194bd61bd845aa5d3142c6e052e58536086c95f52e386ba44826e9c5f71ba54afe1ae92be815b02b412752cb8a2e0d6c35b92caa5c313bc20186ee816702cc96fc4fd23a53b2e88f911d02123b2a96ec27105e94496290836122494b5e16180fd05b14b5635b871ea59718ac38f52bf8c5e45ba935c61324d537ae19e8deb05b14af60dd82ad04a54ade2fe8252a5571c049dd82231fdd4a961f686310ba14a563529374a523070416c528f83620b6a894c6a5233d449689491251c594a363529166a517493420d527f8c56484293dc51d24b949e62fc91a4a4d702dc92e4823862e0c7c41152699aca499e887817ea49f3594927817ea4b3147c31780df24b9495e0d78faaa4a718b4897525183d244f28bdd38d22f62c9a921c4c126bd48ee372821f065548e630980b725a548de3098674a433176c10b82329e7f02cc79f52118a3a1c728fec68f1b6947ae27986eea3cf0af43da4f5581ba3d528ebc1650586448206dc4f3066647440b640d781b6035a057c115015d474689c911ca3871e7c3ba51a7899a383a8d1c69b05b5462612b8671049d461e03081eea2f31a6c16e5151a2a217928b8c7a30edd45a60898115002d458e18f827ea28b17241285141867a0c7c166824ea25307cc408805d0e95449613d881100c2062a88ac35b0a3a1c6a879c31f06220c9475850bb863e0c4416d40d781ae005a85ccc5f024e2942835c2c50d19410e16d82dd007a07325b0c5db16c1410627784f3139940ce10d80df1a8645c481982869fdf0fb42e84fab8586005a79fc4fd02ed3b2e34782e09c4b1ad471243e987d20fac1134ec78b461b02760c35f0dc21ad43578eb09d6b00ec1f14eb1a2664adc1954e9b82e6094a74bc39d07c53a261af916a9d030b141954e7d8a96151c3604e639bd60b8272dc81f0f15395e1959133043e156a728c061102139160e482529c73004409f4e35810a089a718c1c704a538b629083610e3d38a631c855a9c4b1abc2ad4e1b843e4c1270bc3590655384e15681bb106a0b62707c21f0ba1382e01c92d49c0f14340bf4e038bb24e126ffc1c3042537e611088cc9beb086c3a94df19afa073401983e29bdf184c1344deb863e095a6f3c5cd0655378e31086270ab537860dd82129bbb145c2164dd3867a0a6c0e4821b04a1188e31186290ab5373e199933699fb1b748d14aa58a2633f2422c04f108912de2c68aa487eb) (q (ReplayFast.packedGroup 6 0x61408355078b021a6aa82c33d007600fc73154ff8b1216b2a7bc675083616e49264f5f875e15442264ec78ab61a6c0d482de88ef11dc81d4e9b80b601749b6479789ca138c6444085810a063419f81610e421ca4315851d0a461e5c92e8f5f0ce610b426283ed07de0a9c15882b7044e48548d1950f22d20eac1d184a31d8e0d243888e9b29ee142429487ff222205fc0938c36a9ef296c52c842f23193b1e38f8e811d8d3d7e3cb851d0c5610b426283ef0e521c84042951329ee148c90a925d1d36063419f91a32a2205dca8380a101da40e4a7f83971ebd53de19f80a702ee44b40d695109ebf128ca7b8f5f2a0a419c5cb5515a2663eae7d5832aa9ef3e4ca7b8fc921163c4c82b801d25f1544e28e842d07de131419f91a32a2205dc053950eaa2345a402c817301e9543e19f851d02ee4c9c050831705860b1438f80170b460eac360550786be467ca838282a0cf098412e9066aa1b523ca2392090af615d433a550b84ca422aa84c5510a8e1a6a8d1c1a9035e468a059c5fd0165541e18f94faaa0b4f64a81c34b172d53de83d8f13076e41ca7afce9b14b628345328a5d0d2a178c9bc89f9108e2124a7f87e30f9e2964217941c8f2f1e5c1af8349016e02140c6833f02c21c84394862b0a3a1b8407180eb019e032c0738f5f015e0f9c27e841d083213740bb935d022645a41cf855908993d7e2518f5ea34715642a691a29ebf3a6c9ec8f5f10f245a27afce9b27b2148c81c921529ee3d7c5118a5914b610bc82f825f21853d7e83d8f5f1e2653e48fc839720e60edc2008a68a9ef53fca7b8a22a9ff16e4106881307c540be7af8231205d1e5e075833f0dc2058489980d501c6033c06580e722d205dc26f84a30c56147438f80850f2e0cfc3708161226602dc0c687210e5253ec161801729fe070410454ff956653de4fc8f5586964f6224fc49f092a31d274dc4e509c613846614175892a29ca042c62b0a3a0d6c0b0833f0dc20b04195808529ee05d421683ed05620a9c1134175810a53dc28e862b0e420d6c38f94ff0d6a1abc19f86e102c244cc160832b2a06044c7aa8175044e38949b781c91d3505d619f86e102c20d6c28e862b0e42540c089871f0d5e4b2c22682c106560fb40ba5501858253eaa7bc3ef2a0102160b0833f0dc20d6c160832b0e4253fca818085019e53daa81c33f06b60b04315851d29f61c7a043c177002e130c083408581aa18ac28e835b0e3e1abc965872102c20cfc37082c10656540c089844d010a089c04381758b9a05d4407550385820cfca7d55018c56147421654ff8e420cfc315851d06b61c7c160811529f553f678981511f9153ee16e868122f153e67fd8f13028a3f22a7bc11323c153d63dd852ca2f350ac8bc54f38a0a1192a78cb1706622ed271cc00b1c7153be5758331154153b60dd92d6a9bf2b8c25d8aeaa2f74434888821b05320d5c8bd54038862500aa59d4b326f935a604985dd1ad1533e1a58cf8a8bb517442b485190a22b228e1c1e90c760a0288fd2192386447aa59d4b30f392146a6f86a3056606440ca8c2514822e3c4ca834b10a22faa8f5c3330ee2444c3fe91eb0116533a428d1652582307419d833719f2309c59788510ef953ae6e091371c05537e5f582b325820d44187833b06720cdc0c88c25185226545208c2729be2cba2b0c1dd0ac153a689b86eea9bf493ca6f411f89fe047aa73c573227d1a762c1869ca99b53346134f7d80220b1c7be54e58956423aa71c64f210953860ae815f128d537e42087bc9e7f0d0c79f517380c245caa50c357294153768888cf8a0b3099482c54db807a093a09ac1351a85536622384dc8d0f168c34354d7869e31aaa07c34f281d49a61ab81dd069e143c6a8926905e952fe89f85c9297d51c65b08ccd16fa17746794b61a8e217645b05471a8e22dea3aec3450eb953561a2832aa68316d49a054d38afe181aa68c35b0a3a532c318871ea7c70d8437081632266455c2f793e2a99f174c12954cd8d2a3052a65c51d0ab6389431b871ea93f0a5c1a98337293d532616482f4852b0a540ee8357221d48ae260922aa98f112c34654c58dc60b2c19554c38b560df41e354c1a22244348bd54ab835206ac105430986120af4a5554bf8a8e18fa138c3e704e210b2a5ec5b90cf5451e1a99146a5ab0d6c96a54bb8b32156aa5cc4fb0bf2474aa5bc44308b552d639088c8a96744346e04d69a6fa470c6b454b18d024edc35e513583ba44d2a57c1dd119a0a04a2ac31f28a952b61ab81dd053a52b43c188591aca4e343528613273952b614e834f0a1e2c9c0bf80b7024252b4466516382fa04849d18d510e1a458aa56c31f1aa1442631782a084f309e488454ab85ea52a60e98268a947093c2bf94a2a94f0b9413e54a5858e0caa0e7c251007215e40e74e898c7a3a22a51c033039d5286888910d249e0c7c8bd549f843620c4429877d22f552762bc8252a93719143775439869650e2418c33309e61dc48898830a2f70d3c8bd48318ffa20c437754998ee205b2a4bc2a506a60dcaa4ac00b044d524e2ba869ca9230954128803924ed523e01c803705b138a69c580168c6718cc714548d8b72084aa45c34128421c02a44c03f05b1521e8dc9458a90b0d049dd948385ba00f416d548180620822a3fc17316b60b7aa3ec173264d51ee39286a2a8f3) (ReplayFast.packedGroup 6 0x32c071916902ed3e9e1a086f1286a19b406280f502e651fc16e85a3058a4ef27c6c5e90a46105482184ff02c20d0436f86752ae616642ba86971f1a033c06580e3207605dc0809169089a548c1cf85c09f1b17a42918415208613fcab986750aea1664abf86970682566404280f502e64c9c16c95230b7207e49dd92ab07da17446ee83190946491c35d918f29f22e5c8338f8d04be3e9a821c19d0a3e034c07a842d2b3a0fb4004944727761bc42cc86749b67148c39c480f8a3e034c92e45e9882a10a629180850e71105621485d3003219b420a80cf01aa02dc0c8872f066a5664042819506d2203c2f48e351d02410c0ca821129be02dc19a84a31b664e1c55f504383565542407caf51d8e203c90d83af20864e1e8c792c388fe4db2407c8bd101e37fcab45043aaaa128c4fb4de79e360ed47974db3842202dc25192c326da27da407caf50ba600640f791751bfe0b046f3860e88531054214880f01c653da407c4290cea166420a833501c619d41c8841b2a4616d49169387262e0b62214c6750b32105405b81910e5e0cd404284290b7216cc1cf8db32afe410c3479281066a06541b482f509463b1cac494232b4214a4505957b100110a633a8599082a033c1d78429084a032c06a80b703221cbc19a80850a46038c0ca81432a1a548c2da9387286e070400b84490a02203c81d557b8ee2355cacf543785b61404a1b550d8b320cd42e095470582523e2518abea75f0b6c96882d8a58736c407e80070586516220ac3352b3255e407a8369275e174c3368019291e0f9c04e80a50bd217d420a8ddd075a0f8c41e82812585523e9d7866d032a03d439783352b32523c90dd21b07c5523eac78af5075e3774a86959aa75f065407a922b0e5e0cd433a8599275e16e42da957f291e0e6c94e958f2a3655ec1d74f93aa163e347d3825f1f25542e833950b20ad568629488012226258c4d5952d86621bb29d7c675249a4a74a8680b5282254b255fc19529be27deaca8abf13ee0d3c9d7559f9b3a29eaacec19d0a3e4974216959b87de02d2accc5232429565e197816eab2b141c2848a04ab2727dc29491a12719564618682f6a79b25749e68932aadb0cbcab643adaa2a3a041d691deab1f002c00280b4ab1b12544a1558b9b3a2cda8d3d1a70bf619d2ac4c5070a1214145465587a2724de2ac2c06123d9560e3b887fd01160cf412a831f1aad1dde6ab87fd063e1ddaac0d5230b81469e19e866d2abe469c39c5579899e136421651a78cce48ac2cc866d2af2469ca9c547f867e19c42f985e70de251fca1a906b0422550e2d3855aa43715f4409839d2436550aabfc1af270d55f67408de2aa9b37741d75391a34655340319391025e005cabdc3ef1bb94e1e18f82c5270d55c626e95390d2e55c2112c2250ba15416a828396a713156c10f9388aaf317ec19e86730b3210b4aaf84c507da54e2abbc547075d55d6197816caae70d04380496792ce14aa9aad3550ffd54ee18b830d05b54fbe1a086210c4e0f9c27d94132a624fbca9d839aaae30054226555f8352557aa9bd5370e7155be27f8700aa6f13fca9b556d86662d4aab5c3bd214555a6372860e9c2f058c70b556782320b7aab2cd571001473e12f91ceaac700ec1cd55618a0e14aaaafc1ad04a1557627184e11901556e27184e1178155662bf860eaaaf4c5c20d4087867e45a492b8086aaab084433a8af522e9554e2e98018aaa3169c9e1554f869e4f627b7c22d04563dbaa96d46b2a5946168c283950e8a160416f554d85824db417b81f922c20b6aaa5d51d0ce955260a59008a43715ec90d860eaa8f15d42bc82daa39f16448e7554589ca13846495543807e0b7aaa0c497091e336aa9fc4e709c613844e455058082541254dc507153614a41a68801174a355c4ba4abf957e3d54502553d8a124ebc1a58ba6859f0cf4167553b801254e61a09537a7761c02a9ac497113154ce2838a9aaa5b0734a96553189f6105aa97c11928b1203e4079306aa5b5164904d20905bd508e28493d90a520d3c3ff942318c954ae1a59510aa5306a40d5820eaa4f0c5c17055238352548aa8dd48f0169545e5068d9d1279544e0528016a9df0b041ad82f2a9bf1394273895aa7530d2c55950eb8afe43aa57ac54715e94a2e28493a902f93eae00a855a9d8f139427384e313a1395e19e8e569d6b111c356848087234a2c33a40858c5614741c880852a364972714c4e509ce13844ed44dba9de537a1c8c3910c5634b4a8943918c56545c29180850e52136c33982a705623ad428e842d07da0fbc11383a3242a0e7c07983e3033a1d2c07883911cfa04fc003839c87231d2c0958391073a1534714439180120e4471244db8a4618aca8b80850e52136c75ace2d0339136e31587290e42147421684db07da0fbc1d083a3073e485475a83d90cea01d437087111f7a3eac0ce874b23720b7a75ac0f5033a0d84716874b246a3ad43608681047a0b7a75ac2c10d5e53ec763833d0b663ad405a552581a60672a91c1ab041154863b88d9caa3f0d2c5d553dda7ba00027d5c1a90afe3eac307423d8ab200e405a8017067a08f4a624fab867a08fc0e38faaaa3b15f41ca551b8e52034c953551986b61abca64551781a6544e29180850e5206728b6d16d02fd544628493a902fd543e712871ea5371b84160929a830b))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc147880b1c2210ac75b8591036d118e2318eb68f570a3c405820115561eac6b691e30b1a0b8c6b381d704be10ac6ea4d6d8f5607dc6db8323063a0bcc1008aab064e387c2cf827f1c3236341eb8b9904c235b270fc6e50dc606a42ad858328fd36360a78e0c8f571eac03b88249adb039c6b647ab83ee08041478aab10161eaca2391e30d9a36323d5c323063a07dc17a8201064e387c3d580771731387e0fb820115561b3470f825f08563b3a901c4732405529e3668e40a91f16148e34aab8d9a390436b92231c5d0a3e10082050dbe0a3c71986d31c7a160c36691611c810a3e0fb881515561efc14743838dca1b8c0d485850ab50a3e10281f704021b9426c8329099e131c0d4948f1caa0a3c75d8687244615742bf85831d2a3acc75c845107060ffc73d428f840a07dc10086e50dc60c7419181a90d4a0bd4147855b0b061b2475c446384ba10ac6bf428f9c220c9c18e859f04fe3adc12f8b99074a0f5c5cf8e9508c605546e6828f1b55523e70886e5064e13643718329099e0c742638323035216141e986870ab60bd42cf827f1d6e097c5cc4aab8dca136419484cf098e06a491885850d0e2aaa918c6e509b21b8c19484cf098e06a4a4786870ab6167c91886cd1ccd48c691886cd1d9d523e2bf858328c21634a3fc6d31c39518641494518da63b12a23c6cd1c3d2aae36b86d315561b347534aaba3921b34768443f87fe15a4555843e9f4f0cec7d35437845a4702a1ac04f04ba00a27abc22d1ead09ee21985d904f5508e32285c704621792014c58d0051504618f94a6a7df185467e53e58bfa19da9e6c3310bb609ea9c8c33710614d561ab950ea45704449e3914d245506e62b881b8a693015493e532b8296401a982c14f1e014b26054841aa557012c036522b890a34928d0c5090a5646846b2521b96da178c66044cb899614f28ecc3352a760dca4b3c0ed08350e2e2838966837306e41c551a780ae07ba8d1c33726554626078841aa083065408c5033894614b27d3c7310df9208e162945310453e363a888049d2f17e439086f89a7b0cec39792789a7717b49824b198e4a4592246c505091a14a2588c05d27952c061a6953295bb13842728b00957f0d748194a9b89ca41024fbc0d928c117ae16594c688530c9400c85d3062609521c8c34f1631031e19e934880b7016c063427b89ca34ea13cc165298908f6042852304f20cf4158823d0cc6189c310955f04f60654a9b427b894609e4158823d0cce18bc6f084290a461cbc1c880ab2a7e184c042827a88530214291873904f20ac411e86671bc2198c31086270c5e184c0428191085202ac76383690bd6128caca8add279a14a48c787ff10021a9488695830e0a2c422f5c6671bc218bc45e44298322378419e955f01ea094c12a80b7019e20fc1b481c70392128c18f833d157e156c4fb91e0847b09e4158823d014e17ac336842909fe4f94ab94429847a065421445eb84f20ac411e8195010a148c1d6c6750bf61ce211ec279056208f429180850e5e469c0718390847b0214291823d0e710e46a9280f4847b09e411e83ad0cda0e4407192bc872308f4071823d019e0eb406a93cb04f20ac419e866d2abe105406580b703220214129825507220da40e3831f1d8e166400b938913ee128c2f549f7a31e4db434094508bd7112c19e85eb05ba41ac08486a5153654f449d8a99265a2a1a2f5c44b05ae041c090928b127617ac54c881da8022a1a2f5c5070a522004ac18a54875b08f413c82b125923b1c0718279056219d42fb8de1019e035405b83ad117a09e415883690cea17dc9648de103220214acc8e9709463e344fb43ad84f20ac46f08191067a02140e3918921764584a8481ef0f32523a11ec27905620cf4abc80f5235a0da4051809b075a19d42cc84152afe08f42dc9363272240e211ec279056255e407a83690146026c1d686750b320cf4aaf8415271202ac8d68191010a148c45e92150b820e8c9b2867d047a128c96b936d157e542c55844158aea20721d6c33d0ba617ac2fb824100320eb213cc0850a46105430986630c4e188433582790dbe0d043978d3d02c254dca9191330692228c44c95351bff13848334d3d84f21cbc291952504f21cbc1a086df082a19ac31786670c26021429180f5033a4abc0b1851f1c2e37fc81c82111a7937fe211866306821b7c310862727de13eca09839f2ae134f6a9f84a304f72bb48d1906684f310543358667010a148c7d382111bfe34f490d827901a6148c0ce827b019e19ac310833506a2038c0a18e8123b1486e0ca87389a7b105433580f51f4e199c10981c11bfe0844a9480850a461ce431792af066a0da469e957c9f4f148c0428fa70e71468e1a68ab2a0cf141c9aa85289f4f10542158fa706d2065419a84150cd618bc33380f5255e109c21183a32b320f8c01d8d7d20ce02d492b838d08260b6c8d18de30cfa46ea833c0110026059c7408de30b02559a7d3c369032a064420a862f0c26021445e8f8d0946537c56ed5952b262b726d9d4110169105620a82a7056e19c415c808501d648ac6d995730d321a5c7d3818d20ce145c4489342a0cf2b94821caed281e27e27d3c523068255e40ce851f085a0fb41f782271c2e2b3a7c6d18f104a4db22f4d4470169105620a85230bd2410c7c684ff06821bc4a1a8fa7019e) (q (ReplayFast.packedGroup 6 0x49f49398d968fab16341ff864f0abe20642d647c580b209161eb807881df009c37286e30352347c693859f1a55009e6d7828f004e347c68880ef1a16091467d91770f861f543228d6c848b184c072957881df36bc0138d1107fe191430985d308ae014414480e18cea2be2013cdaf0c8a184c2e98457051e014401380ef051219d407083ff15f10386144855f0c8a184c193831d048a03841418d73117a50d470242458512174c193831504aa3524201822f16c503be1478daf08ae03bc2c180f30c8a184c2e98e270cea38f41ff8cad07ae375c71740ef804e00cc6d786450c26174c22b828f00a21b9437181a90ab6073407782451c4e19d41ff83a1195903be0d480ef0a7f1b346e140ef806601440e68229099e06a426386e509b20ca4343855f00b236bc1ff853f10421f148bb92a11ac600ac3658ab51a720f5c93e4027806636bc32285c70ba60a3c0288e550ad20ffc6e88e3301de07347058229004e3552077c5d31b5e191472a83ff1ba238cc02c803300a20c9c19184d50352160c6f883d71052005c07793729be33ae436a8e949ba339543098457051e0a2433a8cad07ae3a546e885831d72375e2288cc09ba30a3c22b8cad0512184c028831d03521b146f88e11227a097c5e34029809600a26dfc04b249136be70f8d779cf635dc70f8e7b0dca136419484cf098e06a42c186870d9a3a2a6cfc6e50dbe5562013d151004d363637286df29a535b620184389acf1b9436f857f048e183a171c3710e6d009e01382e29a0f110c966912a956b1b1c6b38ea29563097c55a445780a21364263841916b6105a147c3b108ae1eac1474829a41e49f408347ab80a2481a22bc4571c3e0ec43d593171ca91a7670f81a90b0a1b1470880510d3a35f23d5c45707620f0c6b645e58dc61b8472786cd2406399a29fc5c70c861792147c45707620a3a100cd271a0e0c9c18e827f0402342a22bc457076a0ef41d88051240e345222bc0511c3e1b0c68f83b1240d080612f8ab0838b454c9ea883c80a3014410081f9038a169c1c184570a7e347c361c3b71cf514fe1de87aa88af34446eb8e54838b06a410086c50b0607140fc8d771cf5071610081a9038a160c36241c5a55608040fa81f9035214fc22b85a70d8a0e0c2ae81c503861b0c414864f0b5a205c8aa858b029636fa414ce551b9a00841ff804927d91b0e3618d8d244a36bc3298d9f0fae206c4148e469b5f529c7194d9f88720ffc0a88d9e9b1b1b0c6c6458b80424a8222bc2010352115c2c286c488af162c29f92ab040207d4983857f038a070c72c8e371d8a518440b915508ae052c6d786c31ba14c1e10081a90d8b1b9437195428b1708040fc86e50dc606a475985a70b1514fe955820103ea07e437286e30352161c1c1853f0d8a162c75946c5840207e40fa92ab0b0e0e0c0d4853f0dca1b8ca28858b8afe156a29fc53f0ca6193c719453f8a7e39542c58e67029636fc23f86c48a7f14fc01083ff27f14aae10081f900a21b9437181a91a3e169c695c55b0b061b4c6954e3b8caa192471d522588ea3b22362c6e30dc2169417886c49d931b8c37085a50d7520667648818a43b1b8c37093fca41734541df8d1aa407168c23886baa3c739843688e4e9d0f16b491292aa9b6f191c430469d8706167c75b8229009638cc430864d1cf5080670f8db704021b9437186e103521a742ad85831d723a1c23f86ba9d0f1b2475d469d8b461a72711c1571d291a766db8e1f1c463aec37186df0d923ae434e82d71c8f05446d54e1f8352387a711cdb700a206a468f8e1f8af2382270cc4750d75382637286e32975375e1e18e469bab160c6b34db784021b8c36f86d70d9a1b4ca128db69b871b9426c8329099e131c3438e669b6f1b8c3708ea31da211d42d186ba9b431b5c3698ea29b1b055c0a88da69aef1b4c7434d678dc61b7c34d4aab8d9a1082171c405070d0806100820305c62aac6b387949adb4c5c7234d678d9a0b8a6a6ce190cd6388a697c14b1ba12aae10180510d9a347a3d5c3b51a290b8e100820306460c7417980510dc61b8417193fd1a5d0b8e3d585a305c51eae37286e30dc206a42ad85830f2a2aac36284710f552aae3698ed08f571b8c26786e109aa1af4240479582963732171c14b1bad0a3e98b8d108403014410885990352014410885790dca4c1a0eac6df0dc214ec39a41b78dc61b849994051836e075402892230b460e0c0eb4051851e06dc1d884cf09aa016402884812356039cabc4051851e07540db820103ee0164019832709b20c8c26a81a901da039c044801701ee041c3ca80511cce38147138d491ae6162c92f405186ea0ed46e18e091a9a35dc02882e30346009c03e921c8f2b16146c544638d9a3b5a147c1b7076207dc18e832300aa209417a828f08e6480c8d59578851f06dc0ea948f03af075c72783b51ced075e1dc83bf1c8d075610082051c6607dc70881d503ae039c191831d05e60c9c13e95790dca1b8c26381a90b3e0e0c2ad8e7b1caa15fc94e8eb307fe2e6a0eac20503ee38440ea87950ed60a3c0738d7f009e03b49058d54851f08041028e3303ee38440ebc25f08c5075610281f71c2206dc1d888251d76164c1008e331b42075c6bf825f08563ada0dbc7ab040a0a3c40581f71c22080471981b71afe097402781d4836f08140fb82010f56) (ReplayFast.packedGroup 6 0x3b36053824e9d8b0ad49604eb78e4a46a2753c32f27cd3a2e34a952c9d0f0d3c67c4e6f89ca54b2733c0d50501398605b954e9c8f08c4115907e9bef009c6f48de508a237da720c50709ca0cc471dc74d0ddd38de0138259045a38aa6e8c3271ba10fd6221811107ea1ee270fc4a320cd387619a92c09c1708b47ac4e018a0e1c126f8d4e927191d0607587409bc30aa46f04dd78e4a1d726eac0ab2301374601382509b9f0d3c8334dc3a75642da6dfc109011605aa6b4c32f1ad136de0888fe89b5f0cec39283729b5b0bfc9f34d9f89f618226cbc1511f69363619a83729b130fe495a4d83891e049ca884d5986be35626bdc08524fd35dea9088009ae745349f34d6d86224fd26b3c02725b5358e1a285fb0df535861a2933c9abf1c944284d5d8e5e17ec9ca4d598c5a0a0a6a6c2170516373a6a4c4fd015205da6a2c34702ed350619a93609a7342ac2028f709a5f0b04695c35105e5343e8a6852c82fb02dc0be4cfb869a419a5e1c4d10a792f0627b85150e4614f25b1c29722850a36115828d21f52d6e2b5943695f313dc288853c95df039c7ce428d9ac20a32569c35b295d2b1e0768252956f08ac7ba4ab5a9ea212a555d02908b5253e28c84dc90c30cd49fa41b9805a06e2421c2d704a520ce0768f648cd319a49e3482985820cf49b44821ab0e367240bc4b11e5d1e6e0d281a70f35205640087711aa5202e0aa8fde8ff70cd43eac2c11aad1f1615581bb04a51f0e05b8dbc8f7f14ec85547ab8ee61f8c22d46cb894614a234ec3330d0f1dc4889866ba5c21ff2334d13912351796347810901b5162e04587c68b0f03cc07685859ed60964115907a8ad317242e682828abf151c2a7860a896f2b1c088894e88af011c1e1806c87070cc42ed84e50ddd0ca61158025080606d48de93f2852308bc6db428fa2ae4dec27b819c840313dc7d340298b46485a013c201005239dc01383830d9e1b5c74585971cf5080610080291aed080601383db262d03be36b8e9880a31b3436b8ea6805300a401383d30f5500a601383830b0a014437284d90652133c18e84c7064606a401480ef0d8a1a1c2cf82f5040103be01383830b4e00a4013869d0052009c1c180511afa08a42c286e509b20ca426784c703521a1c2cf8e3b288e012c3668e4110c23b3a014c029004e161402886e509b20ca426784c7035219a470f868715563aca072c04b1b6d00a602880271afa204c26c84c70ba602ac20e402780a200a445e8065104206a401486c50aba03bc70f80271b5e0a3c0728e551c6600841ff83870ca64a7a072c1a900521b142c18051117a096c07780271b5e039414886d31c790a462c587c30f5e193c14840e5835200a436285830da63982014c0ef1c3e009c6d7828f00520394327855f08ae389c7029435009635cc419842b1cb9115e6d780ef051e009c70f802901ca193c2c59155102e12dc9188e00805303bc70f80271b5e0a3c01480e59caa3844010856907fe012c9f6402981de009c6d7828f00a21b94370864f0abe161c70284b70052205412d880b08ae100c6a48e0b01ca151c6b98dad1cba18fc3358e6e88af387c013806708ae0a3c0288aef07c6120c2f24587851e009c0778daf0c9e162c8aa8817096e0ffc22b805115f246c42c48d4c8a7f163432a8e8681df14fc0d486e30dca03bc761859f0ab6160c70f94511d6503be29f8051064e0c7430980ef1c2a22f49e9853f01de385402888bd0c262062077c53f1b5e03bc72c84011ab2387c7598563004e0084147804b25f220cc6c180e51c6d14fe0778e1f004e36bc22b828f00a21b8c0d48b5b0afe359c6c68d9f26de1b142cf853f080235546ae8d451a82158c3fd453f835215fc70f853f1ca903be22b8051064e0c740d480ef1cb21b2c2bf8d670c261b14713827f1c0a097c55b40ef9c3e009c22b828f0dc606a401080ef1d6615fc6b38d8d1b3e4dbc3628e330b0e167c7088eb704be36fa077c0270042019c70f8daf01de0f8c22b828f0ac646fc3df91551016205c3ea8d8d0f8a1904a7f47d5804e1f5470a858d0096076a3eac02703521b142c18ec50d8e10849128d2e81df115c147805115dd03861ff8aee804f387c6d7845700a2009c07080ef1a4634445ad8d8d0f8a33ec320858915a51f166d7845700a21b9437181a916b615fc6c6855b0c82161c2cf8ad31ab91b2e37286e30352396472e857f048b167c2ad40ef81de115c37181a91baa091436886cb1d8a3b446c68d9f0b464dba122c6e509b20ca426784c703523a64751857f0d8e1a1c75340ef80b200cc028824481c3009c6d78457051e014437283270dc60c740d48eb31caa347c5ad857f1ace3554362855b1c661004708859f1d6e09fc12f8bb907ae0e9474a8bc309162f02013c28f004e03bc0708e5501ce35fc07980ed1c664aa46aa40e180b200cc02880e11cba09140d486e30dca167c2ad858323c5038602c803300a2038445e87c50faa2086421881984de55e23eac1a901c21b142c1828f00a21f5471e8ecd107e362495480ed1abd1f560708daf07fe193c2e984570faa19d46eb8e9e8fab0a3c02884d9099e131c26a883f0faa11447178d7b255203b468747d580a222f43178cc081c336bc1ff864f0ba6115c14780510dca1b8c0d480f301c2167c2ad85830faa387440c86d11c19206670e805907ae))) (q (ReplayFast.packedGroup 6 0x35f62788111240e0df43ba87730f9e1f8c20484bd897a116a69dc2231a75355603980f49a6701bc07a4d23832a30ea24cc49906fa13a422f4d1f89d25072688c57522c1342e31e91ac9a07159438d4b5d8a0a1502578c6b30d5a156a568c48f1a492b2ea22919e8e7f44ac39f8cf89563086c5584ac5843645bc14c8ab184fa44c48f1824e953b146438b481989ee49ba3e0c7230f2b0d0437e47938a2a13dc38d85650e391d9609393848e7f1f8c3bf470b8c6e18c42ad46d7876e1f02362c23f04960caa04ac07d012a4bb2339cd7d21d6106a2b2c59d235e455a122c5c90489150627085288a7f143c22845278ede2104231c7fd1236022c2e98d9288a30d3c888910d164e1c2c05b86131b31105e221850508cd0ca6284916d0a4d0b8e28e83ed0c6210b20f5c6c125361aea0edc03b0a6a0e740ebc5810e01007e2c6804b03b6159400f85410f2503be153828081cb13942838e3a805300a4028846281c300d41cb40518a764852014c0e50dca03840d580ef00a200a46d041c5a5720bdc0f540ef81de03840d580e5038a393c36281d70fa601444128dc90296346c40c8e2f1cee195421c8da107fe15ec74c41d7804e37a40168b5c838b1b5c07240ef81ca0384077868f1b4103be36b8ea303ae06ac2c086c481c303940e28d1101c203940e280ee83ab447489b8d6481df009c36b8d1b1c5e37a47068565003e14fc73b40e181ca16a401381c5041e118c0ea82e30ce203bc26c84c71b421b5c9688e771c9e105c07042e388c60dc437086df0e6e118a0eac0e50b52009c0e2820f062a0c8c16c8ac4838b03cc01380e50b52082c18a8323038a01549a4807905b200d40eb8ac4838b0c7419182f3243a01420dbc547073503de07b81b71652176459841b78bc6176c60640f7981e2ccc2ee8c2a81cb03dc07284630ce61b7c37082e281cb03dc23180270dca0c9c3718315036e0ca407281d50cda09443618451038a009c193831504a22b1454e8acb076e1cfc116924d1bc91cfe9268e5888a3342c2288e2a8d87548c9a04451958a0edc9268e26838b340c54e40e58dbe118c37081c501ca16d439b819b0e69039636f86e30652524c0e285770ae6151c2e1866701ca38bc71e8e2b1c4e342c22883c117fd039626c80e5117a019406a954c86530c541919547038b38242a99580836f03dc2318327063a06dc0e2859b03fe461c07382830cce170a0e2c463036e0c7419181c5104a0bd20e2c4d9099e1b7c37081c50e6a199ca0441c58dca1b8c36f86e1038a015403c819b03261cdc09c85af0b6a3eaa0e2c19323f106de231922f09b2133c18e8323038a06dc17981ff117a4ddc2e141c5899e135424090d881ef118c013831506462b4436181c5041603dc16c80ed1b56009c6f68e33064e136418a84cf098e1b7c37084d51aaa093c8a4822b16662cd44b08155028e13cc74a8dcd0a7648945978ebb0a0e14a440091130d92447207bc6c3004e07141058057295638cc01880271bda068419384d901ce03b46bf80891aaa39ec194807d002e00941158eb301ee03f40d98dcd0f0e1e2c02687650e7e4fcc1ba83f3252639520e2c1c5158a1e5436141c58d8607143cac059004e0c54191927d05b10716371831d0dc20c8c5588e55038a1e5441285a305e61af23cac31d06460bd456041c5863a0c8c41e8e7b07663a5423981c48d87009c18a83231a3e084c3ca82db158a1b0c558ce33004e37b45588a9d045a08ac6994795804e084c68f8e331cf6348c5788795241e3aea578c89509b2133c36288bd0af64ddc759865315e12b460138ded01e6347c00f8da91c22012c56887951d7648f43c99183232a3ae473d8d23876e348c72a46c38d8639523cac8250f292b460798da9004e083c18e8323241e3aec41282f315a136a668f87951a3e20f42398e228f8336a43e09312903307ec92a88189a6735549098eb29a4f012c8814d238dc61b7ca834d1588e612b2688d20b07860f1473b4819903222f2681c0271a0608b46914acb9c6e39fa558c027064e0c5412792131ba12a8e33194be81cb0c9c18e827f004e0c5412880e515962a8c5588e77076e346a558c3bb07663452551caa31a2208b45588e149a23009c6ef8df704be2eea565c027064e0c541288d271d3e3a0c56583c1154503960138e051cb234446f28e5d045a0392565c0271be608b4761446395963b5c36f86e11d7e1b4c231943d1da92b2e70c85a7159634cc0a581571bb640fc7574e19863a0c8c17a882505e52b2e9189249253e009c18a86df064649cc76a82db1c3207fc8e58aca9c331b8c18e86e106460bd417985971c3149ce37186df24e54a7e9248ed78dc61b7c76b92738aea1a6a76bc1b71dae1b2476a5249a462488c2318ebea4633abc918814f1bb548c675788250d9e3b5a907c31d06461a9417a8ad0a40f04440b5517d84aa094403f917ca4070d54a2d51f7863e0c4416c48b3845622ca050c09d2a2502660508098a353128c8d451e38afe0f728dfc543028546f600391f6a3631a04a644f759eea46c47b583ff1ec946c6201840521453dd68608f75080242ba8d4cc8f0916325a8a8c21b22a145be10d8299050545461ae916ea2870d6c38e51398a423ada83fc4a3160141661a893029f4f141c6e04f95869a4fba6d7c3551b5d3b467ca905921413b3e1a982972279) (q (ReplayFast.packedGroup 6 0x67219cc0ab1a550a1e1439055050e06bc2a685571eb61824078833886cf02a496f43399b261cf2143c1af1eb60a242ab854d05460acc157836d06ce065444f888b11422234304901f10be176c198821723a6246c04591f4835f0dc40d78f5b050e065c39e4287835e4154144889120a20a7c489420f8a461cf20d7c0eb10ca1c8c143820f1eb641bc48482bb20da03cc0ce874b06720d04a948f5b0aa615342dd8009002a045c38181ab207a0e7c6f484a3035e1c347c08fe31fca18747e2420f9eb641bc432828705761c8c83680f30aa606ac0d481611d9e0d1c81880f110c63604107930f07aa30e42518f7511fd0a1e06a828690cb3d6c43281970e7521967ad906f21d6243c43288c511fe35a445750eb853e2242837d06d035a06a41a29270a0db155c2a6860b055e41561558890916b06ac45a5051915e219404988fe92272314457891311fe085c19885e323ea4de27adc2b9056e224245ad06d20c63d6c11884031169410612c8f5908064142143c1ab035a0d7c14350318dc20d6c899501f898e13248994fb38c5649ea7d5d10d2222143c7d5817e9f5f0cf494d4faba6b635920efc1df01bb03741404f8f89f61c020f6d35703da1c5a7c6c0570066160c6b342eb85d60b941954003809a01f40014f7d858e4e5a7b0c5550c153d762bc859907b217025adcb5b045a229276bc68f23a13b5614d91309d9f0d1cab74ecd8aea15cc37c4ec3800e001409f4e5b80664bc22b5c4030ad606d472d94229d7f05949b284289d7751346a14ac586ae086c13e81e70dbe0d14562936502ca5292562c3450dbe0d5c10d842923222b12723ce471eb93ae61ad9454882f121420b46c5804e1b1275bc4ed240d3a8e0b192e2978713245e14317862e504274fc2b127c909c61ab82709c7b0a2c71e4e1585623852695c3451a55131639084c49d331984a73454386be150a74bc351231d0c9e18c83269353348c4d44e1b8be2386a6fec0271bf90c26199911e86070c0c1844e8582ca3df2741c33f28f91c661af87189cf7145c9a14e5daa3a54122b0cde3271109c614f856084df09bc1384e5586b6532a727c009290938f61989218804b009480f44158ae6105271dc34527c538de1ad93d6864f0c9c8794e338a322bc438d4e2f8a3238ae19d83551a05389e164868c9a071c946818eb69c47145ca394e198e4249e23c9c7230f2536a61a28da89c2b02ac95b4839851220e47d7825d20dd384636f94d49c1b3e346b54e0b86be0caa702c3431d9937de5938261271937ce0128e85238137b62c9919a9ba337b40094da98bf6557a695c1ad035234aa6bcc353052e37b26a2c6f922ae0d043504d2b8c0a095a48bc61524cd23eea2e938c91d70d64a0548e785b6179416c48e3832604ea46fc5150e4e341219cc1630671236e59394692719235679c9017028a3fa2467c0d31a1122ae27d8e9691531424251888f89ca14a243cc53b1ae921de132826120a921d624b854086731b841b09132835f374446d4187aa46004c0c3807711f5061e00983390242548c00783b100ce06ac00a81af035212940c3813910f2209417a830d06b6245ca3c877f0eda056408482d911a1061e1d88187104a06ac0d782f511d50ce60d5833905f223aa431c4ff1a890ce6a5581ab035e23ac1798da90d6e0d6435285a90352245c43c84a51aca443441b86d90d1e54ec468401390c6004c186833890c7004c1a888ce9073184c768826104be3e3a18ac2171071004e18a80130dbe238c00983150336064437088df11ce21dc27284a3069e544446781211a550c5600983150673002400a81af0352410416c4013801206b400781af00260ce419d8dcd0656132400c81430ba602d46bc87011a7a218c447800f0286022c0b181ab0352083442f8875113222744458509092a13b4294914d2b2d218e2a9854d0b7a4c3c03b95228673218c4478339066a22a219cc8630672223e0d6800f035e22ac195433986de218c19c80ed0352223c7058f61111f06a4118822f2061218e6f98373035a06bc1b7832b001e050c045816102c6548c0cd887510be22843fe889d0a1213cc3b888010d950ce600c91331be6223c19c833510c6238c03b8191033613cc46a887711be1284284874d123537ce0d581a90412223e19a888e9bdb06b40d783372abe554c1954de98356003c00a81af027650a409f4de586fa4292231c7712226118a552c62b1549377e0ab8fe69a5706ac0d78d2a9ba304444314dcd82c21b7c1a391329b53154c0d58559035e0bcc17c835b0d75179e39d91568ba31adc8cf44c58bce131438e84c1099a455c18885d0898b0c3418c9157098a17426d0ce252331208e3598a9c8a8718b438f44cf894651d206cc1dd231d01761a983350436368402e832108520b646d4854280bb133c1a9821b066a44cc890805d104603626d5cdab1df205447d94dab828e052c774482386a60cd46d0805d049a0b7c10d8e810af6038c1eec28307ba09f206cc753039200e4411405d899e448c1a9912104360cd4896824f038e017492b80d903e1017619a821b049e0d4c26792f70afe3a048999453235a01747674da18436133c19a83531b424504214832a9b53017c032827c9b430d4c267803723ae488206bc28328be035a267c353066a0dcc0cd84d9099e1b7c37093770e6935fe36d84eb0f65) (ReplayFast.packedGroup 6 0x2172100c379040123a699f85ba8a4f14fc29346f987ce13d42fc872d297254c437c803b2235228628787b88fd70e5c1ca80052aed12ce966845a86270c6c18986328403228c3f58466830f066c0c3819310f506669a893e6830f066410084f7030e2f0448c873124dd002614c80088403066425987310dba0e7c10089068967066427b818724dd06661cf88e90966061c450837506f20664487891f10da13ac489490f8db6243c43484f31a1d243e286815f06f20ddc2458d7f15e1066627c81990a7a145448c48e9873e12cc0c388a10db6057c1bc83770a1e23a4093891f09d61ee43b78d5310da13e493748e98a1e0d3c259818711421b6c48788e8922704446a987730fc623e624e845a91d3057c1bc8377097e1e140bf48a183362452259c4b3114224c436e839f040224a2450c4b30e562452259cac50966143c0cb887328022492259cac509662282100c4910402343a450cac51232057c1bc837712260d3c3be8cf9073e241a259c8e9033212cca0788a091d31b6c0af837906ee13cc19987b90f661dbc420877d278e1bb434788e9028e51e448c48e98212051ca3c88e91a8223e2562cac50e5650044814d0f82be0de41bb850d09221ecc578c7eb11912b1638181970965244e6bf8902921f137c93749098ba62d8a450c39f10d921e62ec891a8967219c39588728403244c4504187894e120c1ba837909661f8443c8909121e2b14100818715e2219c2768d038222116a578c50d11921fbc3c283470c660d2467c420186ea2464100868f280a06644394ac58a1a2324489c7ef0f0a3a1a487c909094e12cc3f088790906143446487ef0f0a049c481818728f22492484c4a709661f8443c84830a1a24244878923120613cc0cc8868921f057c1bc83771afe13b448a819910e1242628688c90fde1e140af88a3060e33e243cc48306ea0de448f88791252234634a84eb08b121e648488788967129c24187eb11a212cc464891f121313b44368199120d2346253848306ea0de4468850f0a1a24ac48f890912521a5422c87e3108e241c986819910d923463f5848302be0de41bb88c9123e234449488790fbe1ee436e892b1213061c48348ff86b618ca43cc48306ea0de422c845b0d1e044443c886c91a30dd41bc83770db61a5497f87dc91930de40938466918b0cd48ee411d82e6536c08e48b5855a06fc2da8212810b021439e48afa22244346fb48a386ee0de43d948a1896a12cc3558464913f0d0c0538ed4913b017c41d489989ee1c0244bcf6f1c8d0a761ab829d273d225624a8a869123354c24b8d0e8f270d5419d84fb0f2522360aa8ee491170d7c14c913c90cb0344140485f83ee396a42dc57b0b960432004c009158921160048ebe8f2700246814763801238aa3acc0091c5d1d5e0048e328e87002475d470b80123682122c00904891bfe004870a8daf0024578456580121592319c0090f25188e004917c8133002404c40a18012028230ec009209d15b600493548ac30024704455b801215822acc0092a71021e00480868aaf00248b4411f8012047a2a9c009289915360048e5489a30024a6844278012514a1ffc0090c650e6600493d086db00249f8436b801239ea1b2c0091bc50ce600493fa8613002471b428780123892135c00926dd08c60048622836b00249e041af80124ef20d6c009278506ae00493ba835300249b2405b8012016a0cfc009242d061e00486fe821b00242ad40178012005a060c6c5039902fe87d822b1a6d004e2e99236801f05240a98ef4801302fc0098009035606a42b6800e817f234400981ad0012061c89681ab035215b204bc34d04d5007e3ff8874802b021446440138012005436f8891002637446bc83391b520d241aa888d0336225c44f88a3113a138c21993ee802b22444508009035a06a4009800f066e022c12885d3032a1f1c42f400f801206b40d49265002500262ab854d1eb6003c07980f101d6005415982ab0012007c04b860a803f06a420d801f11fe106c0d49041116a02fc20183ff1ed102fe7d68f411efe42f402786d6801300542a680f3001213441cd40979b3e45fa036c07d1be5007e7b882591f4642ac86d807d0ae208c469c8df2802b03cc0078f5b0aa615340048015003e0e642df8895009742dc6e190d3077a3cb200fc00f01e23d6c44f8015003e225c07580f3051206ac1d881af113a10cc8318f711f463cb4693804f00fa372c3ac875723064a0c0da80bf0cb61424706401f912e153400481a904b23d64200839d206d00567ad889f01d603c4079800f0aa615340d581a9003e09648158f071f123d640258015114201b41d883c30b7e4132036c07d00360fcc42d8289033e025403687590eae22643b187432506025c0868309018100560d481ab205609647c48f5900fa21148298dfd1bf6227c00a855909f6474c8bf8287113a10d444a839f089a109c208428789f60f9c6ca83cf270506be0cd8890803f03c47ad85570a9a007c448836506d60abc80f860923a5007e0d78f5b01e203cc00781ab0dbe1d7427d82bb22fe0d941b591331c4234c4922801f1d7906be1518890801f0dc407881af050e13ec1f38f5b23a6224414f836d11220a1c0d784fb22fe03cc07585530aae09cc1f3800f2a9a13461e8952886db03ac36f86f5226613440b18dcd0aae154c216863f0e46)))) (q (q (ReplayFast.packedGroup 6 0x219a1e3c08504021252183c56506ea16ac21a8763078d08060c8808508aa0c1c100940110fd115622a88a10a06115439288a1010a1594273815d030e0de41bb88c92569140e10085650a0614b440087e10a6a064443f45358aca21c404245038a061e4c10081910a6a21f222ac2011102064444443078fca0806042856509ce080422a88a110ba1b6c183951102422454093892911ca23dc25fc6b720b1115610085650a12220404284e702ba0de41bb89310db60ccc25f87b711461de44258801223a1154492449582d2061c0ce4201810a159427388d1092a0c04100885c892b234445d82018aca08043928494917702142b284e70a1214a4400877111a205e4440808502d2061c0ce8725117523462b28509010a139c0c388a110ba23264438ead079e12c245dd3e71249125644084950ac9228625185649127120c3d948818aca141c04284e706f20ddc36e815d09464ad224ac495124916ce2d9867a90e304444384565830e1594485486f8ba6474a436c08b297115960c38921010a0444276837506f215943ef88f88acb061c2b2892f10da21ba2b2c18712422204493848b030e1594496890b0e4a021449084ed06ea0de4470811108b61f9c3bc8ea711ea22ec1578e1c9103061c4408565125a1c944854883888e41aa440c8810a32061c38d8355121522060c386b711e921ee1a286b30dae06ac30081c91cc5131630f84c490e71adc2a14565830e1594490486f8322220a2b2c08506660dd434a93e726a25012042c187010a159443748678a3a219a437c49d124121b60af837906ee1b7445048698686029c0bb418b8a3606d40c547b3a76237722b2c4a3010912a6386856488cb15d42b98ece8403125c481408584021ecc2328085032a1b74272885d112502163d984650dba0214254886f110221b442e44a9840206543d98465040221a428386dd1246138446484a890e30dd41bc84e108b521a643881090f6611942838869120521c610088710f66119410085070dba0dd41bc837711a2076c95a8e491b3611cc0a38dba90e30d1c6a4486986ea0de42708aab0a81119623282008f67080404281870f6621a44968927125e061c27f8759121521a643482010f6621c426f84e110e621ec481488f8c4a208a43dc759124921ce270892290e308040ca886904022464469818d10f6217418388ed2a221adc1ad82c102420bda437c18d040121a604282010f6624ac4948869120d21b6270891e90d3080427f87dc8f6711943d9818d032a21ea433c71b0e3e18ac39e4465832a119242ec37906ee057c28492b48403061c437886904011d8e29687c9100508060c3886f0ec6141c36e837906ee243c100885c8ec70214436818710de0de41bb88730a32243c42e815f0a12219c1aa8763111e21c4392871b256a11c4756488f90e60214436851910ce1d8c0c3886f121e2174284888e8ec7061c43784df09ca1d8c43847b38a121eca434c4e110d1243e0c888669203200c29648d189c2138c48e488f8db623223d9c15f06ee0de436d84e50f66200444748c986f20ddc100c15f256902160428869031a0802443c37506f20ddc7368e69256908060428201024e21fa3f7c68f1e0512a60c68886840312a404288690402063443f420186f2141423387ef0f0a057c0bf83070402138c27294791206249448e8923110b14743c947dd8a3a1d8a254c085030e24820edc34709fe076c431803f1b020e742be8ece810b02140c387dd110606344374085810a142c230818706ea138444288c91c9212a41eb88d11a192326042888509c2142c2308187119212a445888d11a2d2326042888509c2142c46488d18a520dd41bc87ff10021fa43f08467028a116a464c3cf07a6345a458c0592aee471a449c18d10f52216270850b0dba0de41bb92b48fcb06444434535830e220c21991b3110902163ee818706f20214437887310ba14145ae87ff0fd2119c090840981a61d2a042c535010a061c0c6888316ba20043f0840888cb061c4854085830e0de44968931110e14142a087ff0fd2119435288cb11ca063c04245358fca141423084e1068e13fc0c3837506f20ddc2a084ab0ffe20043f0845b08b2042434781771d9e14d47268e490f711f960c3818d11051f760c3837906ee057c286812711921fbc3f6878502fe0c1c3ee84e110de065448547db8e461a8a335c5ab0db111460848d40830f066c0c3440986ea0de446841878812240c0c3891509d6120c1bc83750cd5061e22884091206061c47e848306ea0de43ed819710ce13b4088845b0fce1de475388b1269e1d74488843112011f6e29d840888a3102448184830fb62454228818711fa0dd41bc84ed0222116c3f287e70f961de41e38ea70b5622c49a789108fb70dd41bc84eb0cd71a5422c87e70ef2354c228440983361024228c19710cd10260cd84091232240c0c388fd06ea0de4088849b09da116c3f387791aa62f0448a4409830e066c47e837906ee1b7422889010cd6066c22889010dba0dd41bc8377032e064c433887b02ba13c428787db0f721f3c3b78407081236742e9808b1162234c3e288928cd710c448881970326219c487887b09e2143c3dc876f10823674458934f122a0ccc3354451830e066c47e837506f2065c0c9886710f6143c22889030fbe13b424d8d02921f05740af88670322) (q (ReplayFast.packedGroup 6 0xcf43bb504d86c2028c04d80e3031541062d58c72a06f26e47ca89bca0632d447ca8b54a0573e545fc4f7d8b563df280fc3410d321bea0e1c1c305c13f8e0888bf29fbf232c05b874b08ea43221f8c5dd07e105660ac8be700ce4d8c5674fc58352095232dd21509010fc6145865a844b0fc41124fadaa061d527c4c55710c53e0628b932e9eff12c43d94465a67e1192122d11704893df630986568eef444c3bb4f71917a3eaa687c3370582231491d91e1026e343c9814f6180663d827b7cd8521c93d8601891f726113d6e199827a83db14648b281ec8eef4d2c3bb4f59824212fa78cc61519f53b4625890c89ccb146473282109afb145c96a95190dfd2c3e086890f1af9119623285ba8eaf187c3ab4aff8ca2436a4accb0f15fe256241cc8391da13b5633c86770ae60e7c1d485c09da747841274ebf9fbe403c0a28f2c8eaf0d543ab4ebb843e4512756c351103d3a960aa8ee89d431adc74b494f8dc2253a700c6a50c2638020dad2b1025a062c1f781b49d3b15cca4e4e938a324b5257fd40115fd39a622384108b8b152c2e24e5d9cd20bdc1d48e5c9cc719b42d78e6304a939ee10e80889cdb145c2408e6987521ac42ad4e65a67e3682731c31f043e0bdc358810c9c4f111c7134e5f837624aa726d0391c993976164855a9cb7191c8614e55825e3df2729d1751b4139366d085990421389e3588e269b4308446d08208839f073c12a4e498b920daa715c57b1c552236a7e81571119391e2a392b29c6738cc8f44e3784f2005a719ce2f2196192c86a4e2f8c8e1944866478f82ca1e3a715d2ef04a538962e58ddc9c4306ec85d912c940b4d748bf4a01940a27d47ca8a009c3705447ef4e138296403a708c2550afe093a706d2270c7e345c6be4e0b825e47841754e09878a0ee478c4dfd992a50044de4dfba25e232c35686fe9bef26e46488d531949205640a88749be714649d04de9a3f246e26f1c33d1c2516061ca85811cb9374636b8a9c9b9b0bbc1b14dcb8c6e1bfc68b8e449b8704446624dbb89f61562439c51910e536a627284e7137536862bc85ba855b0ab42da86749b3f44448868b2724d64e32321d0d30c86436a1c9c423259d02c668b80b10856106c70d83930219366e0b2943a9afb087c12a4d798dc2086c7054623863e188a3aac5090ea935de1659396895313fc1a183990c6e3b3c48784a91105351e09b812f002d34e60dd82ad0ea520fe41f8d269a6f2fec34a8bf29a57130c97d4d2785820bf268bc6030be20432687c6b90d62477a686c4190f12107222ec69508b9340e7ef8147201d33761a18d471cb9336e0139318836b04cc0da91e10111336610f82568d1b111c3464af1a42a1eca569c5fb1da924b6270892c958b0b1c7084aab9aea3b3c2fd873a9263086c14d824e925f13842718a72925b138c662492ba3ee4d1c16f4929837644b412986f12175249e2a58f60924b493c3ff492382c2086c08e80ff1c2124862519442923f16a41f143cd880a0f3248ec5cb0859040e081827c92330f9c8dd836c922b13842718cbc92270414a13491189ce138c4e5490f8c0217bc086490b89465392483c2e70d12518a042c5670109240e2a591b6810b021492d48fd93c20e0c4b548098f7a47cc40448f98e524e822a2c7490a8923de1af8d7a91eb1394295914b26f11dde3b88776904f0cc43b147f19d4e336a30dc67f0c36209c3f8481f8dc646421bbc3772355021640f87f08007021400147f1810a1fc22a2c0850a891fce04287f28e9302143a448ed8d2a3372474cd9326ba4602473d401197923960888c1291c3126c6be48d3a802323226ac35b0e4e49fa14bc57311d1061634786e881af4304a8e90a2815b0a6c10d834306ba058c6e98e81015a08c414180d70226475c16184d5030904fe8eb9123027d017614b805c91a311449e341eb9d0207aa464c9e110fb2324400887c91931dc46a98cd8917721d44ea48a389ce278a406c08506621ffc400910d22264e346b2952d0dde19fc2c785670bae2032440c10911012286898824f15620b24362488983ba2b4c05b9162910f125c66e488185820b74a15916120b121fe09086a520b22e3243ec87519b121c624b8cd890bb52843ff47e5a0b2561474b47b78c0a474a3b0c33d03760b04473410382061d82009c4e501ca004c83347638976452c43a476180c204fa2b2c2c12ac914d602680b90a071dc48898495810a0ccc27993c702de380c07c80230ec111668f0938a878f0b049344379875e0dde006844c86eb1a9482c43079aee35aa100c77d10a63594a3c81878d4a048482c408591420f1c24a8361040215940c3830710ce021428289070d6e23b2042c307040202142b284e702ba0de41bb92b50db62452183c3c7092a08042b28503092a0f1c10080850aca139c0ae837906ee4ad422c8307296a2442183c0850aca139c1bc837702ba4ad429487ff0fd2080418388fd06ea221c1e78eac86eb080418388fd0c8212541ba85351c9a491473a8e930c921b1c74e870d1d4914d6100856506ea0de41e783d51ca61b1ca798e6508e2241a22cc459092a08041ba8ea11da6397c39083cf12220c1c47e44598d1e02142b284e706f20dd429a852910021f8422c8201120514d624a83c704021594281c505120e52d44888307073e23f224ac2011102246222ac35b0d6e) (ReplayFast.packedGroup 6 0x19fe45483330d0e200208fc3cb023e19fc5d58a5b19160e7c63984a12aba18661a685230c3119fe2718115085e0f2c08f839f14b22ea463f865b869e148c25186199c3e4f64a888b010c2602dc0908e74879718641e54627868206ac37e4619822a10bc0698d090bbf0e7c61844a990ea320208fc4a9023e04542ef8c87085e0e7c63d45df886a10cc69544a9a96a045425480d31a1230ea254c4330797034c0dacd09186505666ce8b54822b06d408a8159176e4eb45d58a23069e138c67e838b0a56163c3ff880122221dc4889817f024a048c1e58bb511ea12a458b44bda23a19fc20344a9976a230c5db86a7170a101c4bb80a7175a1a548e285d30f8a2aca203c7fd1236024404685d50bbe15121e5c1b5170a06d40ac81151756101c4bb8bb714460d3c27184a3275a14ac40287cb0ffe44440bf8b970cb60f2a203ca23275a138c29588010ee220143e58bb7069e1ffc888817f0796148c6ce8b1710862e121e5c39f175212841e58bb287930df41e48407028a12f21c0c077096106d6aae8159022a4eb4291852b0ffe4444254834b0eaa05fc05d80b9024621ec39c862719fa0e2c45786170c3209940da9063070242120dac39f1f2a148c39c93ad1a5a06d448688f509461a9c818876d033a324490a8cdd06fe42d2313c1150a4621ec39c84a906961d5405b8159275a322c5fe84a3195223d45aa882305623a3c74690c91ce242140ce8261014e437407a86270962015c03b932490f712a41a58159022a4eb429587ff222205fc0908755016e148c43d8d8919fa0e2c3098e758d4a2bc21c0c2b711790dfe1c0837f0a89210e15885fb033a2aac053884310c536269d6852b10021dc464584a3187e36245aa8d9d137a2ff432dc5230cb60e7c2588e749b13148c5fe819d1556347e34c869706ca0daa43dc159022a4eb429588010fc21f34291873b036a208c7ca839f18f621ec826903726f635d42e9868f1a3e324243dc4a3036a148c39d876d18f616049b38c90904704540ac93ad0a5606d44028751194e0e7c63f882310f62d52411c4a3036a148c39d876d192a31fc2c093668953056408a93ad0a562004889852314b6299c524834d1f2a33f453186130952299439c8a3711ea0b0450682b1210a19e433b826104be174c7d19063238a47f458844a9822a0564533838b0d4a33f43098a5b275a14ac4008771095228346ce893d1492128c52d86dd146e196e1d584ff02c21b7c28b81db1b1213741f78f890aae395404c44a994ce1b7452493ad146e0eac15885fb0cea19dc28b84a314b6148c11e8d711b12196c09781a90f8a27e223ac0f90005083e24b8a28823f148c08f41158a32045423a8b9722ca4b54315820e88eb04542918455022a1e5c2548fad016e30cc82088230c560ac423a9051a07221da820c5090f2e14ac619880122263f7e61e9379166d208e3cb85090a5620048898c3d1876176432ed1c50d2a30d2254c1591491119653285d92066200488991c50d2a297208ac51902b204545d58a2309c6142429588050ea22e5c8b292d50e42184c5d98465162e177432b85ab073e2ea2232cb970a324b544618bad08b225dc2548b8488b31424271852b10021dc43ff91111d6e4f9c04882ff0eaa05fc0918002822b14643708159022a4b5496584590a12119432e8c8716a2138c251852b10021dc46ce839f137231ec0b084ff072632440ed93528cbb11940ac811508b2146496a861310462d241459033100a1d4432e85ab1a570e7c63948238a120d2c3098d6b0ffe201488887cb0ea205fc1f884a3073e2d1c1e5c5ab02960f2a232c159022a11641a5851925aa18dc1ad92cb0d6e1b84291955d09465444090839f09620eac2118d2b0902366c223819d0352243c0ed84651eea42fc8208c8688b3146496a86132596459452d8a632066200440287710ea227e41f88a0d0556297422c84a9146d116649e8a371d6e022c494411582b2148c08a811f8c561c84262927f22ce208c186811f0339045608a8c3b206620143a88b3718660e7c2ee828b280630c208ac159022a138c619411594920d2c284852b0ffe44440bf81210eaa02dc291819d014e2f9c431811502260eac22c808688eb3e84840825d207241820acc15908ea2ed40c6897711222eb2738cfa320c609748424d2d99523e54652447582b21e5c29180d31a1211d439c8c3f069a33f47d1903904ca418a23ac0d302b2148c1b0874b10ce11d4696873d09463f7c7d44d2d8c560e7c696415982b2034c6848b969b13111c22083a908da06bc73890a31b124302822c6df0e764dec6ba857b0c1615542e69044a09b139c81881b51b3a35a43b88ca7100255820acc0d31a1206340ac902b894614b44008771120230ca3b6d02b17f906d66458f95190d05660da80d31a1230cc0698d09031a0d14271899d209a17ec251852d1002200c3b8876d02b20ac406992b10632095404580ed1b5604240b541598946034c6848121207230d40888158a09b138c61d8f95187d37ae6ce8b24836b06d40c684a30a5a20046f58771136239465a48ea7190137ae0698d09031a06d440087711203562c4ce487b8bba0a2ca0141b586c2146c069874b1a1239445f380d30e96048468481b520a2128c3b68900836b41341b080d3036a071c1718deb05be21ec37888caa0a304242518158a09f))) (q (ReplayFast.packedGroup 6 0xae48289066817f128c08a819513ea14b44008771022a064414687290572186405f82e5039e0cd4563887786a2138c580834d20ce1a943098e972606461c2a88547047a039c1b541cf8a5a200488981910e52138c52293791412291c0c886c3066e0ae4580834d0d4a0eac009866d039e4f2c3cc46c3866624e2172c0bf13ea0454146872909c654ac09082c9159a14b41a58f710ffd0b261a882c126da071402b823c817f27d42968801222604540c88351051a1ca415c861909c602fc1318a4526f225643478a09066e291c0148b01069a419c35282c9026e04bc42281a910ee0b94705868d247601cc0de86c3042521de3cc82550cda21dc073821085930bdc17c831f058e0b240f281e31809098e3b881910e520ae419a8263158f3e844a687771531098e1a884e316020d3483386a50c263a5c98181e3025e145c11e807301ce47fc00b40bf822a186414689f509c654ac09080bf0a5a20041a887290572098c6228e5d116a06fc2fb8ac6988b444c3b8830b13e24de44b8430b9b3a2cd2131c11506de186414689f509c654ac09080bf06961d5429687ff02be44343dd880106a20ae436e938d249e3eac3098263057a0b1c16481e503c60c2c62282ad04d606a47318674988b444c3b88c4513324de44b04c459b3a0ccc59940bf86a20ae43208523066a0b049b6823d10be03b412c82d905b612c49688f6b20f602fc85149f5822a06441468729057218644fa81950a5a200430c811519b632e46224cdb8a5a20045de8335172932e629687ff18930d3c7b849f5832a14b440089f5188b24dc50f87fb146127d629688010ffe0d4439482b906de2ef41a7924f1f560c7c16382c1059207940f1897313ea30161358fc493eb14b4400877113e92ef68898be5130e4de4591877717290a36251852309620a325ddc94d153221e454b428d851a43225ccc06102712e467ae8fa0851b128c1464b8799b621de43b8f9104be3e2a146c115032a0a32588c5a1230d2bce0b3951b0285256688e8938918f06ec0d487c51c56388245fc973172621e45c8428d8c3204540c8828d0b86148c258852d1002444c85f837120f6256432885ab0da64714579481186aa1adc7498ea1260618dc8c3428d90220454159852309621864280873506aa0a3473988bf0e1a108c863894f088e1bfc46386110d924312463c415231922fe28c8e930e3e0eac69686b301ce394a146c811022a0acc29184b10c3214b44008771118e22fc2c081bb2146096483d837d051a25f43fe8bce917f287c4b988bf08b22e2a408c1150a4612c430c873500521834408860d01ee4302408c4b1230a0d5415985191ce63dd407180ed2b1e0b8c7328811255a23124facd9d1625186625181150c321cbc1cf8c4513ea10bc5c382b90e5e2c446248e1d18092c4615c872f0676138c291834d20ce184c33c84b10572423c588826104be4b042d78fa920d2033c8ba4b878c824e645cc8e1d170d29b62918ed093eb045430c839f0a4627d2512d08f239e41a24fac72f1da1231e4638a248c33128c1cf84e3022a064465c89f5085e10cc5de861914d927d608a8195073e148c25884e31972141c29488010ee21ffc8869111022a064428b8d4b1b1227d430991a1164e35bc3528f7e918f2eec4bc88c708b1072e0d4890f04aa094c10f91e1039604324fac4e30a0e14a440087e11eba2894514893706fa2884a028a1f0d1e0b046da89f49a970e7c29184b109c632e428385290ffe444408a81910a2e0d3458090670d4a184c6a582af1eba2c9c6b78f7f88f202dc3d94d4b89c632e45808f95073e148c25885070a5220043f087ff022a06446a588af20f5352e5368a8312920df47bf4cb9988a0e7c65c8d4aa06326b46ce8b449f4716aca0182610cad32e621784331971352e29688050ea20e7c29184b1188a0454864837120f6352c65c8ce506fa3e8c6164d4ba19240c48608d4b2186192c85f8573075216ea6a5d0c12192184c6a5918b0cad40c63288647217e430c7d6d11725113e8e8c290a29f4328746ce894c9f1b3adc2008f7f8d9250127aec4e30a0e14ac40087711d1e3e545038307126d3a3e50c8d9d129138be5f18a331646261c28483069bff06ac8354b11a11e098412f8fa9162241a26c4d067271a0bfc1a6893727ce28a2696d0c320f609847ce4cdba102418412e8fa0988b0454291872516320e7c25891b3094643242178433188929a61578dae937f29e421a8a688183273c21a89be812b15fc060401b80360252122d22704891d5e394875696bb194c71742ad8bee0ab2169c2d319b512162428b5c918b0d4446241f783ee3e32172c2e522e52b4e1a28ad291630f4c45840d986ae0362656c2051eb932ae6568cab1a57185424b8dfe99bb32c421a8cd2921b2ee421a8bc6918702dc0628d6e9127032c411487b80ee08f2411c0e31f110f2e39084c50682189c0d584c30df617cc0d786d720d5047e8a68874822b047c1cf83cb022a2eac52d8c7309420d2c3cb852327b2544405b8121186611546458e1f1602184c3528f7e822b0f2c08a839f023e10bc52c88231751210e28488530efa20046b2938d28f22c9c29486a50c26048405b8892904710bc2198c7b18fa148c25188a90ffe2004618911308aa4de463f8739168e22bc158935e8edb288c83f8a668d0f32244d894011901) (q (ReplayFast.packedGroup 6 0x3e843b888010a5a10bc1cf8a70938f0a8c283884312de20043b88d9d138a286c3978e1d141527166ce8a088bab004c22282bf0546142442185d512de20043b8890d206125be27186ca921b36741858b8310ef1cbc70e45d580260a8c1a985230baa444488694c1164e51e446d8d65016e048413b8e748bab142427182c98ffe1b2a15fc013057e175415184a326d620c443b8949126a10cc16448778dc20d4c454880122264de44b7896312c217648b28e9305820cd400c94569063128c41087b1143210cc55a88788f630ccc4108509115209ec4008b310ff62d022eac5230dce0afc39a80130546096c23084a30baa1ffc400877122261ec49bc8831043224d2418c7fd10f2023492047b1866e20c446389391c3a24ea2eac4e30a5214b42838876857f004c15f84458a3223e21fec0d50c5e0a8476a42bf80260a8c1a9825b08c2210c9d2839f063e0c4415f8219129a24d449f8507085e23d210cc8a90ffe20048899379043225c215fc4a309c620840468a1d1412141cab28528811b2084454808d0ffe200459a88a7222244343b8911328f24e346b281250246163c25e4219a942258a046d401066620840ae84a30db6138c28488a90ffe20043b891130ffa05b488e891b011a0ff4084810b0d1e1a442ea92b50f6211146a08219057e2d141a787b4918f086c1a994c100ba266a421c35304364e92408cd9b002d200e0c789d28cff064415c8d630bf6291c9e7869706ca19da2fbcd9d0126503224ac1d31d2d0ca627384df1d8e1d644e942c9956a0e0a131c5070ec629ca0bac875022b4534753401382ea556c0098115032205d4513850905922f1c1318bcb094614a45cd88011632444c5e4838316362e2419b82af1d42204425f81e303764b5c4634263802604540c88175144e0b241a7839f17722434250838b06521a940908263173505d60098175092a137c08a85f70fba27222fbc4e7041e045224ac175022a0644009849514fa17dc53d8b19149517de24a8013022a064453994010bed1256251811500260b240ba867f0a1254ac24a8803086a210c46bc39f1881210e1cf8cdd163232ba401c175022a004c291880318aa314c1cf87251da1200e08a801302ea04841cf88030d6e2c644e34803996216ac107852910061d3c40087710242304416090590d4a1b640a3868f15f605b46da832f16cd12562848529100254ac7aa80bb0172444c1c187710026045442188f1092a06544d04843a2260e0c3b8812102ea004c08a88430d6e416446b8495032a263a33fccd3094654ac62881210d6e19fa0bac17509c2139c00989c5022905d61a6811503220b2400989ef14f218540ba906693df0d341648013022a27bc1a68cc1092e54cca9586a518a2048433f49ef9f2a10d41cf8caa8cff4164606465b8c2a387a164c013022a46cc32d8bcb0a0e0b2433f872f1791196e08a81912366004c32d82e585ca128c53e85090572315429488011086186470e8c109087304419a81950582355c4e9465b90860454009865b032a54fa4e4c1951d8d196e0c882b90cb629ec3978a4b1c3a28ea4e3cc5320b2303a421c1150026210a4e2c1951391210e27285070322210c25185291496200451d8979866a06541608d571281210e272865a8cff0ae45cd8e1d17110b9626f82e509ce083a30cc72f0e5233522fbc19512810b960ca87591d8d0b2627286e7094614a43ff88011736444488685f728f2359409086a504c741645c4420f832a274a009c0130866186408a8263041e2f840c88a2f1152200434e81951305083e13180130c32045410791b303222f9451988a910021a74172420f822a098c0098619032210bc271820f05920e7c5df420f8a0e083c2948a210bee2002164c42f09c6210c34e8195073e25e2131c263002610cc2178619022a0b240c88195086619fc4c6c94928022a0a33fc39f086610bc33f89c490ef10cc54b867f13dd0b261cf8cb684c7004c30c8115085e138c131887703220ae48d98cbb1532128c638952b02420b2461748778322128c43b8959873e29ba43bcb010d4a0e7ca958c4702424164601426384c606440ca84a3236621dc43dc81d129921de8d9842f09c6142429488010d3a0e7c4e34263832a128c283842f09c614a4400869d0322138c283852910020ae443b893b1272098c70e487796021a94a958121073e267c82c898c8d8729143618e0314851a365f293791645188e5d28ba310f225d22fbc191143e0cd40c882c1032a28c46ab893680270e7c00945af81ce08f2131c26310ed0dbe271852b10022f9447a8b23066e06545de42c99c3a21ec16442e5832a261a146c30f249d004e2518012817f17dc722401394da128c05f8115051a1864172801303222882009c115032a045430c828d017e004c17282b906de064419a852d10021dc43948ac686df1ca40c88a4680270b94271834d20ce184c1b7819500250dbe15c823d01ce40e45c3401380260644522401389c60d34833861316021a94296880122260ae49bc819106de25643618a090d1e039400983ab0ba62b0415685af0ab645d42f5868d0c462e1a172c72905ca2e9c1728ba5032a14b43ff911128f22c9c02684e3069e419ca99858f1002444c3b88123118212f44ba42e58a5a200439482b9039e06541b78bed18e226b43b887772061073e271834b0eaa) (ReplayFast.packedGroup 6 0x334c4e78c0d16320cd41608d5719a103060ca8013054604d404c82bf01820e7c4df40c1826a02640608c51086a235a060c1350946141c00982d301320e7c06042d389ce217429442bf857e250481984e71002292c3598771059328447538a72857f096c1a782c9094614b44d088f11002139c3b883912a224f6459c959702460afa164c2a30946217429642bf811e000a09ac1950322026409a8013088a0b9209ac013054a1c1415f8135257e1ab41889146857f0b4c3828013054a190404c82bf05910b4e00982d30e0b06443978013054a190404c870505933b1c52582c91672314c12d880d11510b2610d8ec70a0e0d4ca6082c88e0b1cbc7638507054a228438286ca914328ec3978ec70a0e128c29483c90ffd1ace28386b305912036478880c8fab2d944b487d516511f363b18cc48e0b20043ff94a112f229ea359c05d22f628ea356c0df0e09059e2ee8ca48133059c04c801301a22b2a2efc6270cc61562232c1c10425059e0b3809900260d740689407026604b40c681911a12119481584331875119610d8299035207c48968be687fb01dc07a4167802602641ae80d1280e04b4099816708ca06340c88d0907fa40aa232c1a915a5059e04c801301a2064468485230e724b9415392bf0c5e059c11186790cee10be2da860e87fb10bc2ef43178706212c3dd903282fb07749d182f5024205f418b43c986e25282193c35723b90b4e15383fc8387086c7024167854e0354a33409982ce026452481c301322b1c0b384e30026148c251832705a62722193c4e30a460c9c531873d086645949d68524864f138c169c01310e64eb429441df854e0d5c0b083430436029c8988e11103e09ac11892508387004c0b38ac70132070c3208523139210cc23241c394c6200488981c3141a4de45328a37068e13fc1ab816105822ad48ea81df0ab206bc22386b11bfd077e16083570d720bd20e1c2a706ae058410d889f1c0a1b141608a3681332b1c284809905a6070c6b58d228387026456382d31a4610cc0b384e30026128c3e69041166e0d1c2ee8acf053e03545f38c35079230fc1af919f0c7a0a0c9df86ad0d66077c18f8223064e155c0d581c287931ffc8889479073e0f2461847cd8ffe44440b382d3158e058400985230686086c05382991c0a44c470885d30cba13fc9b58c3f155651e49f094b11f02485409093b08cbb2004889865d18791f2e1ab81610686086c0538299114245ba169cac705a6059c04c8af2879320143e588010fc21f341e44af38026148c4e4c35702c203542e880092089248e27f937b0abe189a2a1c3470dbe0d5c0b080a70532448c491886285a702642848ac702ce004c291873d22ca27243ff88012226150c6538ca905a610cc9e6829916a92ad636f8161068e0d5c160832b044247540f481e70356155c9b045438a462bc204ccac702ce004c04c85191be6150c43987210d5a1acc4e4880122263f7c135889e8133004c1538509158e05840b38af312de20048898c3f06ae0b4c36f834717fa0b04195822101322ad42ab409990c63954071809903ce18bc07742d386ae05846548bfd26f22d5410d8d2905a63812579c52313921ffc578d10d1aca1a949c68613222251e40908b27016e2bc2566c0a715a52b1e0b392a6958310cc819463986ae0a6410d91651d261cf431c8345001203344228d79103e0b1c0e547f994ca1fe4506415982b226f2556c0d52211059e0ca8166946b367459947058c5e519a2eac8010ee240c215fc33b292d059e15f80130baa059c3828949129627d4a3d894c93eb128c21982a309c6141c292893b0ffe443406a893303ba23341408e010f311c16151870513ea28d45568433206620043b88daf1f412ab6a3d8a96946b2a5450d8433146a36724fac70513ea29a402e8a4693eb1c144fa4a358ee2200481949f5a6d62a62382c5070e0a256c52983071415256e02e8a348e0b141c15184e308b2128c29487ff100244343b88d9d138a27cc0ee80d90d4a1c143098e66914f2a541838a1a88b301744568a4482cf175415f80130546059c22c88a7135636bc4d648a78546229c58c895d03ba09c418f822104461e648f786b9133604dc0978a6c914f14241a989f113da45946b587ff222222244ad445982ce175400989c90ffe20143e584591352128c219839f1346530c4cf4459854652820b3c5090baa0afc00982a309c61164453816713ea128c29488010ee236bc81849f58a122d0c1838c6c82cf142427189f50dbe0cec58c84a30a5220043b88d9d06160b0455688c502ce546c0a18ab5826e4dc2556c2c1163208841118aad1aa2036409b812f0d7229b6727801693eb142427184a30a5220043b88d9d17062ccc3708e93097e3a8419a82c100c209dc57982ea914f004c45389f514d201745f649f58026229c9b58c70914f017445388ad81aa0022453c5d1185d1166151835304b627243ff880122224434a60877128f2359410d8d9d02421a944539059168222b421984591675229e59888a70866116459549c98a1225ba2eac013057e0a8c2ea89c912960cec39792c1127527262ea8013088a0afc15189c913e20cec39792c11359272628485d5057e138c365801305460d4c3ff94c1062227244d589ef8e5e525a4e4c013138f0a8c42e45d58026111415f85d5138e2a6444a872f0cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ee429487ff054e327452f94a1186d02ee046818d09c6004c05d93b9094614a440087ff221a02340da830b14be2ebca958f55115e35949c68123024a02e435386a90c2e08645a6837f056e2b921bfc01322264de464d89050946148c25581db191a0dfc8394219814e0862185c329263e288a10cc2b109c64ee429487ff221a148c52f8baf1eaa4e3405b861301ea43641d6867881770654046c0bb09c6004c04682192772128c4de89b5071614a406887ff133a44343fb86130542254a10cc191054e138c18589e5129a26b4222821913e21cbc70e899a888b12343ff82a7118d0c2eac482a709c6210c185848f065214a449a880122264de4222894a8617251410c89e3134a1cbc70e8992811b02ec2718013011a058c1ae80d106164ee4251852910021dc4254815917fa086c25e916e8953138c9dc84a30a5220043b88d9d0ffe4434068835d02c612a42a189010fee184c1508aa08a8745bc30987f6897b374c19e8e81046112a65fa8b4d1ba60cf410d916f186e207c118430b8322023605d8523033a023456884a9088a20043b88d9d10860c2c5c187fb0ba912a656888010ee2367415384e30652210c50589c505820cd470e8d570e5e286a046c013011a111619d89ee811b562412d84e31086128c29488010ee2367450a808d16ed101e194893a871726f44da893d06530d3c6c141cf892e27520daca67176e0c5c64e40bb89c6004c05d81b50946073c0c889bd065226d20e7c1cf0716128cac485290ffe4434203940f263e24da203c9b507f70ae4397833b258106d605d84e3002605740da81912772128c29487ff100244343b887e1080e327464a844302224f9c75b845b06020fec95a44078322101c98f934d05fe4f9c5d644079b3a138c0c884a30a462d345d782b1069a2c0470f84ab191a184c0698f8d1a5906d62719589036a128c29487ff10021dc42038ba718ca0c5c5338fa10e5e19fa203d10d080e148c61b8b9f097a293a0dad58909c6148c251852910021dc46ce81b5088a12a45db831714cd12a637384e305721cbc4868e1d0cfe0c5c5ca4445993a0ae422241b5ab12128c29487ff221a12a4a0786ab263e1db40da8a1e8953148c2548a15163a2d3425ec8af05721cbc48544a98a460ac40ce84458e5e38742558c13023636da0dac2b910ed02ee2718013036a02ec0e784a3088a12a20e7d589094614a43ff910d135a25d498f89a48177004c0da84e3039e02ec2518445097a12344008771032224020e7c4e30562073c25184450a86123440081911952413c5fe454383223272222c5070a521ffc8868445263e06445cb4445832230da0e7c2b109c656240e784a30a522e9c4008c65062e291c8278a98839f138c25185290ffe200488681cf080f503c172d31f1441073e61b8b9f18c6293c34e81ce836b138c00981b5080e11141724329865225da203c4e30176101c25e848d10021dc40c88158897b33c44108b78880f128c27185070a521ffc400910d0ee23674203931f16422c4c3fd8b16880f06445a640bb89c6562405d84a30a521ffc40091110ee2444c7d08d9d0d1a533c5bc40bb89c6128c29487ff100244343b891131b3a02eca07931f140d02ee6ce84a309c628545bb8b1d116e0d3c9ec95111aca02ec09186a9097906d62718013056206d42038445888a12a60c889bc888b141c25185290ffe44340c889b5263e25da203c407032237f465444078562138c28384a30a522004203834d03222ed48278b84880f141c25185290ffe4434400835902c60ac42918e1f269a184c0c8873919362fd48f582c10d8a19da0dac4e3002606d4172c2e5071727944c3831712990b961728945126e0dbe24883298d562c02172c34f1b0626d44bf84a3160254ac352812120b2264a0dac0132b12138c0da82e5153222545338529066e291c3bb880085cb004cac481b509c60b94251852910021a746788be5062f0d2c6c142e5802656240da84e30a561ffc88882e5193a533c5db42e589c656242958801066e0dbc1a58d8318460b4e3bb8cf0836b138c0da86cb0ffe200488682bf263e28c48278a1e857f2a2c8278a3e836b138c1a78d83057e128c70f85292a6654442c788010d4a1a9c0908123024a1dc4889869d036a416464d42bf89c60d3c6c1852b071633f43ff88010d4a163c8888771222651e40908123024a1a9c0da9059120a12f464d41b5984223742034135886a14b2060c33109763202009c135031a030404c8a5b1866030404c81b51692004c643839119122bcc09a4013818202646198013054e1424060809910e6322ca5087ff095106d609a80c1013206d40c68a5a836b04d406080990946004c0da8c330182026400985230a8618e43e587971cc2322a0dac1df186505d64d88c8b169232042838174826b004c04c80c1026a03440da4135a54e03060c8819500260354060813501320afc53c8a7d0d461c94685839f14f628444df8316857f030400980d50546128c04c83290a1214a44009113026a004c15f82d31342315435187251a16314c3de8b3885a7174416982e513a50afe25183290a1214a440082bf18a10e46454914b07050b9602e8e1d0ee20ca4172872516ce3a9c66242e580ba387419a87710a461cd43ea8e93097e565c75c81370116050c94d42d3931e444c6088b19181e1ef49c88b28857f) (ReplayFast.packedGroup 6 0xd6c33f46b389c6123c282852910021f843b887ff0d660c043cbca5d062e2eb23aac2bf09c6123c28285291002444c3b887ff05820cf43aa87051bee1e5c4dd85d9278a1ba23cbc7e10ee20c04649876da2261dc4765475589c61ab4359887917660c5c531470583761b8419e8e17043a0d6c1608163247607240e382870aa638b441f874a8d6725dc18b893c8d5b2ed418b8a648c730b0419e835b136a0afc64c863919364a9c0b1923b15ca19fe6da81ab0d6a07948c746398866224464642bf86b635ea0c2c1950bbe0614271848f0a0a14a44009113058202341578daf10c2064415f86391292252c2ec86e923fa24ca31cc4e3091e141429488010fc21dc43ff833d0eee0c0454242bf89c6123c28285291002360c18b82ff057e18a64c2827b13050afe3b882c1067a1ddc0b6810905b206ec55e41858bbe023400982af032a36bc4308191030a25bc2848628830b138c0098801222618e425181852a560afc4a241858026200488982c109c6051c33f89e113c625542ec81851b6919fe3b8833d0eee05ac582808b037636d471587c48c732f544bf887917ad177e2ef936b0119177e00985df032a138c31c818d0d3918e60ca8bf48bbf177c31c84e30a0a123c29488010ee21ffc3f0867e8c7306442718505091e14a44009113011a29a419b84e3055e4fd445f83170d85177e04680130c72177a34eca37062e2e12346c4ab1fd119fe4c58bf30603057422193e71d6e0444180463983222fd2314cac11511177e5fa8a3f0a1229a48d98c1f18423d6c4c945d5858206ec16c94331b69174605382ab037644b48fb821d0aae01bc0f193628a4b0c7c18882dc897b1d1c3f9444596ee20545b443ad85824a442a98d508603116c18087ac836b100c76e417da0b23a5c8de806123da5162046c17d031a05f404683ad032a004c9dc8a67194e32742718d8305fe09ec65483470dbe06d42478c3f086614943ff91111b7a02dc3e581610a461cec5fe892304460c9a1d6c17d00260eb4222818d09c630dc1948a48888b0eb40be808d0026063428384e30a46111421984bd091e0ca429287ff221a3e9c51180d50f961fe406a87cb0e7635d49bd857b13f2182c1118270897b10cc28384e314be0d3c8d08d6b1f2a1d5467e86a50ffe2ebc05b8613222251e4090913515c91116531832919310eb60ca817d811a0eb40be8ca708661112254c1bb1c4236fc16f445982223252222c013193a123c291873b080f12ac864417d89c6004c0c89589080e123c29487ff22221fa4222894d1b06049c18b89ad0692261c151895d02fa1a9423489dc888b138c0c89589080e123c294844508b22fb402e85d488b306442718407174e0c5c52b444589c65624203848f0a5220043b88d9d222612a412d84bd10f2111422c8fa11b060bfc9f38b7088b3138c24785290ffe444400487c308b112f6616805d170112a62719589080e123c29488010ee212a421984bd1c5e0c5c5c844bd89c65624203848f0a5220043b882af097a28cc6c182ff27ce2f4225ec33709c612a42199589091e14a44009113062e291c5dd8e1d097a46f450091b91cbd12f616083511a5e0bdc2d286bb0d2e36d450044a9952e0c5c5f14407ab12138c5468cef13ca35ac183880116f2444c43c8c65184633c41a8805d05822f641a584a32a22048469782f70b4a1aec34b8db5160d0eb604684e30026148c28383ad033a058c203848f0a5220043b89113095224044ce8c3b08663e5443c8be7172e30f41ae80d104360a6495886df027d12a62718507091e14a43ff910d095226e42198f95097a25da2a1ce4f0e8512f63fb861312a60a7c0ee886489530d642718507091e14a440087710ffe1fa48868d9d095203442a192b102421aac2348b4a8953138c283848f0a520d643ff87e9095210cc7ca80d3256204843558469175912a627185070a521ffc886931f1765101e28384e3193226d42198d6b1f2a0c1c4008baf169a444c06888791936002461b43ad8a0e138c0c883ad091e0ca429488010ee212a42038a531b3a10cc7ca8a0b12b62882254c4e3065212a44a484331f2a27d449b44a989c6141c24785291002444c3b887ff221a0ca46ce84a910f212f422c934d05fe4f9c50944bd89c6141c247852910020ca43ff910d0ee212a42198f95269a36b451444a98ee23a3c521805d263e28ba1d6c1910a0e138c1d689e1128a10cc6b58f950ffe25fc888910d0546236c4d281dd12a90eb60c885070952128c1d644a98322141c25484bd1ad60c1c4e38a1500ba28fa25ec1910a0e138c54489c710e214a2254c50709c612a42198d6b1f2a1ffc5159111234221fca3c44a989c62a245ea88712a562c0409086a520b2307a09fd44b027d11166178be500ba2e0a1d6ca4f09c614a43ff910d069e4f649c68c61134a02dc30984331f2a0c1c5cf91ad16790e2e6318c611eb626921bfcced13c220845ba430b90f2295210cc0cf017701c407a408d811a06342718013011a02ec0ca93b9094614a440091130ffe44440b0821906160dfc5338b551b0636f49bc8349187e02dc65484ff068e2ff41608ab523aa03bc31485de86ff138c25185291002444c3ff910d02c20ca45068a490fee4de43098a650dbe0d1c1bf8327156a088407780cd10450dfe2718329146d0c2e0ef8acd113e174c32e421989c6)) (q (ReplayFast.packedGroup 6 0x234664850514fa360c17f87cc815b101c219808d0026105c24683290ffe2004886911304c6063c64480c1263e2d240568baa84c729ec9a682ff04c510ce0468013082e0ca4219818f17e110ce0ca8a5a882f06546414409902a32f2203d53f080d0c2e185876e880f02342038409082e10cc36f848d0ffe44340c88c8b18664c7c1608bab1d4605d2219c523091a1ffc400910d2226064464587391362322498f87f712362eac30985d3054e19da20bc19117e11026203808d002606446414407880e023420484e713a6503c4a04409882e101c046840908661cbc0c284b2882f101c0468ec70866105c259cc550652292a20bc08d1d8e10242058417030910ce645832914b5105e160848d1002148c39c83351aae18641948a7a8817274c1948940881312343ff911114763a1c60844078026023466489111906004c046818794ea0d3c25195332a2231340c38c0887ef00dc6d943f5a3720b821f8c1db1d6e10041fb84b286171fa423441db8ede076c3b943078d462ed2180c2a31b19029e897861f24a6232c1b081630dc21a043448d630656089c71a80a6857f155c0bb427b824e2922094c2b9098a35742fd8d63028204a414341eb9ada35620edc7e302ba0fd20c2c2b91c3904fe1a282c1247619fa094c5750cf5029e71c874a811b029c0468013027e061409481db031a138c282848f0a5220143a888010ee21ffc3f481eb04f63674a5a89b9086626746ce834106c2058c37082c11c2e254c2048121057e25dc11091d501b2154c35a8e4e857f0fc430986231c5909ee2718505091e14a440087e10ee21ffc4b28301169507ae2718505091e14a440091130ee207ac6ce9379137507ae28289652ada005413d41db86c2138c5a6818d136a367404987750ee21f3c4008d7b061504a62718013030a02340f5813f057e101c27f812903b629246918013094610cc09e8523024e12ac80441db8026138c046813f030a07ac15f84ff080e04a425185050a5220143a887ff0fd2029c29182c103b612ac205841714c62974219844313f20c1c51180d9252a3542183ca630bba27e414594030cbe0c1c52c441789c6141429487ff0fd2049c20b919f050a1a942348ae2882f138c28285290ffe049c3f484170f2d102e3f484e3141a049c18b8b17169644a447741298946148c32084c50e42189c2a885470c4a12ac38590f1027a1acc38c9017054e04a451244078026061404681eb027e0afc25181610682029c271852314be2d3425b8509186e3264294835b05821ffc8888ae503b612ac2038baf23aa0a7c4448922880f177421984e30a1214a4402875115ca3d547d1828b18ee197c183c077123d0afe0c292a683d7061409f80a7002602340f5848f09c61414294880122263f7c15f8307141a09ec17f8d82860f148c39e84e326f21a8c356427b96a609ec5a841eb94be2d3464d850908164de20c2c191011a04fc053801303d606140ca872509c6123c282852910021dc429183070c523a3c21984068c53148c24781270e4a177c25590168bbf0cd409e91bd05820b34a434307857221820c2c195011a1b0c271848f0a0a14a440091130ffe1fa40c28127060e188c8cf430789c6360c17f8317091e141429488010ee218a43d88306830b061441888a6860f367459041eb827e029c04691b3011a0c1c392833506aa004c29184a309563aac28e833924221c6c37d86370c6207ac305831f06ff15fc16d4307811a004c0ca91b3060e25144188a8a860f0dfc21985090bbe23d418389e28bbf25ac3d88b76827f04fc0c6808d027e06542ef863917ce0a14561463989c61a72311c6a508d5177e09f819500262fd2142c0d5053e077414244b789fe0d1c3908d7522ae15ec1848c368817212c3dd896e827f029c2718013027e06445fa8505091e14a440087711bd6262a185cc99086635ac2ee840a827f148c0ce80a7027e046c04680130e4a0c2c25b838b856636ba166c2b3258104fe2718013011a46cc09f848f0a0a14a440091130ee218e46c182ff059a265c13d8998859b28d407b891a827f04fc392811b059a0c2e29184a30d190b364728992827f28fc1bf85091ad620043b89113027e21e447e4185926a4de44a5413f946a278a053c1850bbe0c2c09f818d0026128c0468c3709c6141429480a702c21b84359835f0532070c89092f7059a174c431865c827f06142ef830b027e0aac567413f811a4a9c1b081630dc2004c1c5821b01a204fc3a5438b80260234953833d224a2b3c0dd840926160822185c195032202349b582af011a36bc1c584e3091e1414294880122261b0c3118a53061624ea361d1b301190e2e0c882af011a004c8d98daf07162a244a28a8b0866224453f46b3972e0c5c524463989c6123c28285291002444c361462389c6123c28285291002444c18b8622871714241c54185811a1b8429185df0582061402e91231d4605840ce41858bbe138c00981850c721acc282848f0a5220043f0816105820cf4046835b09c6029c0c687970eaa218c084912b0d1e3b3c36282da8eab138c0c680a70f2e123c356875508861414009852309561cf47548f791afe0fdc8644755857e0232359c5d115c918e60c285df011a004c31c84e3091e141429488010fc21dc43ff82c1067a02341ad87550d66058c91d867f15c60c044a9467f8582) (q (ReplayFast.packedGroup 6 0xb3455443398eaa0dfc19c87250a321e4c0ca86a30c63269c38c8c4e86731d54442875506fe223c1aa8725068214749c083390e3618c437d8e7d0c151d5661c837f911e0d04160837f032a1c9458c82cd1b5e177c15194ef20b24ae400680052a5d0dfe3aa8a61111e1fe4020837f1762325c4db834b19f21df43b88ea7191d1d56642837f136e35a45d8856d850a2b9a1bfc51d111e0b041ad834102c213fc1bf863d050a47542b6869929150dfe647834102c24a6c16086df17620a2c3c08e9307321d541bf8ece8f0329845d8834b042a14741ad8c9719f21d943c086a50f4e1c7c17e86311d0a525409d488f9abe2fda445c39f18f121fe3b88ea719bd21de1f392d309ba111c21348658bce034c28f824524b920c627d83611061217606984d6909f0344684851f1a860f9c2168131025602848d589f722fe0e3c3a143e98dbe13ec0b183e905820d041ac80d32562233c216812b1f0e4abc8bf91db05b9179e1a085e690870f9c3fd483f88f21372418c6df1047147c0b183e701a64ac4406c91309b9200e05b83e70a2e1fee6cd87cda5a609141d587cc80830d0428c84fb0dbe0f9c26b8d9b0196033c050801723a6106469f803f0bda01043aa86d7153a1c7c378952689af146427d86df07ce49746cd82e30756028420e8d3f0dfe1b5c22384d7129d1fe628e80d528d91f5669d810c8f9f17b42ff82868f9b02848e947cb81520f9c1cf8d0c89c717fc6dd4409945a0c9c52043dd863e0b141ee43cb8e42223c1e54141898a1c8420481410d6a138a3e1c0cf002d1ec637894208f5b087c95247978dfe1c7a3bdc35b231e4c0c588871e8edb0a6410d835f068a002407180cd0e8244c4708881f121e0ffc0f4888a8eab18c41cc86ff0e971b5c441421d843a4dca38ccb3f1ad22e820d3cb4f012626da0d2c1a5034e1ed222ec44308b91c2e9a6884f0d11195e21885ab0cad1c1630a8df08c670d0431946c3913a10b22f2c1bb225a38842f291f68d830a1c6a741af8d2e06ba359d51d233a19ea356c6dd08864c049a6469d843e06aa346c29922611a2624494b68cff0a7c466465f8dfa455c2bd860b0b92247232ec0d5084e519a31cc81304ad0b3e16794908c6f0d1430085750e0118a685290bf07763c9a311c21b06ae2b1230fc1bb03ca4d8c10580ed0b2e1e64896461982c20d0c6bc452b8ef621e20c3c2e91d81029e46580a70d8105be25b816f030d12de0ca819102de0234009953f189a26846258a4b091a04446c1880105fe5262203c16f011a30cc0ca808d02de30cc0c88013011a02b40b78c4d027a101c763848d1002444c3b88c531496268448d83170ffa174c5cd808b05462d8c59c8391045e31443948ffe896705bc0468be8880f049c525416f880e06340b74407896602b4046801314b6128c64184072aba049c28485290ffe1fa4640912908d1101e20391110ffe557424644098e4213143138547081112ce0ca816e85fb0d6c38f8def05f910ce3528302880f547c67c416f815a0234009816f080e10cc25989b1096e2b44400877109663944259816306b604fc57044e38d5e0a1c0d7901e896f320c259c6e10682385c39291391196173c35a82870356407c2bf90ba886705bc0468bf1015a023400985230e4a128c255811b1fd2263c0888c06880f05bc2918407033a02b400985230e4a387453484a30956177c20bc0f32621101e0468407131d1026312870a880f02345f884e702de02b404680130e4a302451d83170d462e22107d1b3015905be046816f13623b1c009808d015a05bc107848d080e10242198c891002444c20b8c8707062d22219c409080e0054056441785821c1419e876c881302340b78bf0880f05bc953420f9396239c663416f83223b1c009808d015a083c2468801222605bc1608407081227444a08383062e25a402e897a88130b0419a848d10021dc40468d5714f6360c17f93e71985101e19a8ec7091a20042038d57139e25043949497062e25ea203ccd114f61ca4a4b8317179105be7638013011a02b4107848d1002444c3b887ff222228ec6c183171b7a0bfc5c480b703d63034203816f181e022c1c186ef12122ca2203c08d131d07ae15281ea841f331c4e5820f032229d2107c509081102b604680ad19160234056820f18a9098e1a594dc841f004c04680ad041e29f440180ad011a004c66484e715a220043b887e118220b046628dc31d4e44ac5b3868f1b6a2bea107ccc9041e139c5688d8310020bfc3b893e71989061e0468c32815b061c0568263031a101a205c6a508d1101e046848f0a0e296c0938e87065205d63bf84b50fda119a056c263091e061c056808d0026148c39d8407190e12aca9f848d0ffe44347d386ab0fee43dc0ba8bab0c262afa203c187254d098e0c3808d0026320a0c3c191032a02b40468263030d0b2691f8ea684c7098ca9f840b065212343ff8801221a1dc47d38a3b144e0174164426394f2273c0c7c4e70651061e04680131222061a060c5070ede1dc43bc910d100221349c6949b0a5502b6060892d01590306203818d015a004c48a940f125d02b604680ad1916065420340ad880e02b42838347011a004c20b848d0ffe44343f480c1031e1aac98f8c8108d24f6c5d540c1891a1ffc886832914b61cbc98f9497144d02b604680ad19163354203818f0026) (ReplayFast.packedGroup 6 0xc246fd86f70dfe3b0c16283f4818f025c0048129187206340b18359027e072c39d4009812e04a420280c70812002456c4409855e0d140dd837323b2468c18c8697225a102448740c7812e1014004812915b206541578345037624a449580a3018e0b0c08c40c7855e24a40dd8db5018e1a5c34c821f021a102607693a726c510160048c38879b4f3c15581bb068a455c37d883519fe1304264869724761c7438d859d021900962b78024801304a404b83cd055e3874534840913fe04a404b8345001206541578e1d08120b042fd86990de21a3c36f89570c3e071c9918af709e20d445868afd0402127408887fb0ee21f8422f8e551d6e10140008d0e8c3f0d4430f876f249e2c3230fc097055e094c0458eb715f917ee1608d41290646e408c8d2f20b2003495c44098582187c063869d1b69002636f82990012448c0668844879b0f340ce41cb8bf6072c69c43cd8252025c2e88ae68397087c18c85fb257a06ec0518de3217646e40d581e526d904a65fb819117d62fdc0948353012e086c12d82af068a1b7c004876d019a2114311881f039607a4204910f185104a65f5809717ee0abc1a2835102521cbc1b9412997ee06440948bf7032a302c5c78c2518522654520940f0c2a13c460e9267271a214c42a88570ee21f243a8839f180212942d584310cae051c0a583cd02d504a604b8bf70e4a04a442845f381aa109c1404543aa3a18e21fdc0ab155d029e05587b6812f025c0538d3d169e025c0538d3d1872150c36e809707f60d0405394130d1e17e427d8d3d0dbe323c2f9818d086626dc64b815d065e0444276850b2256341c3f383e50ef24ca420e45f3812e029c69e85f28a87025c1fd8341014e386469e8ca28867385c68480e301a250c2150cd3d0339029e1fd8097014e0a843978185167d0f2e06980f485432d3c053c43307f6025c053872f112a1dbc0c8818505420f2c5788a5088670fec04b80a70e5e06540c289a687971c0c9ba813d217212ac35f9015092210ca150c09707f6029c397818518d6025c2a180a798721c6446780970e3206344db83fb190a029c6518c971b3a1dbc88687f7263e184c5d880d105422b9a053c72102820d0489783cb0c4a029a38ccc390be729842f9819c8e0f0d3c35587648be7025c1fd81411946503c64b87191d9e17cc38386b111051c6634c86970e0d18be153862f1ccd1c1e1b283ab11260daa335c0eb06d518c606493be8bef0cbc2fb45978a2e15b66cd80a0833f490c20d819f0e35150e15c8dae886724842559375217240521fdcbeb012e0fec5fb438b81a64ac204bc09718ce10cc04b838b19ea327c5bd81950322279c547887f040110ce04b8c248717025c58480970716327a1e4c3e72a610cee06a851710ed08de16095470b7a34842cb8e9684470cbc9c94097812e088c0c88b4e8447025c0c88c39012e0f24068833b031a26dc11b86df0682385c1108223042a0b0419785dd0bee0a248e185428793025c19d83c9031a26dc5d88d69190a13ec43243c9879215b461c43c9812e06344db833b176235a464283c910ba20c21e4c521031a0d0436f83e91c2d0cee04b819117ed0ce61ae81630a3e350c1f3883f104508de64284fb109d025e19c8097142e2cbc5bf8b4f06762cfc11b94ad155108de1a882c1249e20dca078b73163e1854933812120b234bc352839f16b216ac252866b0d1e052c16d8aa910be07e440b4097812e29443aa8097079208dc3c089fe87930ce404b8a93145a18549f5828b0eaa222ca70894714a20cbc10b835107921dbc7538a8087931b7488687a30f6a10cc38342379482025e3aa80970e320ce41e494d7105a08dc0ca850f281e317c4d380d525a6315c30993f71d4d08de151819506a60cec62789a70bba0cbc6ce8093281e1dbc3ba8c5f29821e7c10a831f04460ea411b409786721d541e486df105a18c427d850f1742503c14582170c2a317c40180968c630654318482d86720f24635471997d60f263aa8719054606541e494ad29421dbc4ab8ea715f90f263aa83c90e320ce4586878185823544151819501aa09c48e182230356393c8dc8d40846f08dc0d5928e8e331d541e483390f02065438c882c911f1dbc753471984021dc4a078719051626047538bcc8e3313ec36f888f1d4e143c5e6871919ad223e287898113be1c661f382170c2a145c38c80968f4f048442b8d2f0f4e52a2416c75507921e040ca82c106a2503c100924f0ee220b444a89810516223a44acea71b3a32fa447c9cd13be1774a01839f13851e063aa83c905820d4419d83390dbe2f7c145821727d606544f58d69199e13ec3c0876f1d4e338a3c0cbdf222250e467c80b719d64b4c74287cc87931d5419c888b0f0230a44288995182a3a9c1e4876e8f031d54428888f09f61d54445833918521e041b8811b1caa30544ca811107ce1f3405b80cb019e038c0738b27002e10643c1838f10b212c4a3a938d1fae1934446488f9116302c5c78d6913291e063c0861524ce049c60e488b832a1d523fdd40f16051e06a078bd28eab30e45fb833914c2067416083411946058427f875506ae4754a078c970e76189c35c81e9231d1d5627f85e70ba6328c5d8828b0c2a1d5464b8ca31762185447d85ab11151d5609392668e3302dc3fd437f8f96352219cc88f06722d3c59f87250682)))) (q (q (ReplayFast.packedGroup 6 0x5402092a7080e0bf41f4816f07f6326caa28c8d11521a54400836722264eca17ec40707d20bf45a68c990722326a17ec34b0a122d3464c8217094605bc1458367191a13842a095110ffe048461b910d0f460b047d38c9d0a3a1f3c17e440794be0fa619f840900250dfe531828b14190d6624984e5070610d499d420fa9f61dea092cd3d041d01060208015143e14241ac8b8d024a2e4c2728d8305fe187a092c041002a287ca078b950966221409243598082049400a8a1f0a120d645c9819508d50d6602084a30966049400a8a1f09f61d645ca834f032a25cc2738114838b13f41a3837e824b01045c2408d8ba60d9a020c0150082023425184b71a7a065419a91b3038a139c1ac85090a521ffc4009111221a1dc4889812506a20b046ab924f17c904965d38ba511822c9ca3c938d1aca1ff49e3911d123601f409281230b8e1a9c35480230d2615121acc4e709460cd45188a330a0e14a42b28a20838b24dc4ba8985130e0d4416089251151023600a808d008104566e7923927b1023625b81950a46128c046850906b2045439a83e906a20b0470e82af038a26145f284e7249e4b121f4c1950a422e9208ac4b709f6029c0ca8509094604541a882c107d2139c29487ff1002493c3b88b231d4e2f421f4c50912fa261c4928540822b1424251897509ce14a458a811517390d6625b808d0946065429183e906b107164548801066a0714160843286b31424251833506b214a44008407055e146c29087770d3a0bfc6c195111eb225fa290cb9d280225d228dc50906b214a44008771130a2f3c5d293e705fe360ca888f5917ad101e251850906b214a44008771066a071416084070867355c4c1839112bd101e4c28bcf1d4e2c821f4c195066a13ec3928dd70eb246942ef84ab202e049c5cf87cf20b102360ca893707d2023451843e9832a24dc27384a309f61f7451985070a5220043b88a29032a24dc75b8ea701162abc50342b5856a4fd21acc4e50bf507165d28b1507222e8a08fc1c51a5d010600a8040811b500451440418082101c5118041176a22a44009113011a02ac5d694010d2a25dc8e284fd10dd02360208a230a120232020c16f09f6029c291819d09f601041a08d4914462edca0787cb175d010608f84a309f60d040548d49021201048bf837b14462eb45d7850909c215048148688823f288c5d683590a12047a1accb17175a3a9c4bb40d3868249e2046cbad176a53c43b1401581a600540468191170902361ac819101190d660c8818d12ee0d645da940117590d66251818d12ee139c2918359176e179c2838b17175a04542944359831a0fa42918656811b02345d5401586b246cc1ac80d3002a2e121acc19101a62e140568359175e06344bb84e7176e141c24688010fc210cc5da83410bf23e3c34793df175910ce0c6851b12ed0d661ac852117690d660b186df068217e427d8f8f0d321a5c5cb8359058210cc72b83a50ded14860c68977176e141c28dc815175911ae4b988151715034e0c8846b01a6146c5fc865b0a4206344c580ab155e2fec5f9922b11222fd421a839f17dd196e59284a30a42148c0c6865713162fd45f9832f1ae6349228dc51b08d514860468bf08a3714840b7446b8322034c5fe846b17ea4c7c32d885888d7034c5fe8507015a063428d846a8cb71eec568818d131511ae5f98bfb102a262a1e5d401182d0e2e0a8814b1f750d8678081471de507ce2708bf281a70f2c0c6819106c2148c0b780d3002a0e2c09084a3242a195c1f4871910ce1cf435281f320d23ea412e890b08d60aac32d446b8e361c742828ad1229e11aa32bc3610cad1c7664d8b4d191a4c543de471b937625944d989b50706452c24247199372329464c922b1921196e4a98ae315ca48ac575451f9ae621d2185c30b27cd131629184b10946423a1e5c4c5032202b4291851f015a06344de834d0a4626ec27287390796196c4dc43cb831a26f41e58965066226cc283876289b31364a0c46258ee2444c3128ce70df73a9c5c1462589ce0ccc40a86ef16e2176c67244c5898a05bc29181910a3f13ec1a0816301a6147c3128864898b02b4262834d09ce203c3098e1e898b064465494011929021628384e70a52200488990670dba057419980e50dda1e6c042419f8e4244bc465859d09f60d8426288ab0bf2067c34080f10d423b3433d45218a42034ca20451b89f61b7c28d80d307ce366c1d587cd014252e237bc0ab0bfa555c70a469d8ec625f232bc85d0cae219a1f4c4fb068214841b086e102c6034c92e882307324a6c78183e88caf0d841c5839f10490f2e15880ab0bfa3a7c20d92bd0cf6165492583ca8c7309748344135892604d22f3c4fb0c0a179a312c4fb1232504a311c2ab0bc9187e3b18b8a8bf713845e7456f89ca139c4cc445fa3ce493a204c4fd06fd101627e87ca879b0fd41e6437197ee0dc45fb82b910a10fd61fa8e090c510fd61d983bf07823c721e6cde71e49072e0a28fda812f01d403880168013025c1fd8008827f04fc0aa81571ddd04fe7f281511e65031e07e91da801300240c880c6801f53e40078fb1029a3b92063c0c715cd04a60518e30818f04a406380970556002409f8c390376058c1a286df05820d6470b923b1b6a06ac0f288eb0f324a04105413fa79e06ec0c68345079a0d8471d912f0716) (q (ReplayFast.packedGroup 6 0x128c04282c106b605bc26c8d49021202642708a5c813302a427f85050a52297440084430fc2116c1bd8418810b118409e8523094612ac13d8ffa80ff021400a804100fe026407d91b32b1204940e7816f032a02ac1ba85fd13c6279492182d391520ad66cf87fe839f06540928a8b056a251207dc041002a01fc0428099039e0b4c09291b301f605bc1bac34b0a12148425185290ffe20043b8911306ea1ff448d911d0116174c47692431b3d0dd6a88812119e254cc1ba8c6281f7010403f80850132005409281cf05a646cc290896b10d6278c4f284a301f50b4e4a2812515160ae44309589056b205453f41cf832a01fa04cc041002a01fc04282b50812026428481cf19da065446441cf88120abc04c8509066a05bc0ca8521088a073c16988871f4e214c3bb954085a714a478c82d31001073e4f281cf1e3111160ca8521055e0d2c22284a327b2544405b81210a120654290852910020d5415783350eee0dcc1f3851d18c610b43869058888b06541f3851d09464f64a8880b70242269421690590e1a3872204c3fb02dd0ad600a804100fe021404c850902de0ad42048445066a1144438845109ce550419782170696057c36d87bd1082212442587b50f3e14bc15e8e3d266a05b2228c50908a221f4676445189ce142429488010ee2444c1c187f088130ad427384fb08122dd42518f190fba2de2204c4fb056a139c1a58509065e114425185290ffe31841a882c10fba493c204445189f61f7419784e70696148c20489211e3110262738509094614a4a888801024231943b8835105820bcc82c816d0b4a49b422842b58a120ad40ca89e112d6278c1c1884b0f7622ea15ac34b09f606544f0896b042e0a2c3ee89e50c2a3e9c4d287a724cd02660b78a89032a026454582b5142a02ac4a2862313f90ad619a8195128a02645458333042e0a2c3de85db1092212c3cf852f04664f1c0d881092576293a04cc4a309f606544a284e71e321f745464085810a0fcc04c40a79706029c4b841ed929a2524ac68f18814f20545b84085810a01fc15a82b9032a01041a580a70946004c69e8e290a2e142429495110ffe04841cf8d9f0dee1424714852910021dc4067833503da20549e3888118b907b64ee882712e1033e67386fb13e1029e0098d3d0e5214640678d3503da1d5c2fa85b30696148c71484a30962029a15ac041094610242728013056a06541ac80b725a60e7c30991170752091467d863f0b9e1b9c291802909621cd42dd90ed21923aac87488c50c9e31ba204c335056a128c00981950a120d6405b83e925a638a430983a90a5233ec40089f10c4a0abc0558e0c86b30d2c284818127b21e0c27384e110b227749c789d8856b0d2c20484a30026065428b87931c52142429193d90a52544405b880102424b4c1cf9113097e12c415a850906b2205448d8b3b0bb631621acc9a312c626a41ac899e8813128c00981950a2e1e4c714834b0a464f64a8880b702424b4c1cf84bf0962061415ac2af01563ad46e541858a1238a429488010ee2316c5a18ea7135504d6060816c81f70cc407d40a7898a18e49ec408580fe010400a8013014e46cc0ca813510f6128c1a685071a7a15143208b0119f614a435486a70c2e20041cf877122261bdc0c180851269060e198952d0ec61a3c4a188d1149904d60098d3d032a151454c84a319f6295430981850b5e4b4a067c3350569029e0ca80a709ae029c09a80cf032a15142048013019e128c0c19401142602ac31189fa8307060c21a89588307286c05582af150a06542a2852d100220143b887e10ea2280c0dd87c5095209642e986030d1e4584a0292031efa060a17ec4a305f9033e00981950a8a24d44a580ab12861a5406784a30a5a2004499911327661f1209ac0a7032a04d426bc98d1529102625182fd1e32207209ac1950812128c09a8383109614bc3dd8d530a5a10d41cf8a6a826b08a45428ea70ee21de4400884d026a0e7c28144098452135c42587bb2066033e21a839f127d029e00984fb0812033c0538a18819f102400984fb0eb21b7c0ca851707ce0fa46cd80cf0142474c30284a3126a28742738f188813004c27d8759032a102454b89490946141c273852910021dc47538a828813085c00984fb0dbe148c145851707ce0fa46cd80b7019e032c050801722fe00fc1c784a3096210242839118881325345438a7102220f2621a8fd685fb2a5478c8a98847b1d8c541407f80fe05ba069c821169501fe03f85df05fa01042848409136a034c64d83330ec6323207dc2170db60d2c284815f0a525444a99906701ca1ffc35486a70c2e17843da87f301f61d1a069c0d30bf208f445883c888130d2c0548c8d094613849ec80b701663ecc1b394b9169a32742e98e4119350db627e83670152281203fc0150811014e1f385170dbe0d0406985f909f652e4a989413047a366c01d869706da014c03f80168bbf00542048a5e8acb0d0470c454589ca139c4a5440988124a9a2a0c4e709c2250a290c4e51145146e2708f188a07283c3de8a6e89af24d41c1894a896713942708a84816302ac10e92d30756005c1d480b088130cfc20444938c2a23ea235c5db06621c12219c0ab04a502e6273834b0a1254449ec8529009a02e440091130f7a140a203c4e709c227621f4c5170dbe13ec26b884285fb) (ReplayFast.packedGroup 6 0x148c39d8735066a0d4c151819509f60354043817d238609c40ee80d926da49b422291b926c1021e06a818909f61afc04381e10aa215540f641e18be6109c0f087d4810f454c043417d85820cd4a45869702fa1aec0f48d2f237a521a0bec2c1066a05f20f6c1ab058a505c6ff41d980161fe4291843900161cec39a82a309f6062419d81650756062e05081428313151c2a484e282c71a540954087850209f431d8635063e021a099ca03047a27ca098c2c1064e009c16d412da9322002095c4e50e9a471204cc0d106ba501c099812d0316028404c410380e6119206fc38b06c102f618f83112905021e3d88558808f07c418f82211d06021a009c16f0026496400540138016037c0b7845100161a8c00580131a85007619784e702d9004e00e8451002611840bc81630016096c29184ab09463abc7d48189020604c489180f101e602647bc90c91e72154c03e8047017a1da48aa880f05ca130c27d91ab08120e3c8c4410388a2004c23081890946148c255801d02f2002c12d86bf01e209bc0ec401d8016037c00581ed003a040c6fc83ac820705bc228801308c2128c29184ab001600746a181891d5e058c27e83e710190076005801d1a85030e2d885b70219007600581ed08a2030c351801c8187077433f8131025608842228016803b114400984610a4612ac251800b03da0d7476191b91fd2040c1888d910506148c25584a31f5205e412d91ab01860ec403b876b1e721d6c00e91068207114400984610946148c2558eaf00160d740818163065605bc228801308c2128c29184ab0d7e43dc7d4890b001605e440782771bda41a20f6c18d001603440058d4302de1214005835d06fe0dd4188827d00c207c409580a1013203d42a994770ce600c40f682de86eb1214228801308c2002c1bf835d02c6148c25584a306ea3abc160813102560c9c050822101ea154ca3b8673006207b4170448580261184005835d0dbe0d046a1848502063a8c1ba44859a860d0436f835d02c60b0409883270256470c8ea822114d90bf636f82fc88a305bc0058523032251bc39d4445838252048fb427f863e0b141ff827e88731b8436f8734883b07842d8821086eb3b0ca438103863e040a009c191002508c629688010ee238a4118895086730cd48a342318462044456a423192a205b41978a9e802705bc0059259002503be15383410bf2504c34c8697046234ec07786750b3606aa009c16f0672004c005837f06ea1074052809d0e8630da20ec5230e7a0fcc068817902c6096c2518fa91ef23abc8648d430312018c40782e5018646ac261876925060ec48aa87d108721024876841b0c9e0f4487444099d5e104474c90b522ee43a21bfc0d106ba058c14c821b067a45440558e8115610dd619c8013254507b62b4939a8027148c39e800b01a20d740bc825b0026501c6848133025a028404c818b08e607b423f9153094607667d48f7921ee41a403e804f0b2648040ec436f8532086c19e8e3e867305bc36f800b05fb13ec172c84f067107b614f8d5481330884914407f9b2e3bea005c07f0016010400a809882ef252c5428ea7143505d6370851d250d02660b7848f066a118404c834b024e33e418b8783096a216468086a503da0d44160817520b23a5c16c91bd00c2009c09d801102ca545416084e109ce0cd40bb8885032a4c7c4ee417789be38a479f817683db0264230813d062e13842728127091e118429184ab202e316c392940f18b902660b7848f013234f4259848d0ffe200488687e103da0b94282931f10f62a1c3b1845d0662042479f8a1c85cb0dbc54c41eda366026619a809905ca0b0417e84e5091a20046ab819503d90bf604c816f032a150424681ed05fa1ffc400910d0ee21f8498f8a871d4e4f7c3f78a1c85cb293424287ff221a0b9452b409982de123c19a85050132139424688010fc2444c11e83750582355c1bf819512861754499437f85821b9c509893508ba058427e810902ee4a6a1bac195149a48ac49d423d87060cc411e409982de0cd404c888509662a1424688010fc20dd42ea8a0286eb12cc24688010ee22a1450d8ea7032a252a0bbc17722f21554956409982de221452a400b801601fc02080150131073e19f8d48813302640e7816f14ca139424688010fc20dd452e85fd09ca123c2828815088624f479f810925ea4bca1baca0d066214143b18a5c813305bc1a08e1901320d2c18b8cf909c21e0c64a8859263d026652e8a6709c20dba005c07f00820054005809906ea36a418b8a65127a48ac52e4375891e05bc79f954502120c5c2468a6514ba20043f0845c81331024005c07f008200540058099039f551418b409989661234400911314c628341c18a6480170054291800b0339021664892e91929002e005807f08c2010400a80850a461cec25584a302d20dfc48580ad01d603cc07883f3015e3ea479c80991ef1002e00a85230016067207dca0d14ba3a9c49e400b802a01fc02080fb001505d61a58461062e049c25a8d010d4a4c0cac2918e81f701fc020808589460d2c2828317024e05d467c400b89fe05841a08461010a03ac0b780af1a9202a407980fb05820d6c94d84d9083a17b43e782272606002c8f640fb82de118429184ab094604f413d80a907e605a47a88f831df6026600d83b106d902161bf81610682))) (q (ReplayFast.packedGroup 6 0x5ba05cd1b3096e002c0ca8015008215bc05c89971272266428483170696264c1d5811b094626441c893d90d2a25844c480b702560abc055809b1caa03d42e98177002d02e60ca91b3046e0f2c2519401147a236405c42378ade148c6158a45062e128c610811b18320e7c0888c0309620f22118c59b05f108be1b292d280ab015409d421d8c260c0a0f5c4fb0dbe52e41f383ab0b2d063e06a8e22824b0c3cac840bb815618141a2868c813f027c2478505031e139429488012226049405d801303d6360c18b82ff00821bb437782a70c5a174c33b87291a6d07ae8d98a36831f049405d809f002629140c78999032a2fea0c7c1270026123c273831725162fec02080b703d5049604f8125032a004c0c741258a0a0494009821d1336088640a8c1a843b027c28284e500260ca40f8c93903db205451e4125813e004c0928195031f28dca078bfc824b027c00981ed024a29144cc818f185d07b604f8013146e2ff40c7898a83c313844c841639272503c4cd409f813e05ba05dc16f1a7a058c05d41d9a81e299205dc16f0a4602ec0ce41c381361f0a0cfd3210a8506261ab939c830b0cd411b4183863e0b3a0bec4eb08b903e676480f882ef00bca3b416789da4f7a0b1c565033d058624183f482b3152c3a5412d81460dba091c299038504760208b8e8137026c10e411386be222207dc11d023503e618f890681df225c12c40cf819e40bc1178f56819f412455b9088819b142409685288193178c0b340bb868e3862053c34f06962eda047c245018900763ff911128f220043b884e7065e0074acb808f01f244440af80038dba0d3c0d28002813f496400a40898ba600642084003a8f2000c59340878d2a26ca029c2d51fe5006e0ac8c8a8027006c00986e100160d7c8eb816f00a6186419e821b053202ac044836f04aa38440ec801680a7002c00d852300ba021a009c16f00360cf4005821b1b72006c005829902de02ac214833d0436093c013832704aa174c009852300a6017428484a3187a058c61a401382de002c009801b00ba086c14c80ab225a27e2029c05d0bcd006e0b784a3019a027c45488012226139402980a70036002c47b8b551d16325204fc053019a029c00d800b01760cfc0e7809f09c2551470c8c94813f042428485290ffe20043f487e1013e30f46548c9310e6326c093912b0d9223ba04fc109067e058436f8e192826062461f8c950d1e1a5c1688357156a44ac75882f50d723272029c0cd014e002c1a7805309ca22a4a8893d92a66200409080b70d4a444c05d80af039e027c0898017019e2cdc61a86951cdd021e009819c80a70334a0780cd014e006c00580bb02c20cfc02984e12a8a30d464686df2826062455a835705821a5c0438eb080a7073c08980af069e1c0c005951127b254cc09080b70d4a027c00b80cf0192014c61e40cf86ae079c69340cd814e03ec06680a7019d02ee05380ba819f139428385291002444c0098a0d066212ec52e40cd819e029c00d8013001629940e7808901de03342ab40cf819e029c07dc01314ce006c47b800a819f029c00985070a8214a4400877101f5029e0ca84a302ee033c00d800b0a121394294880122261ffc69e82a5066a048c16088612942355c053941f13b9048e28484e50a52200488987710ffe1b6c69e82a506a605f419988150ffa246c88e8b3b0116174c2f085d70d22048c62e924311f1048e886911102be0d3ca609479271a359410a81230b1e1e6c25e87b482fb142427285291002444c4d1869502f905de25180cf0036002c1528177058221842728335002621ec283852910021dc48898d57030624d20bbc0131276500452640cf832a006c00582a510c205dc00d8d3d00160a940c285091c521b2c3ff880129421dc4067418582ee006c69e84a3030905de00d8d3d032a004c00d800b06a605dc6bd8a9882ef004c2a284a30a0e14a4400877102ed04d62728333026904ce1d1836c819330dc61a8c3f09c20ca205dc013254d006e00d816e810f1ae48c7404789ce4ed40b5401b810e002c04483f30026148c02380c9033a05a419f80a91a92155c06680bb053e03cc09984b10946170c8648f3900360f0c87441338a460ec41d384ab0946006e7bc8fa900363ce205dc1e7019a148c05d84b1094613147bc8fa920d204cc0f380cd05020364037859d1b4104ce03e85c321d203762c6815a81930d5c1804047810e004c29181e10956128c09e8417010e0784251852309563abc009800b011203240ce833f1a92155c06680a909fa07c409981ed06be062402380dc83e3033469941ed894627e42848add0a52200488984da83c3002c0448523002603240ce833f1a920eac2ab41338a4602ec25884c50b8643a44fc8ad509c22b6c3258dcf15d9032600587f90192021c25185230956004c09e901700160a8c19a8339032a0784ac484a31c5214a4400911315ae049c09941e1810e002c27d86fd03121a5c32e40c98946002c043833905460654291839f096200a426285c321d203240c481e08193002c0438339032a03240f0c2310caa2b6a064c0871d56002c27d833a8113088406483eb013a02220ecc0cd07b9021e00587f9010d05f671481852a5a258a023c0a9015e04f4023805701e903760b0834106be09fca45832b0d2e08841ff80dd1f11021e0ec80130016) (q (ReplayFast.packedGroup 6 0x14446b78ca9187a058e35b82368233324c4dd808b1d6e1dcc3f18111093613b464488e106fa10c47e7845b194a48d401b844115d604642da8011187a39b405a410f9926000c6508197137614440898c7d0936044498b810f005205b40bb8da31e9a3efc0c48fc902c608aca8e841116a6111c1d48d168313000c6508197137604440898c7d09361444087802902da05dc7eb80f31dd60f0c5758fe1056e49120bbc745007e23a20b6c0ed264200ec207839b1b3615dc8ed8fe11fae0f0c7754163819e094c5a94113873e000c65081771936058c532850d024e044c649816d032e26ec61e84ed0222353c0b086a505fe0c2a0bbc16314ca326ca078ca882db000c29d8ca08227000c65081151926000c65081971376326c28681770a2a13b4088816d0a7a30f40b082ff06964f9c5da876f22222bac14f811282f30444276848b088614340af83f082db000c64d848b1376049c65084f50a72322480b811109da122c2868179027a46f46a791b90d4a3f5c6d2876503b60bfc0b6417da46647b20bbcca902c607620b7cbfb078e2baa0b1c003032632820b0c7650d921cfa09ac003032e3282095c3071951043e0018ca109ea204c1bd84f9137632241d8839726424674a8e803502562d4c0498f731dba0f0c087412b84a60aac57541238ae6487a08ac19314c9043e85193211ed5042e37186e5021903ee18692d881cb109496740d18b2a0622066c0ab1b25030605d8f6f1b0a1b3c88040bb8d1e1b246c286d521cd02e62ee8a5a81670f340b080b30c520edc85640b3878655aa04fc003148102662d58ae8811b31f42438c92810b144c26e4047981e30641be8c028083486c2ed85d916bd0076493844c802b176c2ec8b48802712240be400b8d061132001c013001605bc001818f01660104283801d00290106005816f0006027c05c818f18450056005816f0006005469e809f031e308200ac16f0006002c15380b3008e034400a8333010a141c40a80410132029407a817700ea174c07284a117fd010605980850a0e005400ec8150006027c60940158006002c0b7804701a20a9c00a8099014a03d40bb85f917f5005604f8bf48007000c0c880b3003a141c00a83330a3e2fca00ec0030322021200ac00303222fec001816f05fa002a001c0b3019a141c001801503da291200ac0031486007405980150a460e7c51e811b1472128c0888435242a3f5a00ec0b3001605bc05d8a09065e28fc56888010ee24f9c51e4003819a141c07d80b30016007440a949f182e02cc28388150666139c0ae800b04b604d4060810f02161ff4001884107062caa00ec01d011a125c2508040811b033400e80b309ce023200ec0b309ce0334194850702de002c12d8c2101762cb400e88751825033605980b9148e142411080b9019a125c60d40cd816602e4005816f185e02ec59a832f09ce03340888c1a81f7021451b80b309ce05bc1a7832917ea0e7c24f8114816700544c58191002a09bc49c80b31326005405c899b069e05bc0f081148167005405c8162815b1a3c0b34003a222000a046c34f022a05ba023c015254d01061cf8bfe802b0654009804117f602e45fe80ad00162fcc24b80150d3e023200ac195017202b427e801506ae2f9a020c195002607cc0098195017202b40c68a3717fa0ca40e28bf4802b048c01380fa80170054005401f83d60fa2005c0410166141c00f800b008e04ac0f8408d811a0392023c0b30a0e007c005816f047a150449c8a45147a125c0888f19008e21b4521423d803e002c095c195146d02ce00f800b0172291a00fc0410016007c09580b302de142440a84e50652304c28b82d2816704ac00f800b04fa1394194850902de02cc4c8823d132502ce0b786e7032a0d9c05985d30d3e039424b8bf284fb007c095800b09ca09f44cb82a5132109f6272819517f20a945f9412b803e002c0958509102a02e460d412b801602e44cd8195010b02e45fe401f803e021413e812b0016027c0b785090542308411e8c188257139c005812b04fe30641528c2a84ff05bc27d86df001602e41f3827f0756145c1f48d9b016e032c050801706b245fc24b84a1071e2ffa13fc4e718260a9460f427d810a007c005827f013e02e413e8c2f03d605ba13fc00b025602e413e8c2f02de02e41f480b709460d6213ec0b91845021600f800b010a09fc13e42a182de148c150427f82de027c284827f13b608f44f1427f82de027c0f5899284fb021400f834b04fa09fc15a89db1c520a944f642b58a2e05bc1d583e701721b7c27d83e91b3602dc06580a106b2005c8bf849709420e3c4e0427f93c234ac4ea427d8652049c48b8406810b007c00580b91335007e13e8085013e05bc054819504fe14240b781eb0a2e324c6cf801e84ff52e464d4085832a02140b7827f038a32946499545054b125c78c427f8a46326464691a90a35021605c8329299e13843c18859010909f613e816f0152065405c8ca9193a1014431427d832a02e464a84e1062d08f643a8517056902e600980b8846f351c24040b9846e027c05c8bf5046e02e49658be6846f08dc11e426f892e264211ec041002a02e4291816f001628dc1a584a3047a0c5c9ec8bf5016e2f9c1f48454847b02e40f940fb868621a414c821b0f1e03ea05cc0b9046f1fe40b7412b89ce0c5a05cc0b9110a) (ReplayFast.packedGroup 6 0xc5c7db81511df90c5e0a581471dd9098e7f68147203901fe03f815702aa3b8a0c3c323004e0b620a0c695059d016e02d80090281016e02d80090e720bf4135843904c60c5c15b83470012023408c947924ce1df430991130cee174c48d8186862f09ac13182b7068e016c0048739011a046421c82fd058204840a78127028e35441b7816f062e1dbc42093c7030f08842e8818705690c5e457839f26bd098e1a3805b00121ce4046811905fa09ac21c831708ea0f1c0a7814b028e05bc9c7861510a61dc48898263278e08842e882b5297e4de41b3832884c743c41c08f4280b710e417e826b06b6002402d873d2422002439e916506de124418b808d09560e44755869521ea098c2e8833f056a4a6c2ed85cf273643b2131d40104410506131808c80b70bf421c81410672016c131c18d044205fea00839080b709ac15b843906b60bf4160817f02de18b402d417f88724b2c21c826b05fa050419c836f0c56098c4208187056a0ab40bf426384c60d1a0c3d41f0721016e6a888730f4246f41888325056e0b0431681dd1aa2036443981870502016ca154475868e046418b82fd078e499c30a816e834b002439e41818bb219a20bfc35b10ce1ad435783090ab61cf2011c33310f219a43e38841004644440d2817f08ea0602243cb5d1c66193432a90f8868704d41af834310f20d720bcc1790bb20622242c3a10b790c3e187933888cb02ac20d9317086502c66cd84470dfe02c222ec12b06fa0e0a21fc0ab0bfa106a1b8c3b7087d0bb65fc819b05d9000e00183708013000c00441a78006069a228c003299910fe001843e889b000c85c444580062142220c00329c110f60018b608877000ca384439800630e221bc00327d510d600188f2885f000c45c441780062f72204c00319e5101e0018ccc880b000c4f443ff800610f21fac00317410fc600189a687d7000c62743e98006310a1eec00318d10f360018c6a8797000c65943c980062a021d6c00318ad0e460018c8e8717000c5e64383800633821bfc00319c50dd600189de86df000c64b4361800633a21afc003128d0d760018a7686b3000c5284347800629821a1c003151d0ce60018ca08653000c6424327800631e218bc003193d0c1e0018c0a8607000c60a43018006307217ec00317ed0bb60018c2485cb000c61342d3800630a2168c003167d0b3e0018b7c858b000c50b42b580062d3a152c00316d50a86001889a852b000c564429380062aea13fc003155109f600189fe84df000c56c426b80062b9a11ec003161508de001896c8443000c4db41f3800627aa0f8c003138507b600189cc83d7000c4ca41e18006275a0edc003161907660018afc83ab000c4ab41c580062bda0d9c0030875063e00184368313000c5e2417d800626020bcc00317b505be0018bb082db000c66541698006279a09dc00319bd04d60018a908257000c65a41198006328a08ac003199d044e0018cf6821f000c5bf41058da61b340ea40d78b8a44ea052c11b1caa12b2048c72722c902360018ca1022a000c6508c93014a065c4dd84ed0222044c63e808d194a16ac06b8737195230f4048876f02d62bac5fd808b0f8a0a541608db5176a5424987861523e243fa048c0d7195202346528c3d0a1e0242052c0031942023465280d71952324c5a98193032e29944dd850f1d4e30f43b78091a21a37040b78bb4811b000c650808d0a76000c650819314ca2bac15b8c93022631f409a89bb022230f405280910ede3a9c5fd8b5305821bdc6da8c890d1e1262048c00319420adc05280911936324c0898c7d026a26ec08880d719521444888910d164e02dc082940509320dec64484f507560f9c8c0929d01420ea42fa810b1b35041615b868f1a6e4e3416086131b6a377496986790cee0fb421740a5992604d44dd84ed0222035c65487df0fce44443bc8b2702d602dc04580f500e6029206bc003194202340488c9b0a76459461e40a5800632840488c9b022604d44dd88e9014902460018ca1022a000c093850d011a328429d80910efe1fb424184670886324a048ce87299e04aa046c1050122326c0898c93011a035a082c0030122326c6508193024e299206bc135137604440878003012232840c98113026a26ec08880d714ca144c64d81051b8a371c7da8dc902f2322427a83e71a1a137408080a0820b000c0888a651942144c64d91ed0276369c6d18da5020a05e48fd8c88821f48cc0318fb481af40240be8fd6814b000c6448ca10122044c1cb80d718fa324c1be80a516a6024c29d8f6881af000c65080911926044c63e837d194a10c43df40a5822632241cb8003194202440898c7d19260df40b4811101ae0ac404d853b0149035e08d8d370c223f4a052c0a5187a351c1608aeb225a0c6417b40a5817e029495e82ed0cf5029661e86b10d7209aa048c003194214440898c7d032e26ec0878c9309360444052811919120df47b28fcf0126024408d8b5301ae46e4a0a84810b4630f43588f75214609ac2188ca481af2d4c0898c7d192632241be849b007a40d40d98aeb0f160aac3e287af20e6174c149843101ad046600180a51942043c8c040a5800632840cb89bb192604440898c7d093613b4087819314ca022c0768eb701661dbc3b987e30232029404e816d0882505422d8fd7076e3baa0b6c0031942))))) (q (q (q (ReplayFast.packedGroup 6 0x66c1a286df095a04f41ea84f089a706a4004851303d2138c29e40d780124d3c1ce860101ae06a41d1812b04f203b4177c53b016509e62cc85ba81af00241fd86010e461bc4120934f068a003406b8279121e0e8409584ad01da134a06bc39f01ad09e62f58279258e0bbc35f40d79caa035a279c36b236a35da06bc12b01da038c29d80b301ae4a242f5836a89e30bac1068ac289b700243008197269e1bc429d83e3090a36d408d44d3907602ca25cc4ad0a790e761fd84b90c020e72265cf25029e3be225cc34500120fec98d88988953001400388e2891b134c2248e7b002d0a369bd828c883b387422243e982222caa1e5ca0d16aa1c1c5a543c780ee10720d6c5f5035a042ca6c437d9cd206b2193c4cf0962184408d845104923f9a15fc1910326016a147c37d025507c619f82be825704ac0f884f309b507c60958bef02560c9c0f88c7f0c660d6c1f4428da2b2046a0f8c12b186204ac27984db0256123452c84cb0256123452c834f0a1e0c9c146872d18f607c43b79111221a51e4593938d1b821c2409080b70c262ea4352913515bd07c627981f102560c9c1478c7318ea1274278828d1b3a2fbc75b8b47011602642c0853b1eea1bc42548ade851f04ac2468a59064e13cc0f883fb0a7e2d1c4478c74851b04ac193848d14b213cc0f88c75051a1d741e38b46851b04ac193848d14b231d427b84f303e20a346b08b471d4e1dbc8888b27016e2fbc68f84a0851b04ac63984f303e20c9c2468a590a2231d427b8c7b051e2d1c7538d690ede2ea41ab80d5051a197a147c12b064e13cc0f8848d14b214441e58c75022213b4241834f0a1e0264456834517520a3c9ac8dc10c2a18042f7868f10a64cc425c87e1016e2fbc75b94050d2e06ac200836b0b4239c21e5c12b064e13dc29e412b833613cc0f88009025650041e54129813204a2279c197032a0c9a265d40f18ed130e26184ca829305247a64249849207aa273d317275d07c60f8819b135d0fa6618819b07d1136e4d78c75280231f2262c65521f9047e1608351023d05e60bc8416892746cc0f94409866a4aea178c4f308d6090a16ec72d15f1069e0d38328853b0cc415a416980120f7209dc00900b606540b48409280204ea14dc29b22d504c60cd813084ef4254324909e826304c414a81910262027c1428131295a0b4a13ac195080907de8488645212507a627b800883cf0b14933810e810b13d41f38084839b08f413f81d5104207120c3ce99083504c619a8195033600240c38109039a3a5c06c81e704ee04c434784c483cf073474b81e903ee41620e6c1cd05e2124a098c1e705820b6c5538130839b061c0cd800903220a8c70e82c1066a01741ab936d04ea0a7438682dd252e363c8de82db0e6a1c3433386bb0422152c0e642dd86ae4b0a14ec2a3058206440c381f704eb167435c944923d9061e19a818703360024a804187866a4aec0c382a31d2e41640f381e9237e231413b81f78336002416082a328920cd402e84db030e4aec16e9501237e3a5c14e88c503ee4c9c13a80f489b7066c00482c1054651240c88195066a0d5c318810923da351ca41868f08fe0a74262c23d01b60752249c2c11aa2124c1608d51033606540ea940103b1124e0cd8453801208f21c5c2010ee23a9c1c142bb81320aea0a4c38b02a6052476d438b9e92053476c436da33a552a06bc5c501ae0e5405942b18b221d9a157cfe31315075e1ca951d03ad0aae26286430c8a192487e4299a8020c0a124c1110605091e69f913f23a508eea00838a8473026405580f525e60f4c2324099855e026426d836c80470ccc229802281330db42738247047209240c980f105620aac14c82af156612f404c419f94ba124c64a4099868a13dc5718ae113f213a408893a902c2144c57284ff051e14f411d84a7033e2b7c2e184310132379227fc723073e2bb41d48adf0b86185431f843101324332273c36d032e0aac1578952848f0ac415582af15d108e615782ab05622ba412482ab055e08e457042438c2a4e3c93393310a6a214a011c50f0dba008a11cc36d09ce14ec1218239048e092407980f105620aac15784ff011a1764000873715863ebc56744ff91324c8c4098f7502aa055c7738ee908023b6227dc4850b85139e1b6819304860abc123828f09b7065c15584da89cb407479e81451fd90cae3888dcc84e70a1c17a424986da13d40cb80eb01e20ac41558299055e36648c080cd1a7e08ec12382490be2091437f88bd0a2609cc0b291db0642546416c8be684e7167c08584f50822111c345832b04e614f41e784ac86db0abc155826a815f02bc1b644e387560e8c25644538a1e53aa170c81305c215f422944e1824e26d226fd33724c5136e4a98ae32802023226cd2cf1ebd135e5d6834b14b90e5e98b9489072d131688290ff0c9e437225ec3450bde33621cbd35d072e446c7c7416d82da066c64344b789761a5442384b38fc6059a251c4f70f81128627b8794893f06a474e4499856a0a2c0b74497a13a538c84b448d83261232247c19100b512360c88326804705742ec8022891300241674237846e066c4b244758e5a2062020c04116dd10e61518438846b15ec16d4171865e05c411a443985660a4a1c0c3e70a260e021e3cea70a7e1dba1c0c24508590ce62aa92ad1d590c8e27a929c862f) (q (ReplayFast.packedGroup 6 0x4ce1e4819b14b9046622481628007026400182b5056609fa001c0990266002414e843b0276123c001818d03b20a2408c8407026a023427482a3056610e413a8217066a0b04049822302e20714084851d041d046608c843902de0a7c1354119813204cc004829d0876076427583310dde21243cf813b26fa04640d382b3039904662478119032a0d1a08cc003067e02640998009053a10ec0ec84eb06621bbc424879f027638f40d888470fc6063423581950582046422a82db03e20b6214ec2b900b506360c6805a8443167c92341f182121a3c895836e838b1e743cf910d10924e3c9bc8112831b0264159827f0872076404c800902660acc15c813b08760f7427583310dde21243cf81c5044606540ea4133801204cc04681330566114a099c1d9026604ec15c81f10ef206346a98220831b07c43c2813302760ae415b82a7052606341a380eb299e0f9c1b3836f0cca37720f8c1d9013204cc09d82b9053a213425d413383b2026409981f10bb6500411b41f183b213ac04c813304861bbc425852f03e20acc9f381d483e307649f382208267190400180eb09fa02a4004809906ce34fc30481330b9a48a40f841d983b20acc1c842c58d6e1dea121c333066208da087cd4d085e043c12182c48787143409387e908cd012604c804887630ec42d6438787620ffa0c7c3b1070d04ae1d8818e80d701ac09543bb877604aa1dec3bd02550ee61dc812a8783129409543b7876e04aa1dac3b5025501a6034812a877f0f0409543b3878a04aa1d0c3c302550e761df812a873316ac095439781321192139c35b04e50dc61a08396868b199c7d641638a32058a195c29f078d0c8619a82d8862b026424f42e180420dc207cc32101f10ac602782b08247198409142cb813210ca0acc55502b10b0e0f4862684ef0264702424f8732086a120c4a10011086e251800883ef18cc00441d7813221120e3c1e92ae5070e0af845e837b142c3564133800a04ca0c1c10b1cad056e2c9815a82930ecc095412d86661b6c18a87bc820f126c09540ff85da201c5a840b3890e38cc05981f681af11e423e8410816738cc324864f2131028e0aa8157246a3ba203fc24100fd025e29b80e480e303941d7406f80e601bc00b400d800e003403c404983523b4a021c4591379009626581572a91003e05983e30255002e36f81e900e2001c0518099000a050c007809700e603d40048513037a094c378800b0a79003e1a2809900e2028c04b81bd061e094c1fd81e90086075c170839f001e12742488c12801f0d140f4804307f6075c1cf81e9068a0fec02181d70762026403880a3012e06f4129830f05c200fc00486fd0a7601cc0c9819b032e46f400782af1dd605247f38fb51f7e01240124043801201c40518097068a02640de824f00e6065c02190bb023503167fd90090c9a404a04bc0c50012066c5618071000a0d1404b93cb01320024051819b269e071c127830f159e137c3cc40c5813201c405180d701ea0fec00480050286066c0f48ac3038e031418784bd0742393a06bc071013200240cd8f611585002e81d80e5001503161a286df03ae04ac0028007016640ec0728f5e812f028c04c812d2262086ca5183e0811f10c40954071811e0e841cf80090a2603fc5e081e90a7a026406b81c301ea023c03b809b012e01c40c9842903364d3c1a286df03061c0430080c5121e121426e85eb05961afc21188ad03de041c2f582cb01321b141958ae9058609dc32a90ce84ef09dc369908284ef1b4c13b42c385860e743269087029e3ff21ced0bf05df053c80542c3a1c6053c80d418388520d1436f86f104a603ec0c1858324ee1a5c72b40ff8132035c0e180f507ae023e07f800901ae02640e1808f01ea0e7428982c303d214f40cd892905de2094060408f8136026406b81c301ea0e7403780170012144c0f482c30a7a2f040cd8197269e0d14494811b05de2f9c38088ad011e49d21cec0d70132070c90280f4818b031402c844b002d0bbe378825301f6160c42f86a123622f9a161c1e9068a002406b8099038614ec8ab860101ea10a404d81970dbe12b496782ef02360b0a177c1e9001212b41a2853b22ae17bc1d486268587016421184f3002d031604784270189070e07380090386026406b8429073a07a41a286df058640ec224844b05de0f8c1d0853b121e455a177c12b095a02ca161c59901ae026474e81c3085207a41a286df161e112c81d424d937a1c1c4d94241828e053c0a58eea820f082c16d8ac282031494a8a40ff80124d3c0f4863704f1035e080800903d20d1406b915711320e749a7809901da14ec07f83a107c6464c08381ab03760fb475d8e0e820f02641d1884503d218dc00483451132144c9a786a12376108c176813f111a1934323909b1fb6054c7944101801207a41a280d722ae0e74289809b032e026436f80ed01fe0e841d18845002e040426e83ed0ab2046a07fc009269e07a409582410c6e0bba06bc0ed020e002406b8601073a026c9a782410746005c07f84da848304ac13c82ee820f035c2f780090a26065c0f4811b0c4e0e841d484b881af093412080d701da041c269404b809604aa083c34503d21bf40838345276e0b0c16c41078012064c1a281e90dfa144c29e85ef121e189c3418685020e11cc3418685020e02642e980190012) (ReplayFast.packedGroup 6 0xd2ca67877d0ee2006c39391670d4a4fa405c415d92ee2c5c5db8bad065e0c2c393928c817326cc5a58d9d190102b60f88013024e51e43be87710e06010c16881d901321c1c1e589b31b3a069c64040138086069c144809903b20b445068043054e288c10b801314ce1b7428581330916110c52d81f109d2283449e951702ba04442fb876f0ee61ee43f183f908b5004e00182d103b202645068197127a04cc75387730fc6004c056808c808702e4a0780b9008607c416881d90132023449e8a63141a1ef4420910d263e0f1a05cc04303e20b440ec80990172023449e8243096e04ca05cc1f10132010c0ec808d04861b6c093850d02be000c14480b9137a08dc4d98515283e21044a987a30fd20a7c2348977133a1a941a5821706b61c7c10e87b4817307c404c804303b20234121846105a212dc16682b3192a1ef441088411902444467c87f909ad010e0f882d103b2026410d8043137a299c5aa8c950a1a049c1978ea706161dcc36484b28087000c02181d905a207c4078940f127a04cc1a4815d09da0444511834d0e1606f41bd83e522bd010e0ec82d103e2086c1f180990512010ca0781f105a2076405c893c808726f45338b55192a010c64584ed0bba17dc182816086930b440ec839681730b440ec8099141a0cbc10d8a6707c602e452d80930799086e10d81f103b226741ad81f71315086e1f481270a1a076400183eb0682086c0fb88ff0d1e0d2467c877d0fc2059c61a43eb8e462f9c47f8d4f065a1a941858bf287d3076416881f1127a02b616881d90132283409984ed022255d451b877304361f8c05643cd8a160b440ec8099079a28321f1ca63281e329a1e6d4b3078f288c1cbc29f13f10dd61b7800286bf1a3c12041a7834e000a05cca0d0172298a19cc3b7077e42ba170c5510a8e157c6a242d18326000a166cca5058b324425b8c9885672d2c25b8b4c852f076404c80c9811a00545a885db019205b213ac0eb00060dbc1278d9884ab14ec860423b87d208da117d0c1207e4032115cf7321c2100c85f41b59e4a06d479841f383e642d486483b71e7107ce0f990ab077e3c8a0f9c14907763cb20eac00f2a8e16ea040c1d5010214e429b81ed8782432485a83b7076a3ce487480f301ce03b4656908f1f523de482581eb880215c4115806c83c33ce486490b505c243b20eac08109ea46120e1d0bd08063da209bd46b2576170418681ff231d04be13a907320f60edc789408183860204081c13102e1020604088bd00b634bc4128e9681030b040f481c30206020402d833509ce04c4264812f0b6a19b428083970836038c19c822e825f07a40e1810301021404258800f01ce03b420d866325a5040e0018e1d00b5020600181c3091e06740ea81e90386000c16084c9098e130439e873506a20cd446284bf026e04bc28084e70102028420d82970205020609781370582351c8f080812372106c481917883ab07a40e1848f000613040ce873d0e6a04c4162419d9c3a06720e1c4f9044506a60d4813a832344440c841a98876183424c909c8323105ca67836082fb08ec20b4171857e0672030c05b00930fc40048049026205f2024c1d503d6078411b8337059a000c0e181bb0e6a012410a929b2aa61d4a024c1e1046e0cdc166819106be10140e182c11b6a1cd4347834b027605c402486a50d6e0dd409394cf09221df43bf8d0122261d3c25a86d90ca21ba2024c2c11b6a06ec414833700060d449818e970fca04bc03081e50092040c1cf930e82e3078411b8337059a0d440c8835f03861cd441480030696026c28e81ed02e21ea4386878326063a5c3f28121025e01840bd806f035202dc07a41ed83220d7c1a583510a3a05c4309870d092a09a20b8c35f1d261c7c1ba86a5024e12440b841e183220d7c1a58405038604ec36d844106a20cc4145821703d60cd416081e122221e8c92787b519f207cc1ba86b7043a3a4a0f0c5db0f3a210471e942f0dd5070e8d981f303d6075400482c1155a10140c881c302fa0d7c21b940f040208dc1ba91131b6a06ec0f0868f1c2a048454d90590dd21ae435885d30ab61f1407688b483c3026c159872903e6503c1ba850f000651e43c188590e121a940f590591a8e040c33681288387070c0f68009080a0cc40c8835f09260024202940f06ea145c0f08d9f2859070e098817d042e0024202833103220d7c1a583510db646cc0f99379038621020e4c48f06b20fc40e4821f82220eb20e4c48f07e200241ee844d078e03ee33485db05a2000c2e985d907d602ac07d82cb01b61a3c21a833d25ee072412a83f5043e0bc41e6851902b21b5c3cb43e18b1617921e4d2d717310f1e0048249075a0b9499681ea878b0264171836e8703194c26242e389ea03c40758d931a7e0b8c30441a78a2603c407581a686df03ac07883811b250d1e10b8808867f085c145880885730c3493042b3866e3b12158c5112222230c593429b92620c3414d42a38d2a2af214ecf9f07723e5a13fcf631eda0ee47b541af835e090213ac275077e052478742759e220eec838426d89861444208951c84cb171c158859104ca20aa111c19500b506160c2826e841f500409941f1832e000a0ecc19b00050716007803f00fd069e92e86651b25004e0888012831b02dc0bd937f04d905c60f0835f27d20dd20b7d0bb2535))) (q (ReplayFast.packedGroup 6 0x34fc7bd8d99238e491405b826703a60834571414187221c8c649936b0ff22d2c4108c80823314e41c841059e2a41f41df908681df03bc04840ff819e3dd45a440f781e208c42dd40f18b86005489d40ef877e0524790401f803e03bc73c83b31a2503be1df839d1a39007e00f8d1880470d3c01140e585520f82056c19500c1026622e840680d701ac0a483b920f901ae838839d20e9014e1138e3523fd01268d9805a808f104c2b640418cea02cc09d40158b6a15d42b985790092010402380530aee0c8c035929904b2436c116801480d74a6414491d9234603dc86d4053808e0a242bc80410aea16d402d91d90889011e0208049210a081c0248577008216dc79681f3207a384a020c0990a76010200ac003011a03fc2ec8015100e2fc2020c04701321cac2ba857300d601242bc85770b6a16dc12c832301ca02b40488053000604bc1168b4900820a3c36a90a280a7014c86040ad864601ac10380ad020a435a056c0ad01da03ba056cb4901e202b2082d0c1029e1b2480688250841039608280e5008e16d42db83ab0006026c9b583151c9a001c08c40e581ca041610380ed1d39039602485b70a8e491c01240998b6a069400181950012039402485790aee15cc2ba85b7013210541934099820a002409d843b0132176c1528141020e4312082d0d70daa4302023c15d0336011c02485730aea16d439d90d70daa0952023c5b7245e15e402482590aea16dc2bb810502ba15cc191815f0b6a0f0486290a31ce61cdc014816f0d92431c2e28047217623120b7c5db0bb21a540dc415f8ae6057402481050aea16dc0e388990e620c440018be704e20d141e08e5b20f505762da80090e69024604890a8820b16d409d85730aea0bb40e3819b0e6d03c6083804081d70ae48a340e58b6e12c205dc1cb045d02e6237919681233cac1dd90c480d71c8c94c40498b6a16dc024809102da01ac147813b03363242035c0490b6a16dc048816d027615dc2b9806b078202b4076853b038502b60768f7480d716dc2da85730aee15e402480bb00d604ec07280ad207a14ec99540ad82760efc00180b903c20ce481a8f991c9614e45ad825b04c20974056905d068a108c41e90390e1a253c38a82ed08f24c0a072c5b70b6a15cc2bb8049012205b405d83bf01ca038c7ba40e58b6e227402485b5012205b409d80290aee15cc07193dd012d02ee791813b0a760f0478d40b9a0f214ec83940918ae615dc2da8049064604ea047c149076e3d0429d8f30809316dc2bc85770ae615d4048804908364b24165808b011e01843e380030bb6194c15281070d2a12c4846408f8ae601242bb8322809316dc04780490652012404886e70b6e023c0cb8686809302442db808f0af215cc2ba85b50336000c0ca8049017210f419b825121760c1a05cc66902120b7c18340918b6e023c05c80910012101a048c19b012102e604885b70af215dc2b985750b6a066c04cc41b2592002494e84c901da12c419381f3066a1cd40b783dc81230244004808c812316dc04785790aee15cc2ba800306460264046800b25320f045a4853b0122033a04cc5730aee0c8c2db808f0af215d43298003011a002c94c83c1169214ec067833901da3cc2048c0030a7603b40974081800601dca4640438742010a029c1571e51010e7f081452021007e73983a11d21004e69f833a8007010c0ec80990006024414f805305da2c945c2801317e235a40cb898a8027004c0ec8bf50132000c075836f003e0b8a029c091053e010c0298081000602641ba827505c5020600981d919322ebc04c8b4d0006320c6b481971369014e048829f0086014c0ec8b9701322cdc61d800301d603c40cb899d1ad230cc27a8275048e4b4a029c0f30086024405d8003094e014c186808106b60c7418d81970006144414f81d9013211c4967847301ca0be41f381fd0a7602e432f808c8177010c048805306b60c3400181d9073e0b0428880810a7a1cdc1b883a903a902b679990c307420edc87192452161014e9c380ad05820a7c0ec8099000607940fd81f503fa065c05c808d0dbe0d0416d82d90356014c05d8e8523b614ec00740bb83b2000c0cb80b9011a0b041a082db0d2e1a6433540538dbe456c2f685cd1b02014c5e18ebd1a6239ac25383bc81730764373873701721b9c16881d90132000c1e2860d052e0aac87e8a63194e04144dc40b98132000ca5f83c5052e3d0487e90db073e0e82056c2c1053e076404c80030d6e459474981f705ea02340e981fd015a065c11b9401169502b60ec808d0c260b440018289066202b45318bb30696085c13487a5222612ec64840ad86620a242ed80ad105e444c375853b017502b63098659073e0e62048c0430026076415d8acf15862b941ab82c101221adc96e8e92812307645618acf00860aec57682c106ae076404c8aa105a227e40018ae3249e1dbc753819712a5010e00982d103b2026400182b7054e2b3c5618ae513f22a840488aed00861cb404681a715c24de4624884080870adc0ec800315c6026455082a71566085c14481a7032e2b844a985f72802174c8ad808c802702b40f880b90026010c153800303b202640ae872701d62a920aec15d16a902e602181a70171057609380a7192a26f41648e06817302b4241801300860a9c0ec80990006065c093850d02ba) (q (ReplayFast.packedGroup 6 0x27e09a92670225009e00480ad00c205f4024813b01520a2c0568061013e00542478003018a35340d880c7004e09f403b8212804f012409d80610bb6123c22094010cd204240138302818f012409d80150006031a062c049027602a414580150006002411e80c5018f0e641e084b1210d0316024813b0012123c09a80a9015a01841458217065e005400180770422084c0e981b1018a174c119839f03221e72062c48f001204d41a5804902760a2c10b801500060104309838304d245c475340ad832a027e024813b0006002424c809e81530ad40ca806100120b3ca0082a4813f06940b881a9015213f400180150092425c09d800906ce45fc8428f7b0c924282013c04902760d2c0968d4d057a06c41904015804e0054062402785fa005602d80c7015a000c0ca801500c205a42f2809f01163b5a00ac0d1032a018424780c7009204ec004801502120d6407d83dc802b009c05681f9002a0024904832081a3009c05681f9091e031c19a83c903fe000c22680d11b56036c7d881511de9036e01380ad03fe012409d80090c9a194c18b8e991dfe05447dc40d1832a018406380090212036c34780d081b7009c05681f9091e031c19a83c90212065403082db091e031c226802701f2036c25586c90daa405206dc0c70012034606d83dc818f009c05681f9091e000c00481dd03c60344160805b032a0cd4204806105b6042434780db026a03ac08c80c723da12ac0808360818f002400180d100b602b40ca80610092009c0fc840902120b0419a82db0d1e036c0ee8417027603ac2448d69080e387439a84bf1d26031c91a818681d70024056802703ba000c068805b032a018402481f908120424160833505b61a3c06d8417091e04d41a58e1d0e6a166c987835103c6005408581d303ae23140c182150d5e4c0c3f28121246a3a4c309818d07f9034602d80c5832a031402480270b360f5402a40c58012009c05681ff0236092422886111bbe3bc2056c11f00b501562e180150b75009e0568003004e03b474e8055009213ea02ac027040a01dc00a80ad0092123c00180090b7603c42ca80550e6a03ac068879904ee067408e80e71071015600a8049004e01dc2dd85950a9e03c4247810f095e133c06280f700aa09ca062c0490276123c001844d027a0312056c027009202b400a807704f103ae024800300121cd402d80e701d620e41fa410f8092374490181a4815b009c02485c307be02b44b3800904d606540e64101824e12447fd40f78092005403b80f681a3009c0248003002a01dc2dd80f101a101561638054804f009c02d4081891e10dc0bd9479016e08e408a4037809204ec247827d05420a4c17881da804f06540248003004e0d4c1aa835106d205a41378209036200dc9b18444806f0184024813b091e043c1fa4027832a0184024813b091e000c004811f002a0824013808102620504a8c803703760cd40e08ea11d2e4db40ce913b239a0a1c3878093044a3fbc1f68325085a038c74d861d248a0f5420d8101111a04fc21d868f0232193406d81511e51024e2e985cd00324a6a01bc0810006047c0a09519002a024c19b803709a215343d682e90ba6006491d40378006024c19b80810092065408f8209004e005417980f7063e00dc0b740938102000c08f82090282005402481d10126057c07b816f87aa01fa0afc48f1afa46f20a0c0490006002439a841c810300241ee81950102018208fc049030a0a5208cc04902760024244828b082d02fe024800902f102b60248009289d027e40385d301c9012602d80ad009205a4040d4010759012624780090102012402d809f032a018405f813502260e2c24440bf80b6027c0ca8061066a0b042478d57017e080410740bf80b60654030804928020dfa04fc22301330184004829905c90206024809f0582123c004815f00b60d440ca8061017e06ec3b08db51c2a020409a811307061a3c04c924f0fbe501205fc003032a00240a0923303ae0d44160833d023e046491a9483017e1a6ca8481ef236105061a882c1067a05020afc00903be04c4030817f011905066a0917929f620a4a8491b1230e416208cd1b906a20b0419e8d41081245e4414942b2a12359c8d8409f85fa0b4c0048611032a0024247809f00c2000c172940f0602389c08c861306ca4e3442991eb037e0a5208cc295055a0ea42ad4117a1760a0a066c3e70a2e06b201bc78f022e00f401b830e81270824108803d03a1004e1c881971366064c099800309ea144c009808b0156038c08c8b4b24ba325431e862b0dc2024c5d68c911b2a0a2c1a38e4319260e4c0668c8c80270e440c98133002632340a0815da81e32520a0c391032613d469f81971366024c1848c348027000c1c884f523a6174c00c81971366064c1f380130dc2024c9678d948027000c1c884f523a6174c00c81971366064c0998c950a4e0e7c64986f90052002c648801316962eb41cc828b033d04661c881971366149c64986df07ce13d428980e324ba184c9338127191a0eac2b640cd8266503c5f9824f192902c627b872d0a79024e08c814109ae024c5d6839100061c8c64985150dc204cc0558dd5019a0f9c69f84290822118c3be94cf01623232049c141175a0e44001872719221c8c6498b4b0f7a0cfc6a6821705162104045809303621e8c64091d322fe) (ReplayFast.packedGroup 6 0x4362041c03d00362272039c14f200101a6001816f076a41ca01ec00f00b200f4072800301da050c02d802900d200cc05786750b3e108c8d5862109ba11ec22383c1021a03fc2c180c080d30f04029d0e9216a0ed4864403d801e03b400a401b83da02fc01980030782006c65680ed01fd006e0f683c1015e00a405f86670066006c07b80030122014c03180691f26038c02f874101fe032c212903b1b3611e400b803d00fd01a6001812f0c82020c039905d1e3642c4034826505223e640718f6481070094364847f218d01ce2b383b71a323c3479981a30b2209942e38edf08ee186c79b4063a15e023c860405380a616d40f683c1017e199c019801b01ee010400181f901fe038c1b5842d1c4e020c81c8be71bea17a2029c13503da0f0405f86670066006c2cc80030b8215e407f80ed01c602440299153117a0d5c9d290bb1585014e00182811f260a8c55c401b83da04d4688857501ee01042cc8003006602fc34d80b10c221a0c2408063057e006c65680732372378c09b8139002202d41e080fe803702bc33380f7026a34442ba869b0d06120415f8063017e1844058855501a200cc2b0868f0082014c00182bf01ee12040318041026a378c00d91f9027219f4008903b016a03d200dc0f70902018c001801b257646fc0e0903b09ba351c04180f480370afc020832d011a1a1c27786ed1082212c2979517029a006a029c611000646e46f4817b05ae48d409480d90412050c02982ea81373b7478288b31e5d019e0338ebf0742139203cc6490caa41da038c05f00e100ce01986f100f202f40834079830601440c2805900661bc42bd805100060264073866303120dac04d868100f21842083c18300a2061205ec0592a120eba03cc0790f6502a6076818c80f30cf47b0807929da005a019c18300a200cc2ae85470afa15fc0078059075e05dc02d816301520f042c390bf1692041c1cc8b6c81530f040bb8183006615742a3857d0afe01440078059075e058c30686f50226039c0768041057e016c00185490a9602a40578029030e27dc05e84231b3604ea05ec00f02e202f435e87b307922f9a05ec1dd06ae01e414180bd1585061e30681130ba600640078059075e0914029817122ea0bac17387b282e3061c0b8907302de422c5ab905682e3061c0b883b5032241720b8c1712159058e028800f01ce03b402d80030452002c04d87371d12058c1e0818d030e064c1da905d032241ca0c9d0ad208e3e94200806c83230ed42c6925f1f31063613f90bf20f63e74227905e82c745d48d38073091a058a0bbc033030615f40bb41879eca0ed47b9417780a2003c076804101b602fc1e08177219e3ddc2008686827703a403782df158500ce0c18051030e02fc06880db0cc619c409d951d001e01640738189001e039c076809b06d6389c019885f053640e2019ce27001e039c15f828106c60634019824b047e38da0c6ce2704162b3a0c4caf50c1e172caa6413b8312003c8ae813b0389062617d80c0830f060c0288099030b5474007409980b2039c04c83af030a002c30585551c910616303921f1c49060e2cc866d00a9041e1478107214505fe04f841b083219b426680b282fb48d47eb417b85aa1bca0bcc6550ca6438207fc25301fd05de85686d3216503be07b866d0cde040c3594091812203bc79a83b7216505c60a48f7321c61004326816c82df01ac84340b1aa124832004c0b1001105a6191800882bf456c004408f811e00220abc26d001105361588008828311d40044097812e002209fc6c1001104ee2548008826b0b740044085810a0022098c4d5001104b60bb800882431f6c004411f91d2002208ec3130011046646f8008822b14fc004411397820022087cd990011040e68280088203365400440fb9b26002207cd1e5001103de288800881d7129c00440e58a26002206dc72d001103463938008818f145400440c58e46002205fc733001102ce29e8008815f14e400440ad8a6e0022054c5330011027e27a80088133157c0058e46812b519438b4093892e0e0457f90d2810314c40044061877e438202ec0ed001d016e0cd8008809300246cc83d101c64602022c44b0dfd01060cb8008806f4c440ab9304804f235401393451e01009e0a9814d1f7500568c0800980b6065404c805b002a01240018009004e1cd470e4027832a00540b4802700c2027c02e80490276123c004877d0f06444c42c8879068606249c78114804f005402e8169032a018401380490276072402080e5006d010604f805d004e012409d848f0ba602fc2ec808106b90056022826f015201140018355091e017400a8e1d015a3a4c8de80410582027c013833d0092000c00485d3012600643038095046902b6389870d0ef502a6022805d04de22f469740458006027c0138015009200246f080ed1c4201143e2409f813e0174013833d002a000c00480ab015244b40dd87c5063202b46f0837300de388496b8fbd20b25424a0d40a9815202b601380ab013e000c0b881cf015e08642ab40a984de000c01380ab0852017419e8015009204ec0048e1d05820d4439a923b0a3a1dec38682870c0602ca04fc09b004d0176013805d00b5009e00a80490276000c05485d3001210ec0598613004e0d9c08187f9091e07240f385db013d02a6013822300c2040c0b4821f0cd1)))) (q (q (ReplayFast.packedGroup 6 0x3ffc7fa80af01da3d4a057c571080206cc3e9918325d502a61eb83cf200e0f5480e80210137195404d40218ac63c0401083870fb21f5c3af881b08ae0ec47c285890856408a051c0a3013500fe01f80268147039432086530c9a408481181230b2a07a402a83d50165026e0018ffe811f0b24a3c40838332059a03fca37024e2fd203ec4e1127901ee0a0805b011a0104107893c80ef05cca0a407386663292036c27b186d01ae046806b02660574646406ba80226d44de8707127901a6121808c80cb03dc1d283a702162042031c16503150186256800880bf44448868cf9271a327201ac3cf0069015e056839280a746cc068862b0262000ca1f8ace809f06bc0af4005800e001426c404d8886044475b84ed0f55011e02c91ab01ce043a021d00f076a407201ec00301e900ee07b80eb016500d6239924704421fac2a3810f0736001c6d8403380b20e4c8d54025804a00d401982ed00a2000c01d8f170ca63cb201dc0410236014401d86531c3500ee020811b00a2000c0a88fca8067000c02d8032806b00d4020811a806b01440128f4102a23fc2019c051297a2b0a012c07700b62b0a00dc655083d0006000801b00a23d04000801b076e014486d401b86f6023c03183bb1e510006000801b004a00f401a80fb02d200ec00f910b0065007e0b483e7013e4b3c00f403d9d6639642bb8560806b009401a90a70672014485e40358fd6009400d83a9006a40fc3a2919d1fd6051480c4035a33a00ce03090ca804b006c78f8f3b0aee0e542bb956301f5006e00d800900a23d0200dc3a1003600cc01a87eb0002009201ac3a10766000423680351cfe021201ac745072a151c05d403387420ecc860403188da0212012ce7f003f03ec042803b0736152c2a3837880370e848534017806a4c72006c05b011a03243344009801a0024007c03501c203b408f400d8012000c00680f5005200ec990839b2216043c2a5801f010a0ddc20780e50756011a006c3c1000600347898f2501c600242158f330c9a005c41e889d001d005e001800d1e263c942158f330c9a038c0048017003603ec00480e3001a000c7898f2508563ccc32680170036346c68c878901ae3bac0a38efa8037346c68c816d036a00cc0ab401788560034071800900060db407b80031e263c94799864d1a36346400480250cea0df42d3800f9e1a4c5c12f809a801b003c00d80e3057e00241d0800d002e0afc071801b07420034001842b00120db401286750f12010a012c09f01de474a006c00300be050c2158009004a03dc23c803101de0032018c009000619e433a8e95082200ca012c0310011006e15f8009001e0e8400d80250063491c8de81b6804b038c001805f0286002423c80250aee1584042919c804b038c001805f028610ac004810521c63a54326903b010a361c115816c8037038c004812d00fd005e02f889d075e010c2a3922c801f038c004812d0049003607d919c801302f4004800f001a005c0a4839d01ce3e6a00bc00d001e0024073829c801b003c0048aef001e00240738fa5076a3e62004c017017a014c05e800d002e01a4004801b015e45fc01981790061006e076801a80633dd40b6400d817a003400b80030036074c05b80a8804b05447eb401b801200b40074017816e000c00b80f5003605241df802502aa3b9a012d235029e3bda00dc00301ea006c91a802480373a941dd81531f99005e00d80170062000c0aa8fc6806300c401e801b002e05540068fdd0b26497c0768f4a807b00240784031802e006c0aa804c802f006c0068003006202f40358059007a209407e801700f6013c1dc815b21a1013e018805901fa005c03d800d01ba429201ec01b00e6006c05e83b905dd006e05e801a805b166402a401b873a0524006804f000601ac12e80ed224e3d9a006c0b7001a006c016803d0292010402b81551f81015e01891b9029e3fda01ec02d008205547e180312372053c7fc402d805a416c1dd8f0a805b05241df8f088037002400d8057001d006e016839d0292002400d805702aa3f4200dc0310036053c8028041237100b6016803d00820554026814f006201941dc91b92015019601891b9200101367e683b91fb100f60048056805b000c07a80a30049003605b8003007a417c00680f51e4a05440be8024801b01042d380650012000c42f802d03fe006c2df8791001a00bc018831528d6033c11d8fd6805b217c41e8e731cee00b48048479010a03b412c8003214615c413f858500da3dd40198052805b09648518571005a068402680ed0b0e09fc8e0807d0f0e1e343a49283205900f601e83b5076e020c05e906500d2217c82381eb01da3dca05ec59900120152041c009001e3c3402bc5a700a900f605b800320ba00f407a8f1b0296054480192351f9d00f62d3883d000641cc004885f206a00f4856865500ae40e407680151eca05b44598f7504c200cc04c90b122ca445a02bc00320e642b432a885f206a096c4598832807b217c0208009000607fc00d85bf0f220034074802f1d3a106c7ba80cf27fe3f3a00dc0572509002600480ed01050026004803d0082166400d883b248e48cc03f40b1914a0e22004c03d013e05fc00480f7020619b494e4091819a05a2004c43f0232038c41e80e5020205a4087862f00122a8a041c003007a05fc04180f50036) (q (ReplayFast.packedGroup 6 0x7744fc400980b60024046801d002e174c48d884b0a5e354c0094009800a0e7c005801d00b600240898029169a3234753876f00b6327415f811514bd00a60048113003a016c014815d00571434093811109da058417f80830d920c2a014c4910226002c00e809f00b60afc0028a5d141a299c08884ed08863a9c3b78773221a1f8c3fb845b0c260dec8bf804900b90026004805b057e0144005801d005200ac821802d14ba2834533832f0a161aac185402d80b6057400b85ed003a016c002811109da1c1c0b08bfd014e0cac161402b8016007402d82bf14be2d34646808f193900a600480510016007402d82bf0052297c5a68c8d193a3a9c08a876e8053002c00e805b057e049c52e8a0d065e01fc1af80828013014400b85ed0bfe016c15f813f027a01b4004401d802e016c02082bf127a00742ff85ed1366009c4da802900a21c1c4de813f133900a6020805b057e24f4089824c804f0e7c002401d8082016c15f893d000a00740298021937a503c1cf89b4803b010402d8021002e00144dc8027005203ac4d9849d005600b42bd801d0d3500b600280eb002e016c0208003211a056486286550c9a43944a990ef0b92030a015c05b00820abc08d86111fcd00a6020805b1366010402d89b509220afc49e8021011a005c2e993c908860f0c42040278082016c15f893d013e00144de8737281e00ec4da402180b602340208086803f010402d89b8803b000c00b85d300321b8c2238084802f005c0108051000a00940af80eb003e016c0468333058a00840288005000600740b440218042005e0028169071a027c02d8041057e000c49e80e507ce474c071839f085a01f430983a324ce018c05080171379008604f91d302d20084088802709da022c0b5876f081e0274002838d071e0dec04f805b057e019424e804d14be045464e402789da022c0b58779109a02ac02d80410226023403484ba8043016c009401f82d20014001801f0cf6036c1cf82bf000a014c02d804100d5007e1e88004803b0f6c0494017813e01140ba40158c1a1b7c00e84dc8013014400040058012005c0048051000a002402880150095006e00b803c800b40f4002401780a2003200ac009006a0144002400f810e0232006c01700120f6400b800d2192003c00680172192010400480752372202a006c017001201d40208015237203b4001801b07a60554006401b9f960f4c7ea8fed00363d3a00bc3d71a2a001200ac00500020f641e9800301da053c006400f829e0002006d0c9216a43a4847801b1ef1001600280e7000a03b400280590012488c001800f0052050c05680810082016c0198061259e003433c86770b3215cc973801707de0dac0ff806f1aee0a0441c82f90236013c0c489750bca0232006c00500b2000c0a18029001202b4019805b244600b4006885f05f20054869909721fe193461d4015800a002491182f9001e005436690de802b000c1da807918750036004802d000a01640018143005202b4019805b001e003493e8d0304c60ed403c8ae8801b002401680050006018402c8143005202b4019805b0102082c2d3925d002a152c0069175003e15ec5f3953b022d007e0498c3a801b001401480590006050c00480ad259e00b410583ef00de0fb42d3805b0082488c72a8125058e029417b810905b60b0c18c885b04ae024c0064015800a00a402c8003028600240568061259e00b41f7806f010200cc92e805b00820dac04c8d7704a60a340498109001b00344dc400f801e00160048029002a007c0028f2d1a620ed47918021015a01c4990803c804334c401340058b5200a41de83a121563a340108004804f00a4010c0310959007e00a85a90012151c00f83bd074242ac6c58066803f168c0148f2d1a623d1c1da8f23003e1b1c7a2401f8a8e15449db869b095a0e540f4815f081a4b3a00ac0211e7a166400484ad004200246988029012e00240108f3d00aa005405c801f0cc23d0c770842d07de19bc78b8261233a3c8c3208041007a009c783802b045202c2015c3f701bd009e01c8d5a803f00840048d310052015c0108f3d003e015200ac00900423cf402a8d310052005405c8016802b027c2cc8015017201c492e40218296000200fc0030ced005e2cc809f02d20f9c33080cd0d850056016809f0cc24bf48e940058e8a019a000d00f002a401c000803f203a001400a900707a60f3c80b8001004e36043689024800b000400a9007000a40741d0839d1e02005c80b40058002005401f9006800300ac0108015200e37646ed8599070a3c041df90170fea0004330801e800300ac2cc8015200e15dc0108ddb1bb20e1478083bf202e4b9c05c87f520460014337820300024bf47fa856b1ea5001604f867726ba103400280888057008400a9007203a0e841ce8f01202e472491190250d8e409a010c015200e0f3c0804015804200dc04f801506f637641db8f010b32011c0488054804300541ea8101006d005601b80150056008200ac37b002900ae04d901c804300dc010802f203a158c0218dd91bb60fcc09587d322aa063c0158fbb00ee0212010c0430042407201bc03700063ffc051800901da3d4c1ec801b203900de0518036807f028c07280b31ae215dc01f80f8814702a40518f0107420edc80e919d200d028e0548017200e010c05180f3195a) (ReplayFast.packedGroup 4 0x124400189b1002a001c04685d9003213bc370801306b60b0400b912112ee533c3be9113010e1ba200bc0110012010402d89b1002a02342ec8003046e1834844828b12a60a144bb4015803e0046009800900b60014008816d002a329c00b8b5110423674046876f03d20314090911100762ecca678c98802f016c008800b00e6009c16640158022004c02d8027281e3262008c0130012016c020801100160234a008015192a008c34340158012016c008800b011a5004009804126d6009c6468bad0d0e14aca674011800a004400a81e9000e031401d401580b60234a0080d30012016c02086868023004c004805b0006009c008940f186e320c5a68d691b3a2ebc3b79111221a236c0ee8ae48023004c02d800d993a00ac64a4007818e002415f81e9001603141708007027a00340af82c30b920252006c00d0082046c06f4007818a0014089811d001607a406380090082450c1ad81f7004a10ac00d8423002a004400380b48027004c00b82bf0266016c0028a6300f603ac028940114be02340058a37141a0904197868f0105004e15f81330012005c088805b0082001452d8181011a002c50695171ad21dbc511910d0242004c1cf8a5e802f010402d82bf1279004e02d82bf0012296c020893d1ad2288c06a8a67000629243fb86130502))) (q (ReplayFast.packedGroup 2 0x4ca07802711a6001e002800100a6004c02d8041137a503c01389b480030044020805b0026001401080110082016c4c580110012010402d89b1002a004c15f8027136a01f4003850d011a13bc2ec801700a226cc00780010dd204f442091150fd2102a00bc0410022016c4ce80270082004402d8009136a) (q (ReplayFast.packedGroup 1 0x4029801300b6009c0068027000e001400080530026002402d8003069e503c641800f011a002c06d8b4d1b3a1dbc02f86130cf216e4572400f80b6) (ReplayFast.packedGroup 0 0x7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38934 : (runProg 6 (evenMask 217) (s38934,get4 s38934 0) p38934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38934 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R Z7354 u104 104),(R u1 Z8 1)⟩,⟨Z1027,(R Z5204 u20 20),Z1027,Z1027⟩,⟨Z1937,(R Z5612 u26 26),Z1937,Z1937⟩,⟨Z2778,Z6404,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z4231,(R Z7663 u104 104),(R u65 Z226 65)⟩,⟨Z1197,(R Z5293 u106 106),Z1197,Z1197⟩,⟨Z2238,(R (R Z5718 u32 32) u106 106),Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R Z6614 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4519 u32 32),Z7840,(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),(R (R Z5401 u20 20) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2381 u106 106),Z5974,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3209,(R Z6778 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z748 u16 16),Z5110,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1730,Z5505,Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z6150,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,Z7046,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R Z7391 u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z5223 u27 27),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1976 u104 104),(R Z5641 u26 26),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6446 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4306 u20 20),(R Z7684 u64 64),(R u72 Z284 72)⟩,⟨Z1234,(R (R Z5316 u20 20) u32 32),Z1234,Z1234⟩,⟨(R u12 Z2260 12),(R Z5745 u32 32),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6643,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R Z4655 u106 106),Z512,Z512⟩,⟨(R u93 Z1494 93),Z5429,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6010,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3292,Z6845,Z3292,Z3292⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5129 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5527 u27 27),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2614 113),(R Z6202 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3533,(R Z7148 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7543 u104 104),(R u65 Z71 65)⟩,⟨Z1131,(R Z5242 u26 26),Z1131,Z1131⟩,⟨Z2083,(R Z5663 u27 27),Z2083,Z2083⟩,⟨Z2840,Z6488,Z2840,Z2840⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4373 u27 27),(R Z7798 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),(R (R (R Z5340 u20 20) u26 26) u27 27),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2313 109),(R Z5798 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),Z6674,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z5064,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),(R Z5450 u27 27),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6052,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,(R Z6877 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z923,(R Z5150 u106 106),Z923,Z923⟩,⟨Z1836,(R Z5552 u106 106),Z1836,Z1836⟩,⟨(R Z2678 u124 124),(R Z6262 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3633,Z7217,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R Z7608 u104 104),(R u65 Z128 65)⟩,⟨Z1158,(R Z5263 u32 32),Z1158,Z1158⟩,⟨Z2189,(R Z5694 u27 27),Z2189,Z2189⟩,⟨Z2867,Z6560,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z380 72),(R Z4451 u26 26),Z7818,(R u72 Z380 72)⟩,⟨Z1358,(R (R Z5364 u20 20) u32 32),Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z5845 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6747 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5089 u26 26),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z5476,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6094,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z6981 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z969,Z5179,Z969,Z969⟩,⟨Z1864,Z5582,Z1864,Z1864⟩,⟨Z2752,Z6354,Z2752,Z2752⟩,⟨Z3708,Z7272,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7370 u104 104),(R u65 Z22 65)⟩,⟨(R Z1036 u92 92),(R Z5209 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1946,(R Z5619 u26 26),Z1946,Z1946⟩,⟨Z2782,(R Z6420 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z244,Z4251,Z7668,Z244⟩,⟨Z1201,Z5299,Z1201,Z1201⟩,⟨(R u60 Z2245 60),(R Z5723 u32 32),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2934 113),(R Z6622 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R Z4534 u32 32),(R Z7848 u64 64),Z459⟩,⟨(R u29 Z1477 29),(R Z5408 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z5982,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),Z6808,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5115 u26 26) u27 27),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1736,(R Z5512 u26 26),Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6160,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z7094 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7493 u104 104),(R u1 Z43 1)⟩,⟨Z1095,(R Z5228 u106 106),Z1095,Z1095⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5646 u26 26),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2820,(R Z6462 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z288 72),(R Z4318 u26 26),(R Z7745 u104 104),(R u72 Z288 72)⟩,⟨Z1238,(R Z5322 u20 20),Z1238,Z1238⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5752 u32 32),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u60 Z3004 60),(R Z6649 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u12 Z521 12),Z4687,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1498 93),(R Z5434 u26 26),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6018,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3299,(R Z6858 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5134 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5532 u32 32),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2628,Z6210,Z2628,Z2628⟩,⟨Z3542,(R Z7157 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,Z7547,(R u1 Z90 1)⟩,⟨Z1136,(R (R Z5247 u27 27) u32 32),Z1136,Z1136⟩,⟨(R u109 Z2122 109),(R Z5671 u27 27),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6541,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z329 72),Z4382,(R (R Z7802 u64 64) u104 104),(R u72 Z329 72)⟩,⟨(R u93 Z1293 93),(R (R Z5347 u20 20) u26 26),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2317 109),Z5806,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z6684,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u12 Z569 12),Z5069,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,(R Z5455 u32 32),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,Z6901,Z3325,Z3325⟩⟩,⟨⟨Z927,(R Z5158 u106 106),Z927,Z927⟩,⟨(R Z1840 u35 35),Z5557,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2708 113),Z6268,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3654,Z7231,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4163 u106 106),(R Z7617 u64 64),(R u12 Z150 12)⟩,⟨Z1170,Z5268,Z1170,Z1170⟩,⟨Z2212,(R Z5700 u27 27),Z2212,Z2212⟩,⟨Z2873,(R Z6565 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z385 72),(R Z4467 u26 26),(R Z7822 u64 64),(R u72 Z385 72)⟩,⟨Z1402,(R (R Z5369 u20 20) u32 32),Z1402,Z1402⟩,⟨(R u45 Z2334 45),Z5855,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3179 u64 64),(R Z6756 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨(R u80 Z1642 80),(R Z5488 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),Z6114,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3384,(R Z7000 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z980,Z5185,Z980,Z980⟩,⟨(R u109 Z1905 109),(R (R Z5589 u26 26) u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z6376,Z2763,Z2763⟩,⟨Z3716,(R Z7277 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,Z7377,(R u65 Z28 65)⟩,⟨(R Z1040 u92 92),Z5213,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1967,(R Z5624 u26 26),Z1967,Z1967⟩,⟨Z2786,Z6428,Z2786,Z2786⟩⟩,⟨⟨Z265,(R (R Z4270 u20 20) u32 32),Z7673,Z265⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),Z5305,(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z5734 u32 32) u106 106),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z2947 60),Z6630,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4539 u32 32),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1486 93),(R Z5417 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z5992,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3244,(R Z6821 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5120 u26 26) u106 106),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1754,(R Z5517 u26 26),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6170,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R Z7110 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7511 u64 64),(R u65 Z63 65)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨Z2042,(R (R Z5653 u27 27) u32 32),Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z6470,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z292,(R Z4327 u32 32),Z7750,Z292⟩,⟨(R u72 Z1243 72),(R (R Z5328 u20 20) u27 27),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5760,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3041,Z6654,Z3041,Z3041⟩⟩,⟨⟨Z555,Z4731,Z555,Z555⟩,⟨(R u29 Z1509 29),(R Z5439 u26 26),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),(R Z6026 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3306,Z6864,Z3306,Z3306⟩⟩,⟨⟨Z883,(R Z5139 u32 32),Z883,Z883⟩,⟨Z1818,(R Z5537 u32 32),Z1818,Z1818⟩,⟨Z2664,Z6218,Z2664,Z2664⟩,⟨Z3559,Z7176,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R Z7560 u64 64),(R u1 Z102 1)⟩,⟨Z1143,(R Z5253 u27 27),Z1143,Z1143⟩,⟨Z2150,(R Z5676 u27 27),Z2150,Z2150⟩,⟨Z2853,Z6546,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4426 u26 26) u32 32),(R Z7806 u104 104),(R u72 Z334 72)⟩,⟨Z1343,(R (R Z5353 u20 20) u27 27),Z1343,Z1343⟩,⟨(R u109 Z2321 109),Z5812,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3066 60),Z6704,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5076 u20 20) u27 27),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1580 93),(R Z5460 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6076,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,Z6925,Z3335,Z3335⟩⟩,⟨⟨Z934,Z5163,Z934,Z934⟩,⟨(R u99 Z1847 99),(R Z5571 u106 106),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2731,Z6276,Z2731,Z2731⟩,⟨Z3689,Z7251,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4183,(R Z7644 u104 104),(R u72 Z174 72)⟩,⟨Z1181,Z5276,Z1181,Z1181⟩,⟨(R u99 Z2223 99),(R Z5707 u27 27),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2881,(R Z6601 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4477 u27 27),(R Z7829 u64 64),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1406,(R Z5378 u20 20),Z1406,Z1406⟩,⟨(R u45 Z2338 45),Z5862,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3195,Z6761,Z3195,Z3195⟩⟩,⟨⟨Z696,Z5101,Z696,Z696⟩,⟨(R u80 Z1652 80),(R Z5493 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2532 49),Z6130,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,(R (R Z7015 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z986,Z5192,Z986,Z986⟩,⟨(R u109 Z1917 109),(R (R Z5599 u26 26) u32 32),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z6386,Z2770,Z2770⟩,⟨Z3733,(R Z7286 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z7383,Z35⟩,⟨Z1065,Z5218,Z1065,Z1065⟩,⟨(R Z1972 u104 104),(R (R Z5636 u26 26) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2805,Z6436,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4286 u20 20) u106 106),Z7678,(R u72 Z275 72)⟩,⟨(R u72 Z1230 72),Z5312,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u60 Z2256 60),(R Z5739 u32 32),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2990,Z6636,Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4551 u32 32),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),Z5421,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6002,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,(R Z6840 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z819 80),(R Z5125 u26 26),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1761 u97 97),(R Z5522 u27 27),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6186,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3506,Z7130,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R Z7539 u104 104),(R u65 Z67 65)⟩,⟨Z1122,(R Z5237 u26 26),Z1122,Z1122⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5658 u27 27) u32 32),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2831,Z6478,Z2831,Z2831⟩⟩,⟨⟨Z314,Z4349,Z7760,Z314⟩,⟨(R u72 Z1247 72),(R (R Z5333 u20 20) u106 106),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u45 Z2302 45),Z5785,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,Z6664,Z3045,Z3045⟩⟩,⟨⟨(R Z559 u76 76),(R Z5060 u26 26),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1529 93),(R Z5445 u27 27),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2477 80),Z6036,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3313 u124 124),(R Z6868 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z908 u26 26),(R Z5144 u32 32),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1832,Z5542,Z1832,Z1832⟩,⟨Z2673,Z6246,Z2673,Z2673⟩,⟨Z3595,Z7184,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3885,(R Z7577 u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1147,(R Z5258 u32 32),Z1147,Z1147⟩,⟨Z2157,(R (R Z5689 u27 27) u106 106),Z2157,Z2157⟩,⟨(R Z2862 u64 64),Z6552,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4441 u26 26) u106 106),(R Z7810 u104 104),(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),(R (R Z5358 u20 20) u27 27),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),(R Z5839 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6714,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5084 u20 20),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5468,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6084,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z6958 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z959 u20 20),(R Z5174 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u99 Z1854 99),Z5576,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2748,(R Z6290 u64 64),Z2748,Z2748⟩,⟨Z3696,(R Z7266 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4210 u32 32),(R Z7651 u64 64),(R Z191 u76 76)⟩,⟨Z1190,Z5281,Z1190,Z1190⟩,⟨(R u99 Z2230 99),(R Z5712 u32 32),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2891 u104 104),(R Z6606 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4511 u27 27),Z7833,(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),(R Z5386 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2359 109),Z5954,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3205,(R Z6771 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z724,Z5105,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5498,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6142,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R Z7021 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z1019,(R (R Z5197 u20 20) u32 32),Z1019,Z1019⟩,⟨Z1930,(R (R Z5604 u26 26) u32 32),Z1930,Z1930⟩,⟨Z2774,Z6394,Z2774,Z2774⟩,⟨Z3739,(R Z7324 u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7355,(R u1 Z18 1)⟩,⟨Z1028,(R Z5206 u20 20),Z1028,Z1028⟩,⟨Z1940,(R Z5615 u26 26),Z1940,Z1940⟩,⟨Z2779,Z6410,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),Z4235,(R Z7664 u104 104),(R u65 Z227 65)⟩,⟨Z1198,(R Z5294 u106 106),Z1198,Z1198⟩,⟨Z2242,(R Z5719 u32 32),Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R Z6616 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4527 u32 32) u106 106),Z7844,(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),(R Z5403 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z5976,Z2382,Z2382⟩,⟨Z3211,(R Z6798 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),Z5111,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1733,Z5508,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6152,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,Z7061,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R Z7394 u64 64),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R Z5224 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5642 u26 26),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2817,(R Z6448 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z285 72),(R Z4310 u20 20),(R Z7741 u104 104),(R u72 Z285 72)⟩,⟨(R u72 Z1235 72),(R Z5317 u20 20),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5746 u32 32),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6644,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4667 u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1495 93),Z5430,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6012,Z2435,Z2435⟩,⟨Z3293,(R Z6847 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5131 u27 27) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5528 u27 27),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6206,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3536,(R (R Z7151 u64 64) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3874,(R Z7544 u104 104),Z87⟩,⟨Z1132,(R Z5243 u26 26),Z1132,Z1132⟩,⟨(R u45 Z2084 45),(R Z5667 u27 27),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,(R Z6490 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4377 u32 32),(R Z7799 u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),(R (R (R Z5341 u20 20) u26 26) u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2314 109),(R Z5800 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3050 u124 124),Z6676,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z564,(R Z5066 u106 106),Z564,Z564⟩,⟨(R u93 Z1534 93),(R Z5452 u27 27),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6054,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,(R Z6880 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z924,Z5152,Z924,Z924⟩,⟨Z1837,Z5553,Z1837,Z1837⟩,⟨(R Z2679 u124 124),(R Z6264 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3635,(R Z7219 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4138 u26 26),(R (R Z7611 u64 64) u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1164,(R Z5264 u32 32),Z1164,Z1164⟩,⟨Z2199,(R Z5696 u27 27),Z2199,Z2199⟩,⟨Z2868,Z6562,Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4462 u26 26),Z7819,(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1359 u92 92),(R (R (R Z5366 u20 20) u32 32) u106 106),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2331 45),(R Z5846 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6748,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5090 u27 27),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1604,Z5477,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6096,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,(R Z6993 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z970,Z5181,Z970,Z970⟩,⟨(R Z1870 u104 104),Z5583,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2754,Z6362,Z2754,Z2754⟩,⟨Z3710,Z7273,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7371 u104 104),(R u65 Z24 65)⟩,⟨(R Z1037 u92 92),(R Z5210 u27 27),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1948,(R Z5620 u26 26),Z1948,Z1948⟩,⟨Z2783,Z6422,Z2783,Z2783⟩⟩,⟨⟨Z247,(R Z4254 u20 20),Z7669,Z247⟩,⟨Z1205,Z5301,Z1205,Z1205⟩,⟨(R u12 Z2246 12),(R Z5724 u32 32),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2939 113),(R Z6624 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4535 u32 32),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1483 29),(R Z5410 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z5984,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),(R Z6810 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z776,(R (R Z5116 u26 26) u32 32),Z776,Z776⟩,⟨Z1737,(R (R Z5514 u26 26) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z6162,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7099 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R Z7500 u64 64),(R u1 Z44 1)⟩,⟨Z1107,Z5229,Z1107,Z1107⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5648 u26 26),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2821 103),(R Z6464 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4319 u26 26),(R (R Z7747 u64 64) u104 104),(R u72 Z289 72)⟩,⟨(R u72 Z1239 72),(R Z5323 u20 20),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5754 u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3005 60),(R Z6650 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z550,Z4691,Z550,Z550⟩,⟨(R u93 Z1499 93),(R (R Z5436 u26 26) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6020,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3300,(R Z6860 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5136 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5533 u32 32),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u60 Z2645 60),Z6212,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3545,Z7165,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7551 u64 64),(R u1 Z91 1)⟩,⟨Z1139,(R Z5249 u27 27),Z1139,Z1139⟩,⟨(R u109 Z2128 109),(R (R Z5673 u27 27) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z6542,Z2847,Z2847⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4386,(R Z7803 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1299 93),(R (R Z5350 u20 20) u26 26),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2318 109),Z5807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3060 60),Z6690,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5071,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1567 29),(R (R Z5457 u32 32) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R Z6070 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z6909 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z928,Z5159,Z928,Z928⟩,⟨(R Z1843 u35 35),Z5558,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2713 113),Z6270,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3656,(R Z7237 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4165,Z7625,(R u12 Z156 12)⟩,⟨Z1172,(R Z5270 u106 106),Z1172,Z1172⟩,⟨(R Z2214 u35 35),(R Z5701 u27 27),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2875,(R Z6566 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z4470 u27 27) u32 32),Z7825,(R u80 (R u72 Z387 72) 80)⟩,⟨Z1403,(R (R Z5371 u20 20) u32 32),Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z5856,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3180 u64 64),Z6757,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z5096,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u80 Z1646 80),(R Z5489 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2529 49),Z6118,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,(R Z7009 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z983,Z5186,Z983,Z983⟩,⟨(R u109 Z1906 109),(R (R Z5593 u26 26) u27 27),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z6378,Z2764,Z2764⟩,⟨Z3718,Z7278,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,Z7379,(R u65 Z29 65)⟩,⟨(R Z1041 u92 92),(R Z5215 u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1968,(R (R Z5632 u26 26) u106 106),Z1968,Z1968⟩,⟨Z2787,Z6430,Z2787,Z2787⟩⟩,⟨⟨Z267,(R (R Z4271 u20 20) u32 32),Z7674,Z267⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),Z5306,(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2253,(R (R Z5736 u32 32) u106 106),Z2253,Z2253⟩,⟨(R u60 Z2957 60),Z6631,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z491,(R Z4546 u32 32),Z491,Z491⟩,⟨(R u93 Z1487 93),(R Z5418 u26 26),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5998 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3245,Z6822,Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5121 u26 26),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1757,(R Z5519 u26 26),Z1757,Z1757⟩,⟨(R u49 Z2590 49),Z6178,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3500,Z7111,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7523 u104 104),(R u65 Z64 65)⟩,⟨Z1117,Z5234,Z1117,Z1117⟩,⟨Z2044,(R (R Z5654 u27 27) u32 32),Z2044,Z2044⟩,⟨Z2828,Z6472,Z2828,Z2828⟩⟩,⟨⟨Z293,Z4330,Z7751,Z293⟩,⟨(R u72 Z1244 72),(R (R Z5329 u20 20) u32 32),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u45 Z2297 45),(R Z5769 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3042,Z6656,Z3042,Z3042⟩⟩,⟨⟨Z556,(R Z5057 u20 20),Z556,Z556⟩,⟨(R u29 Z1510 29),(R Z5441 u26 26),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2471 80),(R Z6028 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3310,Z6865,Z3310,Z3310⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z5141 u32 32) u106 106),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1829,(R Z5538 u32 32),Z1829,Z1829⟩,⟨Z2666,Z6238,Z2666,Z2666⟩,⟨Z3561,(R Z7180 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R Z7563 u64 64),(R u65 Z115 65)⟩,⟨Z1144,(R Z5254 u27 27),Z1144,Z1144⟩,⟨Z2151,(R Z5678 u27 27),Z2151,Z2151⟩,⟨Z2856,Z6547,Z2856,Z2856⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z4427 u26 26) u32 32),(R (R Z7807 u64 64) u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1350,(R (R Z5354 u20 20) u27 27),Z1350,Z1350⟩,⟨(R u109 Z2322 109),Z5813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z6707 u64 64),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5077 u20 20) u32 32),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1581 93),(R Z5462 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6078,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R Z6931 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z936,Z5164,Z936,Z936⟩,⟨(R u99 Z1848 99),Z5572,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2734,Z6278,Z2734,Z2734⟩,⟨Z3690,Z7254,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4187,Z7645,(R u72 Z179 72)⟩,⟨Z1183,(R Z5278 u106 106),Z1183,Z1183⟩,⟨(R u99 Z2224 99),(R Z5708 u32 32),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2884,(R Z6602 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4493 u27 27),Z7830,(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1407 u92 92),(R Z5380 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2339 45),Z5864,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3197,(R Z6763 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z708 80),(R Z5102 u26 26),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1654 u92 92),Z5494,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2549 113),Z6132,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,Z7016,Z3454,Z3454⟩⟩,⟨⟨Z988,(R Z5193 u20 20),Z988,Z988⟩,⟨Z1924,(R (R (R Z5601 u26 26) u32 32) u106 106),Z1924,Z1924⟩,⟨Z2771,Z6388,Z2771,Z2771⟩,⟨Z3735,(R Z7312 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3799,Z7384,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5220,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1973 u104 104),(R (R Z5637 u26 26) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2810 u39 39),Z6438,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4293 u20 20),Z7680,(R u72 Z276 72)⟩,⟨Z1231,(R Z5313 u20 20),Z1231,Z1231⟩,⟨(R u12 Z2257 12),(R Z5741 u32 32),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6638,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4574,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6004,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3260,Z6841,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5126 u26 26),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5523 u27 27),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2605 113),Z6193,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3521,Z7131,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7540 u104 104),(R u65 Z68 65)⟩,⟨Z1125,(R Z5238 u26 26),Z1125,Z1125⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5659 u27 27) u32 32),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),Z6480,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z317,Z4351,Z7761,Z317⟩,⟨Z1249,(R Z5335 u20 20),Z1249,Z1249⟩,⟨(R u45 Z2303 45),Z5788,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3046 u124 124),Z6668,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5061 u27 27),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),(R (R Z5447 u27 27) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2480 80),Z6038,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3315 u124 124),Z6869,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z920,(R Z5146 u32 32),Z920,Z920⟩,⟨Z1833,(R Z5544 u106 106),Z1833,Z1833⟩,⟨(R Z2675 u124 124),Z6253,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3613,(R Z7187 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3911 u20 20),(R Z7589 u104 104),(R u65 Z125 65)⟩,⟨Z1148,(R Z5259 u32 32),Z1148,Z1148⟩,⟨Z2158,(R (R Z5691 u27 27) u106 106),Z2158,Z2158⟩,⟨(R Z2864 u64 64),Z6554,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z343,(R (R Z4442 u26 26) u106 106),(R (R Z7811 u64 64) u104 104),Z343⟩,⟨(R Z1355 u92 92),(R (R Z5359 u20 20) u27 27),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5841 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6715,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z618,(R Z5086 u20 20),Z618,Z618⟩,⟨(R u93 Z1592 93),Z5469,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6086,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3353,(R Z6970 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5176 u106 106),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1858,Z5577,Z1858,Z1858⟩,⟨Z2749,(R Z6292 u64 64),Z2749,Z2749⟩,⟨Z3701,(R Z7267 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z194,(R Z4211 u32 32),(R Z7660 u104 104),Z194⟩,⟨Z1193,Z5283,Z1193,Z1193⟩,⟨(R u99 Z2232 99),(R Z5713 u32 32),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z2892 u104 104),(R Z6608 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4514 u32 32),Z7835,(R u1 Z420 1)⟩,⟨(R Z1411 u92 92),(R Z5389 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2363 109),Z5956,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z6772,Z3206,Z3206⟩⟩,⟨⟨(R Z745 u16 16),Z5106,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6144,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,Z7024,Z3460,Z3460⟩⟩,⟨⟨Z1021,(R (R Z5201 u20 20) u106 106),Z1021,Z1021⟩,⟨Z1931,(R (R Z5606 u26 26) u32 32),Z1931,Z1931⟩,⟨Z2775,(R Z6398 u64 64),Z2775,Z2775⟩,⟨Z3741,Z7336,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7356,(R u65 Z19 65)⟩,⟨Z1031,(R Z5207 u20 20),Z1031,Z1031⟩,⟨Z1943,(R Z5616 u26 26),Z1943,Z1943⟩,⟨Z2780,Z6412,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),Z4239,(R (R Z7666 u64 64) u104 104),(R u65 Z232 65)⟩,⟨Z1199,(R Z5296 u106 106),Z1199,Z1199⟩,⟨Z2243,(R Z5720 u32 32),Z2243,Z2243⟩,⟨(R u113 Z2928 113),(R Z6618 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4529 u32 32),(R Z7845 u64 64),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),(R Z5406 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z5978,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3232 u64 64),Z6799,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z5113,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1734,(R (R Z5510 u26 26) u32 32),Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6154,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,(R Z7067 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R Z7396 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),Z5225,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5643 u26 26),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2818,Z6454,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z286 72),Z4314,(R Z7742 u104 104),(R u72 Z286 72)⟩,⟨Z1236,(R Z5318 u20 20),Z1236,Z1236⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5748 u32 32),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2999,Z6647,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z517 12),(R Z4671 u106 106),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1496 93),(R (R Z5432 u26 26) u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),Z6014,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3294,(R Z6856 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5132 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u99 Z1799 99),(R Z5530 u27 27),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2616 113),Z6207,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3538,Z7152,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R (R Z7545 u64 64) u104 104),Z88⟩,⟨Z1133,(R Z5245 u26 26),Z1133,Z1133⟩,⟨Z2107,(R Z5668 u27 27),Z2107,Z2107⟩,⟨Z2843,(R Z6538 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4378 u32 32),(R Z7800 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z5342 u20 20) u26 26),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2315 109),(R Z5801 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z6680,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z567 12),Z5067,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),(R Z5453 u27 27),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6056,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R Z6882 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z925,Z5153,Z925,Z925⟩,⟨Z1838,Z5554,Z1838,Z1838⟩,⟨(R Z2680 u124 124),Z6266,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3639,Z7220,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4146 u32 32),Z7612,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1167,(R Z5266 u32 32),Z1167,Z1167⟩,⟨(R Z2210 u35 35),(R Z5697 u27 27),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2870,Z6563,Z2870,Z2870⟩⟩,⟨⟨(R u72 Z382 72),(R Z4463 u26 26),Z7820,(R u72 Z382 72)⟩,⟨Z1400,(R (R Z5367 u20 20) u32 32),Z1400,Z1400⟩,⟨(R u45 Z2332 45),(R Z5849 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6752,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5091 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1640 80),Z5479,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2526 49),Z6106,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,Z6994,Z3375,Z3375⟩⟩,⟨⟨Z971,Z5182,Z971,Z971⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2757,Z6364,Z2757,Z2757⟩,⟨Z3712,Z7274,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7372 u104 104),(R u65 Z25 65)⟩,⟨Z1038,(R Z5211 u32 32),Z1038,Z1038⟩,⟨Z1956,(R Z5621 u26 26),Z1956,Z1956⟩,⟨Z2784,Z6424,Z2784,Z2784⟩⟩,⟨⟨Z256,(R Z4258 u20 20),Z7670,Z256⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),Z5302,(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R u60 Z2248 60),(R (R Z5732 u32 32) u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2942,(R (R Z6626 u64 64) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z466,(R Z4537 u32 32),Z466,Z466⟩,⟨(R u93 Z1484 93),(R Z5411 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z5989,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,Z6811,Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5117 u26 26),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1750,(R Z5515 u26 26),Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z6164,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7100,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R Z7504 u104 104),(R u1 Z45 1)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5649 u26 26),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,Z6466,Z2822,Z2822⟩⟩,⟨⟨Z290,(R Z4321 u27 27),Z7748,Z290⟩,⟨Z1240,(R Z5326 u20 20),Z1240,Z1240⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5757,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3037,(R Z6651 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z551,Z4703,Z551,Z551⟩,⟨Z1500,(R Z5437 u26 26),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u64 64),Z6022,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3304,(R (R Z6862 u64 64) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5137 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5535 u32 32) u106 106),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2651 u20 20),Z6214,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3546,(R Z7166 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R Z7556 u64 64),(R u1 Z99 1)⟩,⟨Z1140,(R (R Z5251 u27 27) u106 106),Z1140,Z1140⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5674 u27 27),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2850,Z6543,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z332 72),(R Z4394 u106 106),(R Z7804 u104 104),(R u72 Z332 72)⟩,⟨Z1341,(R (R Z5351 u20 20) u26 26),Z1341,Z1341⟩,⟨(R u109 Z2319 109),Z5809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z6692,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u12 Z574 12),Z5072,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1568 29),(R Z5458 u32 32),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R Z6072 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3331,Z6910,Z3331,Z3331⟩⟩,⟨⟨Z932,Z5160,Z932,Z932⟩,⟨Z1844,(R Z5567 u106 106),Z1844,Z1844⟩,⟨(R u113 Z2714 113),Z6272,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3672,(R Z7249 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4167,(R Z7626 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨Z1174,Z5273,Z1174,Z1174⟩,⟨(R u99 Z2217 99),(R Z5703 u27 27),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2877,(R Z6567 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4471 u27 27) u32 32),(R Z7826 u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1404,(R (R Z5372 u20 20) u32 32),Z1404,Z1404⟩,⟨(R u45 Z2336 45),Z5858,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3181 u64 64),Z6759,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z5097,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1647,(R Z5490 u106 106),Z1647,Z1647⟩,⟨(R u49 Z2530 49),Z6120,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,(R Z7010 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z984,Z5188,Z984,Z984⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5597 u26 26) u27 27),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z6380,Z2768,Z2768⟩,⟨Z3719,(R Z7282 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,Z7381,(R u65 Z31 65)⟩,⟨Z1042,Z5216,Z1042,Z1042⟩,⟨Z1969,(R (R Z5633 u26 26) u106 106),Z1969,Z1969⟩,⟨Z2796,Z6432,Z2796,Z2796⟩⟩,⟨⟨(R Z269 u8 8),(R Z4274 u20 20),Z7675,(R Z269 u8 8)⟩,⟨Z1228,Z5308,Z1228,Z1228⟩,⟨(R u60 Z2254 60),(R (R Z5737 u32 32) u106 106),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2958 60),Z6632,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z502,(R Z4547 u32 32),Z502,Z502⟩,⟨(R u93 Z1488 93),(R Z5419 u27 27),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6000 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3246,Z6823,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5122 u26 26),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5520 u26 26),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2602 113),Z6182,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3501,(R Z7117 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7524,(R u65 Z65 65)⟩,⟨Z1119,(R (R Z5235 u26 26) u27 27),Z1119,Z1119⟩,⟨Z2047,(R (R (R Z5656 u27 27) u32 32) u106 106),Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6474,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z298,Z4334,(R Z7753 u64 64),Z298⟩,⟨Z1245,(R Z5330 u20 20),Z1245,Z1245⟩,⟨(R u45 Z2298 45),Z5781,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,Z6658,Z3043,Z3043⟩⟩,⟨⟨Z557,Z5058,Z557,Z557⟩,⟨(R u93 Z1527 93),(R Z5442 u26 26),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,Z6030,Z2473,Z2473⟩,⟨(R Z3311 u124 124),Z6866,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),(R Z5142 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1830,(R Z5540 u32 32),Z1830,Z1830⟩,⟨Z2667,Z6242,Z2667,Z2667⟩,⟨Z3589,Z7181,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R Z7570 u104 104),(R u65 Z116 65)⟩,⟨Z1145,(R Z5256 u27 27),Z1145,Z1145⟩,⟨Z2152,(R Z5679 u27 27),Z2152,Z2152⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4430 u26 26),(R Z7808 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1352,(R (R (R Z5356 u20 20) u27 27) u106 106),Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z5816,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z6708 u64 64),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5082 u20 20),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1583 93),(R Z5463 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3341,(R Z6951 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5172 u106 106),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u99 Z1852 99),Z5573,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2742,Z6280,Z2742,Z2742⟩,⟨Z3691,(R Z7256 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4190 u20 20),Z7646,(R u72 Z180 72)⟩,⟨Z1186,Z5279,Z1186,Z1186⟩,⟨Z2225,(R (R Z5710 u32 32) u106 106),Z2225,Z2225⟩,⟨(R Z2889 u104 104),(R Z6603 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4495 u27 27),(R Z7831 u64 64),(R (R u72 Z402 72) u104 104)⟩,⟨(R Z1408 u92 92),(R (R Z5383 u20 20) u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2357 109),Z5865,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3199,Z6767,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z710 80),(R Z5103 u27 27),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5495,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6138 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,Z7017,Z3455,Z3455⟩⟩,⟨⟨Z1016,(R Z5194 u20 20),Z1016,Z1016⟩,⟨Z1925,(R (R Z5602 u26 26) u32 32),Z1925,Z1925⟩,⟨Z2772,Z6390,Z2772,Z2772⟩,⟨Z3737,(R Z7319 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3800,(R Z7387 u64 64),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5221,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1974 u104 104),(R Z5638 u26 26),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2813 u39 39),Z6440,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4294 u20 20),(R Z7681 u64 64),(R u72 Z277 72)⟩,⟨Z1232,(R (R Z5314 u20 20) u26 26),Z1232,Z1232⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5742 u32 32),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2994 u124 124),Z6639,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4595 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),Z5425,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6006,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3261,Z6842,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5127 u27 27) u32 32),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z5525 u27 27) u106 106),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2612 113),Z6194,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3527,(R Z7145 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7541 u104 104),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5240 u26 26) u106 106),Z1127,Z1127⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5661 u27 27) u32 32),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),Z6484,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4354,(R Z7762 u64 64),(R Z321 u8 8)⟩,⟨Z1254,(R Z5338 u20 20),Z1254,Z1254⟩,⟨(R u45 Z2306 45),(R Z5796 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3047 u124 124),(R Z6670 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z5062 u32 32),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5448 u27 27),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u104 104),Z6046,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3316 u124 124),(R Z6873 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z921,(R Z5147 u32 32),Z921,Z921⟩,⟨Z1834,Z5547,Z1834,Z1834⟩,⟨(R Z2676 u124 124),Z6254,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3620,(R Z7207 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,Z7590,(R u65 Z126 65)⟩,⟨Z1154,(R (R Z5261 u32 32) u106 106),Z1154,Z1154⟩,⟨Z2159,(R (R Z5692 u27 27) u106 106),Z2159,Z2159⟩,⟨(R Z2865 u64 64),Z6556,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4445 u26 26),(R (R Z7814 u64 64) u104 104),(R u103 Z345 103)⟩,⟨(R Z1356 u92 92),(R (R Z5362 u20 20) u27 27),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),(R Z5842 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6724,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5087 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z5472,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6088,Z2522,Z2522⟩,⟨Z3357,(R Z6974 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z967,(R Z5177 u106 106),Z967,Z967⟩,⟨Z1859,Z5579,Z1859,Z1859⟩,⟨Z2750,Z6350,Z2750,Z2750⟩,⟨Z3706,(R Z7270 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4219,(R Z7661 u104 104),(R u1 Z195 1)⟩,⟨Z1195,Z5284,Z1195,Z1195⟩,⟨(R u99 Z2233 99),(R Z5715 u32 32),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2893,(R Z6610 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),(R Z4515 u32 32),(R Z7836 u64 64),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5398 u20 20) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2364 109),Z5958,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,Z6774,Z3207,Z3207⟩⟩,⟨⟨(R Z746 u16 16),(R Z5108 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6146,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,Z7029,Z3462,Z3462⟩⟩,⟨⟨Z1022,(R Z5202 u20 20),Z1022,Z1022⟩,⟨Z1934,(R (R Z5607 u26 26) u32 32),Z1934,Z1934⟩,⟨Z2776,(R Z6400 u64 64),Z2776,Z2776⟩,⟨Z3756,Z7337,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7361 u64 64),(R u65 Z21 65)⟩,⟨Z1034,Z5208,Z1034,Z1034⟩,⟨Z1945,(R (R Z5618 u26 26) u106 106),Z1945,Z1945⟩,⟨Z2781,(R Z6418 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z4247,Z7667,(R u65 Z233 65)⟩,⟨Z1200,(R Z5297 u106 106),Z1200,Z1200⟩,⟨Z2244,(R Z5721 u32 32),Z2244,Z2244⟩,⟨(R u113 Z2933 113),(R Z6620 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,(R Z4531 u32 32),Z7846,Z455⟩,⟨(R u29 Z1476 29),(R Z5407 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z5980,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3233 u64 64),(R Z6805 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z5114,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1735,(R Z5511 u26 26),Z1735,Z1735⟩,⟨Z2575,Z6156,Z2575,Z2575⟩,⟨Z3488,(R Z7087 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R Z7397 u64 64),(R u1 Z42 1)⟩,⟨Z1091,Z5226,Z1091,Z1091⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5645 u26 26),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2819 103),Z6456,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4317 u26 26),(R Z7743 u104 104),(R u72 Z287 72)⟩,⟨(R u72 Z1237 72),(R (R Z5320 u20 20) u106 106),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2273,(R Z5749 u32 32),Z2273,Z2273⟩,⟨(R u60 Z3000 60),Z6648,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4675,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1497 93),(R Z5433 u26 26),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u16 16),Z6016,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3298,(R Z6857 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5133 u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u99 Z1800 99),(R Z5531 u27 27),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6208,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3540,Z7154,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,Z7546,(R u1 Z89 1)⟩,⟨Z1134,(R Z5246 u26 26),Z1134,Z1134⟩,⟨(R u109 Z2121 109),(R Z5670 u27 27),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,(R Z6540 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z328 72),Z4381,(R Z7801 u104 104),(R u72 Z328 72)⟩,⟨(R u93 Z1292 93),(R (R (R Z5345 u20 20) u26 26) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2316 109),Z5805,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3054 60),Z6682,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5068,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1536 93),(R Z5454 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z6062,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,(R Z6883 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z926,Z5156,Z926,Z926⟩,⟨(R Z1839 u35 35),Z5555,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u49 Z2682 49),Z6267,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3641,(R Z7230 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z4147 u32 32),Z7614,Z141⟩,⟨Z1169,(R Z5267 u32 32),Z1169,Z1169⟩,⟨(R Z2211 u35 35),(R Z5698 u27 27),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2871,Z6564,Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4466 u26 26),Z7821,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1401,(R (R Z5368 u20 20) u32 32),Z1401,Z1401⟩,⟨(R u45 Z2333 45),(R Z5852 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z6754,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5092,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1641,Z5480,Z1641,Z1641⟩,⟨(R u49 Z2527 49),Z6108,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,Z6995,Z3382,Z3382⟩⟩,⟨⟨Z979,Z5183,Z979,Z979⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2762,Z6374,Z2762,Z2762⟩,⟨Z3715,Z7275,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R (R Z7376 u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R Z1039 u92 92),Z5212,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1957,(R Z5623 u26 26),Z1957,Z1957⟩,⟨Z2785,Z6426,Z2785,Z2785⟩⟩,⟨⟨Z264,(R (R Z4262 u20 20) u26 26),(R Z7672 u64 64),Z264⟩,⟨(R (R Z1224 u8 8) u20 20),Z5303,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u12 Z2249 12),(R (R Z5733 u32 32) u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2946,(R (R Z6628 u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z470 12),(R Z4538 u32 32),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1485 93),(R Z5413 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z5990,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3243,Z6819,Z3243,Z3243⟩⟩,⟨⟨(R u80 Z806 80),(R Z5118 u26 26),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1751,(R Z5516 u26 26),Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R Z6166 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,(R Z7106 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,Z7505,(R u65 Z62 65)⟩,⟨Z1111,Z5231,Z1111,Z1111⟩,⟨Z2041,(R Z5652 u26 26),Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z6468,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z291,(R Z4326 u32 32),Z7749,Z291⟩,⟨(R u72 Z1241 72),(R (R Z5327 u20 20) u26 26),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5759,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3038,(R Z6652 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z554,Z4707,Z554,Z554⟩,⟨(R u29 Z1508 29),(R Z5438 u26 26),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6024,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3305,Z6863,Z3305,Z3305⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5138 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5536 u32 32),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2661,Z6216,Z2661,Z2661⟩,⟨Z3547,(R Z7169 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,Z7559,(R u1 Z100 1)⟩,⟨Z1142,(R Z5252 u27 27),Z1142,Z1142⟩,⟨Z2138,(R Z5675 u27 27),Z2138,Z2138⟩,⟨Z2852,Z6544,Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4422 u26 26) u27 27),(R Z7805 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1342,(R (R (R Z5352 u20 20) u27 27) u32 32),Z1342,Z1342⟩,⟨(R u109 Z2320 109),Z5810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z6696,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5075 u20 20) u26 26),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1569 29),(R Z5459 u32 32),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z6074,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,(R Z6916 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z933,Z5161,Z933,Z933⟩,⟨(R u99 Z1846 99),(R Z5570 u106 106),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2720 113),Z6274,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3675,Z7250,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4171,(R Z7629 u64 64),(R u72 Z173 72)⟩,⟨Z1180,Z5275,Z1180,Z1180⟩,⟨(R u99 Z2220 99),(R Z5704 u27 27),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2879,(R Z6568 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z391 72),(R Z4474 u27 27),Z7827,(R u72 Z391 72)⟩,⟨Z1405,(R Z5373 u20 20),Z1405,Z1405⟩,⟨(R u45 Z2337 45),Z5859,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3182 u64 64),Z6760,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z5098,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u80 Z1648 80),(R Z5492 u106 106),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2531 49),Z6122,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3451,(R Z7011 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z985,Z5189,Z985,Z985⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5598 u26 26) u32 32),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6382,Z2769,Z2769⟩,⟨Z3724,Z7285,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3794,(R Z7382 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1044 29),Z5217,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u104 104),(R (R Z5634 u26 26) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2802,Z6434,Z2802,Z2802⟩⟩,⟨⟨(R Z270 u8 8),(R Z4278 u20 20),(R Z7677 u64 64),(R Z270 u8 8)⟩,⟨Z1229,Z5309,Z1229,Z1229⟩,⟨(R u12 Z2255 12),(R Z5738 u32 32),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2979,Z6634,Z2979,Z2979⟩⟩,⟨⟨(R Z506 u76 76),(R Z4550 u32 32),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5420 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6001,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3258,(R Z6828 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5123 u26 26),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z5521 u27 27) u32 32),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2603 113),Z6184,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3505,(R Z7129 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R Z7530 u64 64),(R u65 Z66 65)⟩,⟨Z1120,(R (R Z5236 u26 26) u32 32),Z1120,Z1120⟩,⟨(R Z2051 u39 39),(R (R Z5657 u27 27) u32 32),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2830 103),Z6476,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z300,Z4345,(R Z7758 u64 64),Z300⟩,⟨(R u72 Z1246 72),(R Z5331 u20 20),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 Z2299 45),Z5784,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,Z6660,Z3044,Z3044⟩⟩,⟨⟨Z558,Z5059,Z558,Z558⟩,⟨(R u93 Z1528 93),(R (R Z5443 u27 27) u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2474 80),Z6034,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3312 u124 124),Z6867,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5143 u32 32),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1831,(R Z5541 u32 32),Z1831,Z1831⟩,⟨Z2670,Z6244,Z2670,Z2670⟩,⟨Z3591,Z7183,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,Z7571,(R u65 Z117 65)⟩,⟨Z1146,(R Z5257 u27 27),Z1146,Z1146⟩,⟨Z2156,(R (R Z5688 u27 27) u106 106),Z2156,Z2156⟩,⟨(R Z2861 u64 64),Z6550,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z340,(R Z4433 u26 26),(R Z7809 u104 104),Z340⟩,⟨Z1353,(R (R Z5357 u20 20) u27 27),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z5838 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z6712 u64 64),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5083 u20 20),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6082,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z6952,Z3351,Z3351⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z5173 u106 106),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u99 Z1853 99),Z5575,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2743,Z6288,Z2743,Z2743⟩,⟨Z3694,(R Z7265 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4202 u26 26),Z7648,(R u72 Z186 72)⟩,⟨Z1187,Z5280,Z1187,Z1187⟩,⟨(R u99 Z2229 99),(R Z5711 u32 32),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z2890 u104 104),(R Z6604 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z406,(R Z4507 u27 27),(R Z7832 u64 64),Z406⟩,⟨(R Z1409 u92 92),(R Z5385 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2358 109),Z5868,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3201,Z6769,Z3201,Z3201⟩⟩,⟨⟨Z722,(R Z5104 u32 32),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6140 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,Z7019,Z3456,Z3456⟩⟩,⟨⟨Z1018,(R (R Z5196 u20 20) u27 27),Z1018,Z1018⟩,⟨Z1928,(R (R Z5603 u26 26) u32 32),Z1928,Z1928⟩,⟨Z2773,Z6392,Z2773,Z2773⟩,⟨Z3738,Z7322,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3813,Z7390,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z5222 u26 26),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,(R Z5639 u26 26),Z1975,Z1975⟩,⟨Z2815,Z6444,Z2815,Z2815⟩⟩,⟨⟨Z282,(R Z4298 u20 20),Z7682,Z282⟩,⟨(R u72 Z1233 72),(R (R Z5315 u20 20) u27 27),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u60 Z2259 60),(R Z5743 u32 32),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6640,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4651 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6008,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3263,Z6843,Z3263,Z3263⟩⟩,⟨⟨Z830,(R Z5128 u27 27),Z830,Z830⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5526 u27 27),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6196,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3531,(R Z7146 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7542 u104 104),(R u65 Z70 65)⟩,⟨Z1128,(R Z5241 u26 26),Z1128,Z1128⟩,⟨(R Z2056 u8 8),(R (R Z5662 u27 27) u32 32),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2835,Z6486,Z2835,Z2835⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4369 u26 26),(R Z7797 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5339 u20 20),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2312 45),(R Z5797 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3048 u124 124),(R Z6672 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z5063,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5449 u27 27),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6050,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z6876,Z3317,Z3317⟩⟩,⟨⟨Z922,Z5148,Z922,Z922⟩,⟨Z1835,Z5549,Z1835,Z1835⟩,⟨Z2677,Z6256,Z2677,Z2677⟩,⟨Z3632,Z7208,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4126 u20 20),(R Z7605 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1155,(R Z5262 u32 32),Z1155,Z1155⟩,⟨Z2162,(R Z5693 u27 27),Z2162,Z2162⟩,⟨(R Z2866 u64 64),Z6559,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4450 u26 26),(R (R Z7817 u64 64) u104 104),(R u103 Z346 103)⟩,⟨(R Z1357 u92 92),(R (R Z5363 u20 20) u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,(R Z5843 u106 106),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6741,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5088,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),(R Z5474 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6092,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z6975,Z3359,Z3359⟩⟩,⟨⟨Z968,Z5178,Z968,Z968⟩,⟨Z1860,Z5580,Z1860,Z1860⟩,⟨Z2751,Z6352,Z2751,Z2751⟩,⟨Z3707,(R (R Z7271 u64 64) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4227 u106 106),(R Z7662 u104 104),(R u65 Z221 65)⟩,⟨Z1196,(R Z5292 u106 106),Z1196,Z1196⟩,⟨(R u99 Z2235 99),(R Z5716 u32 32),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u49 Z2895 49),(R Z6612 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4518 u32 32),(R Z7839 u64 64),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R (R Z5399 u20 20) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),Z5962,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,Z6775,Z3208,Z3208⟩⟩,⟨⟨(R Z747 u16 16),Z5109,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1729,Z5502,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z6148,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R Z7030 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1025,(R Z5203 u20 20),Z1025,Z1025⟩,⟨Z1936,(R (R Z5610 u26 26) u106 106),Z1936,Z1936⟩,⟨Z2777,Z6402,Z2777,Z2777⟩,⟨Z3758,(R Z7342 u64 64),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38934 ok38934)
