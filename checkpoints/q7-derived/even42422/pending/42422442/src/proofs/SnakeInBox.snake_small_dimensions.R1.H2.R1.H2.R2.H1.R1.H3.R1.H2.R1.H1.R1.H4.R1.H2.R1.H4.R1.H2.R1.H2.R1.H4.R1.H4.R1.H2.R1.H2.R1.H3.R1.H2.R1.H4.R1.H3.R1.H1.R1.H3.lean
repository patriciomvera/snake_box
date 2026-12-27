import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s41794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 7305649325995941199894) (lf 57349)) (node (lf 99517413499013) (lf 112159850332200) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1008923970718318632) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 118758262923300) (lf 16577781959) (lf 16577781959))) (node (node (lf 13355901063) (lf 139651064135806) (lf 7231952430489609371686) (lf 13355901063)) (node (lf 130304812884109) (lf 1135019265948090444) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 7822338321638029361206) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753462198480) (lf 1130533261996294212) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96216999387271) (lf 123151745310760) (lf 1153049061109858372) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 188024407908422) (lf 1062934733338279944) (lf 188024407908422) (lf 188024407908422)) (node (lf 141304224719037) (lf 1130537662727225452) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118209782145159) (lf 963880284506996808) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 7822284265248361283614) (lf 4362575901) (lf 4362575901)) (node (lf 17248821465) (lf 1130534357884059662) (lf 17248821465) (lf 17248821465)) (node (lf 3227941) (lf 9076842994153359736840) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3359103) (lf 9076861016248450646038) (lf 1597575)) (node (lf 100617059360903) (lf 1008900884195442732) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 7527172396562072010796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234301610) (lf 882796796832153638) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 864776894858919964) (lf 8707908129171172032550) (lf 13490069641)) (node (lf 131403384938639) (lf 711654505716105244) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 9371900858127027437632) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852433461) (lf 1130533262130511942) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940557) (lf 107213927071788) (lf 1153051260267364422) (lf 14026940557)) (node (lf 135802102669463) (lf 7896071240443822080028) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 738675560435449868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067261) (lf 8707493781512778776584) (lf 17249067261) (lf 17249067261))) (node (node (lf 1515657) (lf 139651063988302) (lf 1515657) (lf 1515657)) (node (lf 16980091037) (lf 94563234840616) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1130512368053829652) (lf 1925351) (lf 1925351)) (node (lf 3277107) (lf 9002749775282748817420) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 9664225320) (lf 9002839860469435924516) (lf 4630683653)) (node (lf 57728185999399) (lf 900818891184865332) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 7527091332868290822190) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 1107976778201088038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887652997285959254020) (lf 1135014318951071772) (lf 9076734934150581715000) (lf 9887652997285959254020)) (node (lf 92487031301390908245950482) (lf 810733698323644444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432137) (lf 1135030259721961550) (lf 14027432137) (lf 14027432137)) (node (lf 7986896983) (lf 1130534362313244752) (lf 7986896983) (lf 7986896983))) (node (node (lf 14295408787) (lf 963877534318641198) (lf 1071984269159415912) (lf 14295408787)) (node (lf 3825655849) (lf 954848888547295260) (lf 3825655849) (lf 3825655849)) (node (lf 2056415) (lf 1062934733606715404) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 9002758780282980319240) (lf 3326211) (lf 3326211))) (node (node (lf 157234323775502) (lf 783712106733486108) (lf 157234323775502) (lf 157234323775502)) (node (lf 17114325175) (lf 954862082686615592) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 140754333892628) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 7674584203072756809742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 112163273441356) (lf 9076734923155465437220) (lf 2617319431)) (node (lf 11745452171) (lf 918839886764146752) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 9298167915131978907694) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773485231) (lf 1071957876786708536) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6346382602072256233604) (lf 1144021518340046878) (lf 8560181070686570725444) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 774704903049543708) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 738675560167014408) (lf 5704818709) (lf 5704818709)) (node (lf 1144050111280234678) (lf 138005219836022) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832447049751) (lf 954868685058244672) (lf 1153056760912593012) (lf 47832447049751)) (node (lf 1548443) (lf 783713199668396062) (lf 1548443) (lf 1548443)) (node (lf 630813) (lf 1130494775464869902) (lf 630813) (lf 630813)) (node (lf 3326223) (lf 972886380290555912) (lf 3326223) (lf 3326223))) (node (node (lf 1843345) (lf 819742003264143390) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 963880277192015912) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1062934734277804054) (lf 7986815079) (lf 7986815079)) (node (lf 3424599) (lf 972859992816402452) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3162479) (lf 972868789043773462) (lf 548871)) (node (lf 810742502000967812) (lf 123154966773800) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 6641611587432091074604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1062939682415673380) (lf 1908841) (lf 1908841))) (node (node (lf 1188972292462395396) (lf 107212853018652) (lf 9002839861568947552294) (lf 1188972292462395396)) (node (lf 1062952877763674252) (lf 123154966773838) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082829) (lf 9371954895824997842998) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 1130537660042870852) (lf 7986913395) (lf 7986913395))) (node (node (lf 783705509597364358) (lf 139651063988264) (lf 972891882009526342) (lf 783705509597364358)) (node (lf 65424767508519) (lf 7822230220953321111580) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 1098963530357309448) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703804) (lf 140754334613612) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563860629) (lf 954875284275494988) (lf 14563860629) (lf 14563860629)) (node (lf 8389107765) (lf 900806792127774750) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 1130538755930636302) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 1153051256106614792) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3473791) (lf 972868789983297572) (lf 1335443)) (node (lf 1035927981531652258) (lf 819750799357165614) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 7896125292435443646508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429720636300764741676) (lf 936839992360697894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2885804043) (lf 918841536836894748) (lf 9076861025044543668262) (lf 2885804043)) (node (lf 1071961176664260750) (lf 6715326497336932417564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1504246261309030414) (lf 918844280381472840) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 134706483601589) (lf 1130537660177088582) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 1062968273274765392) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 7527172387765978988572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 828747552983023628) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249067201) (lf 6789140484234552836104) (lf 17249067201) (lf 17249067201))) (node (node (lf 972878684649324680) (lf 1008923970718318659) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592287) (lf 864786790262095912) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 138003206012948) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 972886380558991372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 95668451541038) (lf 7674728330355460833316) (lf 11074084997)) (node (lf 7046766629) (lf 963869285968166964) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013063) (lf 9371765740242601426990) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438324303) (lf 882806692436803640) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112709673787531) (lf 89620801191966) (lf 1071975470918910008) (lf 112709673787531)) (node (lf 12282388627) (lf 918820090991149084) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 9371954912317672259668) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260759) (lf 1130538760359821392) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12147925125) (lf 1144009973803499566) (lf 1071986468182671468) (lf 12147925125)) (node (lf 4362543145) (lf 1144000075715428380) (lf 4362543145) (lf 4362543145)) (node (lf 1728667) (lf 1098963530625744908) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 8560117987306438590472) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 900805697045331996) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 900819985864507432) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1130494776001740822) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 1153012773601722382) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 116557896908835) (lf 1071975469576732708) (lf 4764852231)) (node (lf 1417261) (lf 1008911879311720512) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 8265006135112823734324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17248936173) (lf 1107986673805738040) (lf 17248936173) (lf 17248936173))) (node (node (lf 7527046286980775231620) (lf 100059182333987) (lf 8560226106682844512324) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 828747552714588168) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913385) (lf 1130533264412213352) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671546515) (lf 1135012670153392192) (lf 10671546515) (lf 10671546515)) (node (lf 1564827) (lf 963857187447570462) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1130511268139532302) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 972891877848776712) (lf 3162391) (lf 3162391))) (node (node (lf 319523) (lf 86871082909726) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 112155421147176) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1107970730551590934) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 7674674278363839266836) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 972891878788300822) (lf 1106053)) (node (lf 8412526040113556504708) (lf 810742500590780460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848834) (lf 7084360466799689891884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241481) (lf 1098968479434702884) (lf 15638241481) (lf 15638241481))) (node (node (lf 1188989886728839174) (lf 783712100156727324) (lf 972886382303821862) (lf 1188989886728839174)) (node (lf 3154468903) (lf 1135023663994601556) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 7896125303430559924288) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 140754334285892) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 878297596391964716) (lf 1153035867104346182) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 7084369465202851627036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 140747891343368) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720444884563640382) (lf 1130538762373087342) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14563860617) (lf 1008918473160097859) (lf 14563860617) (lf 14563860617)) (node (lf 12953559213) (lf 9298113863140357341214) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 1130493676355878932) (lf 843843) (lf 843843)) (node (lf 3309863) (lf 972858892767887372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 116561319460899) (lf 9076545771971115532324) (lf 872488965)) (node (lf 2751782949) (lf 95667175931950) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 963864884029276204) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 1044926383417786406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 1153029269094957112) (lf 11476787339)) (node (lf 4362461229) (lf 711654508266242076) (lf 4362461229) (lf 4362461229)) (node (lf 44535523156041) (lf 9298113886230101524552) (lf 44535523156041) (lf 44535523156041)) (node (lf 134705544077493) (lf 140754334302278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465171) (lf 900815593925050414) (lf 140751985573968) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 9298059818845317169180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 891797947766325260) (lf 14564384969) (lf 14564384969)) (node (lf 17248821441) (lf 8707601867903835865096) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269899) (lf 1135030259721961539) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 963865983540641832) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1130533258775068692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1062968268711362572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 98965710725172) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 3825541129) (lf 900819990696493110) (lf 3825541129) (lf 3825541129)) (node (lf 119310502125705) (lf 900815588220796974) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503516619794991923246) (lf 936849887965347896) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95117487743109) (lf 864780749256523806) (lf 9003056044246666379320) (lf 95117487743109)) (node (lf 31339638579237) (lf 1008892084880736284) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229187940496) (lf 698134917183275016) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204310421687) (lf 138004280311912) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670533) (lf 954870335466537012) (lf 140753864687732) (lf 117108525670533)) (node (lf 12953526453) (lf 9371900838335818137628) (lf 12953526453) (lf 12953526453)) (node (lf 794709) (lf 140747891376140) (lf 794709) (lf 794709)) (node (lf 3260681) (lf 7305793433487435923464) (lf 3260681) (lf 3260681))) (node (node (lf 1302673) (lf 963856091828633628) (lf 1302673) (lf 1302673)) (node (lf 141300197744825) (lf 1008906378532012072) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 891797948437413910) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 972886380693209102) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 117660831580246) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 7315234829) (lf 109960827093064) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769480) (lf 1008905279020580916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17248936145) (lf 1130512371275055172) (lf 17248936145) (lf 17248936145))) (node (node (lf 43432789794827) (lf 109962102112296) (lf 1044953873959944260) (lf 43432789794827)) (node (lf 134702859460773) (lf 7379481341585722294300) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 891797947497889800) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825528) (lf 1130537662458789992) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12282224791) (lf 1144021520621748288) (lf 12282224791) (lf 12282224791)) (node (lf 2056371) (lf 8264916051025648255006) (lf 2056371) (lf 2056371)) (node (lf 1144037465621446814) (lf 1130517865209397262) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3359007) (lf 1153035862943596552) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 1134993977180651550) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1135019264605519912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 828752501791981604) (lf 6912794663) (lf 6912794663)) (node (lf 3539297) (lf 972891878654083092) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1098997066401480726) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 918828891647868972) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821735768159698950) (lf 8264952087519248678956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 140748495478820) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 810733699330375708) (lf 1062968270456193062) (lf 13490004103)) (node (lf 61026049777679) (lf 1144031962760986710) (lf 61026049777679) (lf 61026049777679)) (node (lf 936861435992506508) (lf 1008911876090347584) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389566579) (lf 138003206422598) (lf 8389566579) (lf 8389566579))) (node (node (lf 114908697059465) (lf 918828887084204067) (lf 1098997069622706246) (lf 114908697059465)) (node (lf 101717107957927) (lf 7379562406379015110684) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 698139315498287116) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106302) (lf 1130538762775740532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1777813) (lf 116561319460942) (lf 1777813) (lf 1777813)) (node (lf 12685058205) (lf 810742494416699432) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 7674584201973245181964) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 89620802043934) (lf 7674674287159932289060) (lf 1409392645)) (node (lf 3825541159) (lf 1135002773273673774) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874309) (lf 9298167914032467279916) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 1071947981182058534) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 1008892084880957468) (lf 9076689898154307928120) (lf 1155085)) (node (lf 167128854790184) (lf 9297870667660967264284) (lf 167128854790184) (lf 167128854790184)) (node (lf 12396644407632502292552) (lf 9298113888429124780108) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1103514964915290292) (lf 1130531063778312272) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10182981059645083369476) (lf 918841538044854318) (lf 1153051260938453072) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 7896125283639350624284) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272265) (lf 118757658820620) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 7231871349203642138632) (lf 3195139) (lf 3195139))) (node (node (lf 846763051944411276) (lf 1144052856904466556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 819754091852234792) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 9076861010750892507148) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 105562780491840) (lf 8560226089090658467876) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1008906381753581622) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 954858784151945262) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943791) (lf 1044936279022436408) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552868493) (lf 963877533244899358) (lf 1153055657374416952) (lf 112711552868493)) (node (lf 64324987297813) (lf 6715389547731715719196) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 698139315229851656) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 138004682965102) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1153056760107286632) (lf 1237015)) (node (lf 1414164371881738282) (lf 9298167905236374257692) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 696397) (lf 1130485979371716622) (lf 696397) (lf 696397)) (node (lf 3244301) (lf 8707745983091911983112) (lf 3244301) (lf 3244301))) (node (node (lf 1286289) (lf 86871082598430) (lf 1286289) (lf 1286289)) (node (lf 1153027620231151800) (lf 1144019866924613672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 118757658902550) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 1071975468100337678) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 138548129792067) (lf 8781713118765142343716) (lf 10134610055)) (node (lf 130303739125925) (lf 112159850348620) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 9371954894725486215220) (lf 15772246155) (lf 15772246155)) (node (lf 17248886993) (lf 138003206406212) (lf 17248886993) (lf 17248886993))) (node (node (lf 9961593105864873598986) (lf 112163272884264) (lf 1108004268743245892) (lf 9961593105864873598986)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 118757658787848) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 140754334580840) (lf 2056435) (lf 2056435))) (node (node (lf 14429905047) (lf 109956397858851) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150015983770) (lf 8264925058224903012382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 1130531059349127182) (lf 15101321425) (lf 15101321425)) (node (lf 3490079) (lf 1108004264716713992) (lf 3490079) (lf 3490079))) (node (node (lf 88253503491431971867082756) (lf 98965710602280) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713432342661) (lf 139646433083432) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 891802896575283236) (lf 15638257831) (lf 15638257831)) (node (lf 3211625) (lf 1071975468502990868) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 7674584207470803320854) (lf 90117)) (node (lf 125906229502117) (lf 9664315432) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1135030259721961512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 138003206144036) (lf 16577781927) (lf 16577781927))) (node (node (lf 13356032135) (lf 734173611149213724) (lf 972878685722312742) (lf 13356032135)) (node (lf 846771849111306380) (lf 1144026465202847820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 8265060179407863906358) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753462165712) (lf 1071964473856475204) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 96217938927759) (lf 138549404860456) (lf 9003074065242245660740) (lf 96217938927759)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 188022327394326) (lf 1130533257969762312) (lf 188022327394326) (lf 188022327394326)) (node (lf 1153060609606975724) (lf 1108015261108060268) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7896026205551422750854) (lf 1144024269602144328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 7896071241543333707806) (lf 8389140541) (lf 8389140541)) (node (lf 17248821457) (lf 1098963530759962638) (lf 17248821457) (lf 17248821457)) (node (lf 3260709) (lf 1153049057083326472) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3383707) (lf 6789149506826970382372) (lf 1204363)) (node (lf 127005875364007) (lf 1135001673762045996) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 900814488709169196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 878307490923020316) (lf 9003056034351061729318) (lf 900799099506311300)) (node (lf 855780147877691534) (lf 6346391615862070296604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523106831) (lf 8265105220901695832128) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329169461) (lf 1071965573368102982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940553) (lf 1008900880973979692) (lf 9076870049835984470086) (lf 14026940553)) (node (lf 135801968418983) (lf 8265006121918684200988) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 1130493675819008012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304359002337) (lf 972859992011096072) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1777801) (lf 1008922875703066708) (lf 1777801) (lf 1777801)) (node (lf 9298023808193998979228) (lf 954857684640038952) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990887) (lf 936833944576983060) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 1153011673955860492) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 13087408168) (lf 9076626836764408348708) (lf 4630814725)) (node (lf 57727112241161) (lf 918833289694380084) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 819750794927980590) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127393965) (lf 1130538757541249062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797112474035109892) (lf 1144003926019784732) (lf 1153035866164822072) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 819740897712603164) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 1144037459110920270) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800663) (lf 1098992668690514000) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312389) (lf 1008901980485607470) (lf 1099005866923688040) (lf 10537312389)) (node (lf 35737953542185) (lf 963856087936253980) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 1130533258238197772) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 1153012773199069192) (lf 3350935) (lf 3350935))) (node (node (lf 1288063580368977934) (lf 810733704497758236) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 1008905279020367912) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 738675561106538518) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 972867688995258382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 9664315427) (lf 1153035864822644772) (lf 4764803079)) (node (lf 15772016811) (lf 105562780581952) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 9371954891426951331886) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773452463) (lf 1130534360702631992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7526974222789667537028) (lf 94568939094056) (lf 9076689904751377694788) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 7822194192156302082076) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1130493675550572552) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 17181638811) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256632915856606773254) (lf 963875884313002048) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 864777994169024542) (lf 2056381) (lf 2056381)) (node (lf 1024029) (lf 828747553117241358) (lf 1024029) (lf 1024029)) (node (lf 3178773) (lf 8560181037701221892104) (lf 3178773) (lf 3178773))) (node (node (lf 1843393) (lf 864777999537930270) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 1008916274136809512) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1130533258909286422) (lf 7047274567) (lf 7047274567)) (node (lf 3490135) (lf 7674584206371291693076) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 972878684648570902) (lf 155659)) (node (lf 1026919682631049378) (lf 138548129792040) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 7527055302971760164908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047028777) (lf 1130533259848810532) (lf 7047028777) (lf 7047028777))) (node (node (lf 1188989884648439812) (lf 774708756574732316) (lf 9076626837863919976486) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 138548129792078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896947) (lf 1107993270875504708) (lf 7986896947) (lf 7986896947))) (node (node (lf 783713206245908618) (lf 783720896249823267) (lf 8560226107782356140102) (lf 783713206245908618)) (node (lf 65424767508503) (lf 8264952078723155656732) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 1130537656016338952) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 1099009161364930670) (lf 2089087) (lf 2089087))) (node (node (lf 1237129) (lf 963882476215304259) (lf 1237129) (lf 1237129)) (node (lf 4094009373) (lf 7822338308443889827870) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 140747891392526) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 1153055654153191432) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3506559) (lf 8560036937906308562980) (lf 1597587)) (node (lf 1035923583015338118) (lf 864786795630952494) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 1130517866820010022) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 85767142006812) (lf 1153052357631524902) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7084261378811794538524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754050629646) (lf 7822338331533634011208) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 139104664461525) (lf 1107994370387132486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422740499) (lf 1144021519279570988) (lf 1071975472529522768) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 7822320292945868685340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1130504670935449612) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358772929) (lf 7674584199774221926408) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1286299) (lf 1135024762163740739) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 900815587817930792) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1044920335634071572) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 972891878117212172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 107214061830190) (lf 972885282657959972) (lf 13221568645)) (node (lf 31338833158153) (lf 1008905282241953844) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 7822284274044454305838) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076637231) (lf 1130511270958104632) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 95118293049483) (lf 774708756708950046) (lf 1098997068683182136) (lf 95118293049483)) (node (lf 16308953267) (lf 85767141785628) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 9372081013107238862932) (lf 123709085524113) (lf 123709085524113)) (node (lf 65428660084791) (lf 140751448268880) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14295408773) (lf 1144021519413788718) (lf 1108015265201700972) (lf 14295408773)) (node (lf 106115288719541) (lf 7896161312436369653788) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1130537656284774412) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 8707691939896383438856) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 918820095554846748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 918834384642424872) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 1130504671606538262) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 972878684111699982) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 116557896908867) (lf 1098997067341004836) (lf 2617434119)) (node (lf 3020251173) (lf 1135012668878323776) (lf 3020251173) (lf 3020251173)) (node (lf 7969930299079227113608) (lf 9298023803242437673012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960209) (lf 1130538758749208632) (lf 16040960209) (lf 16040960209))) (node (node (lf 7527046286980976582788) (lf 100066497314856) (lf 8707800059272789360708) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 1130504670667014152) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913337) (lf 1071984265065775208) (lf 7986913337) (lf 7986913337))) (node (node (lf 12282159251) (lf 1135014321366990912) (lf 12282159251) (lf 12282159251)) (node (lf 2056383) (lf 1008893184392364062) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 891797947900542990) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 8560226073697495678984) (lf 3211543) (lf 3211543))) (node (node (lf 417827) (lf 954849992085504030) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 954875276826345512) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 140754333909014) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 972878684514353172) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1044953870872936470) (lf 1138821)) (node (lf 1368103) (lf 819749699845537836) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7379508371979579588652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542600) (lf 1130537657895387172) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1188989886728839172) (lf 783715955829489692) (lf 1153030367398641702) (lf 1188989886728839172)) (node (lf 3154436111) (lf 1144030863249358932) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 936857584546742342) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 810742501865848876) (lf 1044953874094161990) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 140754333794312) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953199) (lf 140753461534830) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14564139159) (lf 1008918479804039244) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 9298167906335885885470) (lf 12953559197) (lf 12953559197)) (node (lf 843811) (lf 747682760227078164) (lf 843811) (lf 843811)) (node (lf 3326247) (lf 972859992279531532) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 89620667826204) (lf 1153012775078117412) (lf 1409359877)) (node (lf 31338833174565) (lf 954858788178526254) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 1008900880974069804) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 1130531060959739942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 963856087936163868) (lf 7674737348549831868472) (lf 13624270987)) (node (lf 4362461225) (lf 7822131141761518780444) (lf 4362461225) (lf 4362461225)) (node (lf 53331750412365) (lf 9298167929425630068808) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980628) (lf 118761215713360) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46731190509587) (lf 918829986595848227) (lf 9076843033735778336848) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 9371846795140289593372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493385) (lf 1130512367516958732) (lf 123709622493385) (lf 123709622493385)) (node (lf 1157564759124213952) (lf 9002749773083725561864) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 1008901980485435432) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1071941933398343700) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 1098997065730392076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 107214464483380) (lf 8707755005684329529380) (lf 11074183301)) (node (lf 7046897705) (lf 918834389206007862) (lf 7046897705) (lf 7046897705)) (node (lf 128106595147913) (lf 918829986730311726) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584176538449985582) (lf 1130517868027969592) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112709673787525) (lf 864777994370547742) (lf 1153049060304551992) (lf 112709673787525)) (node (lf 31339638464533) (lf 1134992876326158364) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1130480481410842632) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 129756868862060) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136348821) (lf 864791194952532022) (lf 140753998905462) (lf 117110136348821)) (node (lf 105565532897460) (lf 8265105201110486532124) (lf 105565532897460) (lf 105565532897460)) (node (lf 794701) (lf 140754333827084) (lf 794701) (lf 794701)) (node (lf 3293449) (lf 7674728314962298044424) (lf 3293449) (lf 3293449))) (node (node (lf 1581215) (lf 1008892088102420508) (lf 1581215) (lf 1581215)) (node (lf 12953559225) (lf 900825483422728232) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 1130512368188047382) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 972891878251429902) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 123154966773827) (lf 9003056033251550101540) (lf 10134560903)) (node (lf 59926403915789) (lf 1008916277358231624) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 8265096207105371308084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17248919785) (lf 936856485035114564) (lf 17248919785) (lf 17248919785))) (node (node (lf 43433863667727) (lf 109955995164712) (lf 1062968272469459012) (lf 43433863667727)) (node (lf 134702859460757) (lf 7527055294175667142684) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098997070630109380) (lf 1130512367248523272) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 206716105818168) (lf 1108013062084804712) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 14429708439) (lf 918844280247222307) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 7527055295275178770462) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 118757658837006) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 1044953869933412360) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 1144001176435408926) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 1144026463994478632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1130504672546062372) (lf 16040927463) (lf 16040927463)) (node (lf 3162467) (lf 9002947938064399990804) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1108004265656238102) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 94567664304172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 9297969755648862617644) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 140754334023716) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907717) (lf 878300893853155356) (lf 1071975469710950438) (lf 9731907717)) (node (lf 96218744414351) (lf 1135030261064368224) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027697804) (lf 1135012667535769664) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727329415253) (lf 1044943975603830854) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14026940559) (lf 918828892922937388) (lf 140751985492038) (lf 14026940559)) (node (lf 105015777091751) (lf 7527136358968959959068) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1130484879725854732) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 140753864188020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416360585) (lf 117660831105102) (lf 12416360585) (lf 12416360585)) (node (lf 16980091061) (lf 864785690750451752) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 882790749048438804) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 972867688861040652) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 86871082819614) (lf 972878685588095012) (lf 2483134469)) (node (lf 2751782921) (lf 1144009972528431150) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 9371954890327439704108) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484301) (lf 1130534359494672422) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957888523) (lf 1008913529384468508) (lf 1153030368606601272) (lf 24740957888523)) (node (lf 167130062766120) (lf 9371657643955939688476) (lf 167130062766120) (lf 167130062766120)) (node (lf 1513254010252525640) (lf 8265105227498765598796) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9298262528114529304756) (lf 1062963871671484496) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10182981059645553156100) (lf 95668451000366) (lf 1153055658985029712) (lf 10182981059645553156100)) (node (lf 3825655861) (lf 8265060165114212745244) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638600) (lf 138003205947404) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3219847) (lf 972868788104249352) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 711654512695427100) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 864790088797028392) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 1107970730417373204) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 972858892902105102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 107215269789760) (lf 8707800041680603316260) (lf 1105927)) (node (lf 11745468587) (lf 1135007171320184886) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 963865983540903982) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718439) (lf 1130531062167699512) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049477) (lf 1008893184392585246) (lf 1153056756886061112) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 7084324429206577840156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130484879457419272) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 134154915373172) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650327059) (lf 918839888039215168) (lf 9076870070726705397868) (lf 30238650327059)) (node (lf 1564861) (lf 9371954881531346681884) (lf 1564861) (lf 1564861)) (node (lf 1024085) (lf 738675560569667598) (lf 1024085) (lf 1024085)) (node (lf 3162383) (lf 9076680864566774104072) (lf 3162383) (lf 3162383))) (node (node (lf 1581213) (lf 774706006990356510) (lf 1581213) (lf 1581213)) (node (lf 1597507) (lf 918844280247222312) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 138003206029334) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 140751985033230) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 138551552508028) (lf 9003074047650059616292) (lf 11208351879)) (node (lf 103915460010125) (lf 954875280852942924) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 7822284278442500816950) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1153052362330144976) (lf 1044942876092203076) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 9961593105864873598982) (lf 10939383848) (lf 140751985475652) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 8264925057125391384604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070629994644) (lf 138003205914632) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056427) (lf 1071986464089030764) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 109962102161480) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 9297942726354516951070) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 1062934733740933134) (lf 17248821471) (lf 17248821471)) (node (lf 3522847) (lf 140751984984072) (lf 3522847) (lf 3522847))) (node (node (lf 88255274378863047984037892) (lf 100065222246440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 1008922871206674472) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 1130512369127571492) (lf 16577847527) (lf 16577847527)) (node (lf 3228009) (lf 1098997066267262996) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 972867689532129302) (lf 155653)) (node (lf 125905692565637) (lf 116557896908840) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 1144037459110920232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959))) (node (node (lf 7305658333200028598407) (lf 711654507528044572) (lf 8560118003799113007142) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 116557896908878) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 8265096208204882935862) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753327947984) (lf 1130534361507938372) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 6420178585566483398790) (lf 138551552344104) (lf 9076861041537218084932) (lf 6420178585566483398790)) (node (lf 31339772796951) (lf 7527082315773431414812) (lf 31339772796951) (lf 31339772796951)) (node (lf 188024407908374) (lf 1071941932593037320) (lf 188024407908374) (lf 188024407908374)) (node (lf 1153060609606975676) (lf 1130538762238869612) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237141) (lf 112161125417036) (lf 1237141) (lf 1237141)) (node (lf 4094074925) (lf 8265006123018195828766) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564909264) (lf 1130537656418992142) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309861) (lf 9003074032256896827400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3408255) (lf 7305658340891777351716) (lf 1335435)) (node (lf 127005875298439) (lf 1144008873016803372) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035937878814244998) (lf 918828887218683948) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478797) (lf 891803996086911014) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1138699) (lf 900805692213452828) (lf 9076843010646034153510) (lf 1138699)) (node (lf 1071961176664260774) (lf 6420178592157042720796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 9298167925027583557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664576213) (lf 1130534361642156102) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936828446616682632) (lf 1008913530458210348) (lf 1153056757825585222) (lf 936828446616682632)) (node (lf 135802505322663) (lf 9298023790048298139676) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 747682759690207244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304359002305) (lf 8707538817509052563464) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1777849) (lf 1008922871206674499) (lf 1777849) (lf 1777849)) (node (lf 4362592311) (lf 963864884028997672) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130517865612050452) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 9002839847275296391180) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 94568939913260) (lf 1153022670682914852) (lf 9463472261)) (node (lf 3825541157) (lf 98965710815284) (lf 3825541157) (lf 3825541157)) (node (lf 128106595147973) (lf 7896026214343152943150) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298226494919463764140) (lf 140748629696550) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797121270128132100) (lf 1144000075715338268) (lf 1044953873154637880) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 864776894657396764) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 8265105231896812109908) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 1130537660848177232) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147990677) (lf 1135002774548742190) (lf 1108013066178445416) (lf 12147990677)) (node (lf 4362543157) (lf 1008892084881047580) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 1071941932861472780) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 7231952413996934955016) (lf 3449251) (lf 3449251))) (node (node (lf 10671546511) (lf 819740903752515612) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 1135006070465789992) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 1130493676490096662) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 8781388847497343172622) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543626759) (lf 9664315459) (lf 1044953871812460580) (lf 1543626759)) (node (lf 15771984011) (lf 954868683783176256) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035209) (lf 8264961099116549947444) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 1098979474550980664) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046280383705464964) (lf 107213926793256) (lf 1153030369411907652) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 7895981168451274506268) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 747682759421771784) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050110474928310) (lf 17181925592) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10256777031044682629126) (lf 963877535526600768) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 900806791724859422) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130504671069667342) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 9076689871766028861448) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880251736208) (lf 900806796556959774) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1663171) (lf 1135017065582231592) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1071941933532561430) (lf 7047274535) (lf 7047274535)) (node (lf 3539287) (lf 972867689397911572) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 972885281718435862) (lf 286731)) (node (lf 1026915284114751620) (lf 139647641436200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 783720898397323308) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1071946881670430756) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9740205152082650513412) (lf 774704902311346204) (lf 1153022670817132582) (lf 9740205152082650513412)) (node (lf 1062952877763625100) (lf 139647641436238) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 918839882334961728) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 1130538759554515012) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908614) (lf 783720904101576748) (lf 8707800060372300988486) (lf 783713206245908614)) (node (lf 65424633159703) (lf 9297969746852769595420) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1107970729612066824) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244697662) (lf 1130537662861443182) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1515671) (lf 963882483530252364) (lf 1515671) (lf 1515671)) (node (lf 8389107757) (lf 8265060166213724373022) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 140754333843470) (lf 827427) (lf 827427)) (node (lf 3227943) (lf 1153056753664835592) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 8707610890496253411364) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 900815592649981998) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726093) (lf 118758397141030) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476770955) (lf 107212853329948) (lf 1153055656166457382) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 7379409283991684235292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262753983447054) (lf 963880277192065096) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104664461493) (lf 1130538759688732742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 1098997070293794896) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7896107269240841109532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 882790748511567884) (lf 14564384981) (lf 14564384981)) (node (lf 17249050849) (lf 972867688592605192) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302683) (lf 1135024766928781398) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 918829986595848232) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 8707800028486463782924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 98965710602275) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 57728185999397) (lf 1135006071808557108) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 8265006131814288850990) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438094895) (lf 891813891691561016) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112710479093899) (lf 878296495940796446) (lf 1108004267937939512) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 954848888546983964) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027399313) (lf 9298167937122211463254) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 140754334384208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670933) (lf 878301994975412276) (lf 140753327816812) (lf 14295670933)) (node (lf 12416639157) (lf 8265096193911231774748) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 1107970729880502284) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 9076626821371245559816) (lf 3211529) (lf 3211529))) (node (node (lf 1302685) (lf 85771571281948) (lf 1302685) (lf 1302685)) (node (lf 1441187619047702584) (lf 100060793061416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 882790749182656534) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 1153022669206519822) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 116561319952468) (lf 1108004266595762212) (lf 4764917767)) (node (lf 3020201997) (lf 1144019868133081152) (lf 3020201997) (lf 3020201997)) (node (lf 8560226109437932765320) (lf 7527172400960118521908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248936169) (lf 140754334187576) (lf 17248936169) (lf 17248936169))) (node (node (lf 1171471) (lf 105564055535656) (lf 9076734940747651481668) (lf 1171471)) (node (lf 134702591025301) (lf 6641611578635998052380) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 882790748243132424) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986815033) (lf 1130534363923857512) (lf 7986815033) (lf 7986815033))) (node (node (lf 14429642899) (lf 1144019869408149568) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 6420241643651337650206) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1130512367651176462) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 8707800026287440527368) (lf 3277079) (lf 3277079))) (node (node (lf 1351843) (lf 963857191340261406) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 963882476215304232) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663)) (node (lf 3490145) (lf 972885281584218132) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1062968269382451222) (lf 1204357)) (node (lf 30239724216359) (lf 864785696119324716) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 7527082324569524437036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1107975678689460260) (lf 1925227) (lf 1925227))) (node (node (lf 9731907719) (lf 783712101566103580) (lf 972891879862042662) (lf 9731907719)) (node (lf 7449468967) (lf 1008923973939626070) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 9298077853035035983936) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 1130517868967493702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 819749701120606252) (lf 1062968272603676742) (lf 114908697059469)) (node (lf 93696104703966975552176150) (lf 7822239228152575868956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 698136016963354636) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304358953183) (lf 140754334629998) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1220745) (lf 1135019269370642508) (lf 1220745) (lf 1220745)) (node (lf 16980123837) (lf 9371954882630858309662) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130494775867523092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 6125057699778824273932) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 85771571191836) (lf 7231952429390097743908) (lf 2483101701)) (node (lf 22542605918217) (lf 963865987433283630) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 8265096202707324796972) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484325) (lf 1062940781927301158) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 972886383511781432) (lf 13624500363)) (node (lf 4362444841) (lf 7895918118056491204636) (lf 4362444841) (lf 4362444841)) (node (lf 53331750412361) (lf 7896161338824648720460) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980596) (lf 138003206504528) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 918829992434565166) (lf 1153049061915164752) (lf 46732801187861)) (node (lf 1515577) (lf 918820091125661724) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 936833944040112140) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 1153011673687425032) (lf 3162371) (lf 3162371))) (node (node (lf 1946329101) (lf 1144037459110920259) (lf 1946329101) (lf 1946329101)) (node (lf 8523341855) (lf 1135002771930857512) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 1130534358286712852) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 140751985016844) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 100066498052150) (lf 1153030367264423972) (lf 13221666949)) (node (lf 7046766601) (lf 100065222443062) (lf 7046766601) (lf 7046766601)) (node (lf 119311039013061) (lf 7822338317239982850094) (lf 119311039013061) (lf 119311039013061)) (node (lf 13503584176538181550126) (lf 118759605100600) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293082253) (lf 878307491057238046) (lf 9076861034940148318264) (lf 95118293082253)) (node (lf 64325255864357) (lf 1144000075715117084) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 698136016694919176) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323415) (lf 138004548747372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136283269) (lf 900827140072210486) (lf 9076861061328427384936) (lf 117110136283269)) (node (lf 499763) (lf 9298122869240100470812) (lf 499763) (lf 499763)) (node (lf 1024097) (lf 698139315632504846) (lf 1024097) (lf 1024097)) (node (lf 3326217) (lf 972885280778911752) (lf 3326217) (lf 3326217))) (node (node (lf 1843359) (lf 1134992877669023772) (lf 1843359) (lf 1843359)) (node (lf 17248559293) (lf 105558351282216) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 936833944711200790) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 1044953870336065550) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 123158389719136) (lf 9076843009546522525732) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 1135017066924834888) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 8265105214304626065460) (lf 15772262603) (lf 15772262603)) (node (lf 15906709713) (lf 1130517868833275972) (lf 15906709713) (lf 15906709713))) (node (node (lf 9961448981879698046982) (lf 109964249595944) (lf 1071975471724216388) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 783712102304301084) (lf 134702322458773) (lf 134702322458773)) (node (lf 972894631594852500) (lf 936833943771676680) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2072827) (lf 1130538761970434152) (lf 2072827) (lf 2072827))) (node (node (lf 12282159239) (lf 918844286085726280) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 783713201815928862) (lf 2056363) (lf 2056363)) (node (lf 23623114832) (lf 138003205963790) (lf 23623114832) (lf 23623114832)) (node (lf 3440927) (lf 1062968268442927112) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 94567664025640) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 117653516173352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 882795697320525860) (lf 16577798375) (lf 16577798375)) (node (lf 3342691) (lf 1044953870738718740) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 140751985098774) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 954857688666898476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 8264961094718503436332) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 828753601303609382) (lf 15906726059) (lf 15906726059))) (node (node (lf 110510650499205) (lf 819740898585133084) (lf 1108004266729979942) (lf 110510650499205)) (node (lf 131403384971431) (lf 1144037460319125600) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 8265096213702441074752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566549) (lf 1130531063107223622) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731940489) (lf 918841537910636588) (lf 1153049061244076102) (lf 9731940489)) (node (lf 101717107859607) (lf 864776895597117468) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 698140415009931276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 140754334679156) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14563844233) (lf 123151745400899) (lf 14563844233) (lf 14563844233)) (node (lf 12684992669) (lf 900814488306286632) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163)) (node (lf 3309873) (lf 8560027917512914272268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 9664004131) (lf 8560118002699601379364) (lf 4630618117)) (node (lf 7046766631) (lf 819754097892048948) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 7527082325669036064814) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484269) (lf 1098969578946330662) (lf 16980484269) (lf 16980484269))) (node (node (lf 42333143932939) (lf 1134996726765027356) (lf 972891881070002232) (lf 42333143932939)) (node (lf 167130062749736) (lf 774704900767809564) (lf 167130062749736) (lf 167130062749736)) (node (lf 1513262256791060552) (lf 9371954907919625748556) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041811574325428) (lf 1130533262801600592) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10537312403) (lf 107214061289518) (lf 1153056758496673872) (lf 10537312403)) (node (lf 35737953558569) (lf 9298077833243826683932) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 1044920335097200652) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 8560036922513145774088) (lf 3260675) (lf 3260675))) (node (node (lf 34636696838159) (lf 85771570970652) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 900818886352863272) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1130538756333289492) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 972859992413749262) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 109964250185800) (lf 8781587017975575740452) (lf 1006706695)) (node (lf 11611234443) (lf 1144014370574942262) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1008901980485697582) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 1062950677531951160) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 1134996726899245086) (lf 7674737355146901635140) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 7379472334386467536924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 698140414741495816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144050111280365782) (lf 138005085618292) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47830836371475) (lf 918841539252813888) (lf 9076897092324469669996) (lf 47830836371475)) (node (lf 1548467) (lf 9372080982320913285148) (lf 1548467) (lf 1548467)) (node (lf 696349) (lf 1130493675953225742) (lf 696349) (lf 696349)) (node (lf 3211535) (lf 1153029265873731592) (lf 3211535) (lf 3211535))) (node (node (lf 1843357) (lf 783713206245113886) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 109956397858856) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1044920335768289302) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 9076861011850404134926) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 139648916652158) (lf 9076861023945032040484) (lf 13355835527)) (node (lf 130304812884133) (lf 963882480107700300) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 140753462198504) (lf 1130531062973005892) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 96216999387275) (lf 13086867496) (lf 8707908145663846449220) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 9297942725255005323292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1044920334828765192) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1130534364192292972) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 109964249645128) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 8264952079822667284510) (lf 4362575925) (lf 4362575925)) (node (lf 141302345441489) (lf 1130533258372415502) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178789) (lf 8707908112678497615880) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414891845003001860) (lf 105562780467240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 1135023662652096552) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 936838892849070116) (lf 16040911047) (lf 16040911047)) (node (lf 3309929) (lf 140751985082388) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 9076536757075279380502) (lf 90119)) (node (lf 125906229436549) (lf 117657408553000) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 1144052852273938472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1130531060825522212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1122313) (lf 89620666974236) (lf 8707691956389057855526) (lf 1122313)) (node (lf 1062944631225090188) (lf 117657408553038) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 9298167919530025418806) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990771) (lf 1098986071620747332) (lf 1990771) (lf 1990771))) (node (node (lf 711647915559436422) (lf 139648916504616) (lf 1153051260133146692) (lf 711647915559436422)) (node (lf 31339772698647) (lf 810733700068573212) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1130534357481406472) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606910140) (lf 140753327317100) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10134659209) (lf 112163272900684) (lf 10134659209) (lf 10134659209)) (node (lf 4094074909) (lf 9298023791147809767454) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1107970730014720014) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 9076861008551869251592) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3441023) (lf 7674593222366639472676) (lf 1597579)) (node (lf 819750800901554310) (lf 810743600102408238) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 7822338316140471222316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 1130512369261789222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 918820090991370268) (lf 1153049059096592422) (lf 1006739467)) (node (lf 1071952929991475342) (lf 6641539521041959993372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197523471) (lf 9371954901322555981888) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 1098987171132375110) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1044953874765250640) (lf 1204243)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 6125057697579801018376) (lf 17249067233) (lf 17249067233))) (node (node (lf 14564139145) (lf 1135023667417153620) (lf 14564139145) (lf 14564139145)) (node (lf 4362592303) (lf 819750793317302312) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 118757658886164) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 972885281047347212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 107213927612460) (lf 7305793448880598712356) (lf 10000343173)) (node (lf 2751766537) (lf 954862086713409588) (lf 2751766537) (lf 2751766537)) (node (lf 110514274869385) (lf 8264961095818015064110) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 140754334040102) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 1144021518205829148) (lf 1062968271664152632) (lf 95117487743115)) (node (lf 16308936883) (lf 900805692213231644) (lf 16308936883) (lf 16308936883)) (node (lf 14027432081) (lf 9298167936022699835476) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 1107999867945271376) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 1135014320159031342) (lf 140753059381352) (lf 14295474325)) (node (lf 3825639465) (lf 1134992876326469660) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 972878683709046792) (lf 3482023) (lf 3482023))) (node (node (lf 14966579343) (lf 864776900026302492) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 864791188308672552) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 747682760361295894) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 972868788506902542) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 13087408206) (lf 1062968270321975332) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 963875883037933632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 7822284277342989189172) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960233) (lf 1130537659237564472) (lf 16040960233) (lf 16040960233))) (node (node (lf 7527046286980976582794) (lf 95668450738216) (lf 972891881875308612) (lf 7527046286980976582794)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1130494775062216712) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372058511608756486326) (lf 1062977065811017832) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777044238822162438) (lf 1008911876090257472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 918821190502776862) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 882790748645785614) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 1153030365385375752) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 918821195066474526) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1144024264971190312) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1130534358420930582) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 972868788909555732) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 972886381230080022) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 783720902826508332) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 8264925065921484406828) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 1130534359360454692) (lf 15638257865) (lf 15638257865))) (node (node (lf 9740205152082650513412) (lf 878296495806578716) (lf 972885282792177702) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1008922874427998292) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 7822338327135587500096) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 140750642962500) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 783720897659125804) (lf 9076734941847163109446) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 9371756723147742019612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 1130538755527983112) (lf 135804250415255) (lf 135804250415255)) (node (lf 210015244632126) (lf 1108016360619688046) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1777815) (lf 1008918477656555596) (lf 1777815) (lf 1777815)) (node (lf 12953559221) (lf 8265096195010743402526) (lf 12953559221) (lf 12953559221)) (node (lf 876647) (lf 738675560972320788) (lf 876647) (lf 876647)) (node (lf 3260711) (lf 7231790286609372577804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 13086556195) (lf 9002758795676143108132) (lf 1089541)) (node (lf 8486322024707295297670) (lf 918829991159496750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 9371864818334892130348) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 138003206160422) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 954848888547205148) (lf 972885284000137272) (lf 13624254603)) (node (lf 3154485289) (lf 7526983236581629083676) (lf 3154485289) (lf 3154485289)) (node (lf 1712209) (lf 1144024264971239496) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 140750777180230) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1108004269548552272) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8265042150715703230492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1130511268005314572) (lf 15101272279) (lf 15101272279)) (node (lf 17249050817) (lf 8560027915313891016712) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269907) (lf 1144031961552699459) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 95662746484776) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1062934734143586324) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 1044953870201847820) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 98966986424372) (lf 972886382169604132) (lf 11074117765)) (node (lf 57727112224777) (lf 864791193677463606) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 7527172397661583638574) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503584176538450182190) (lf 1130512370469748792) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112711552835723) (lf 878300893987373086) (lf 140751985377336) (lf 112711552835723)) (node (lf 1482805) (lf 963856087935942684) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 9372081019704308629600) (lf 15101206673) (lf 15101206673)) (node (lf 140204310421719) (lf 127557845606504) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626117) (lf 864790095440904244) (lf 1108019663248212084) (lf 99516339626117)) (node (lf 12953526455) (lf 9298113862040845713436) (lf 12953526455) (lf 12953526455)) (node (lf 1126021966727823514) (lf 1130538755796418572) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3227913) (lf 1153022668803866632) (lf 3227913) (lf 3227913))) (node (node (lf 15100797085) (lf 954848892573876252) (lf 15100797085) (lf 15100797085)) (node (lf 12953575609) (lf 963870381587218472) (lf 12953575609) (lf 12953575609)) (node (lf 16443613413) (lf 1130511268676403222) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 972885281181564942) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 117657408553027) (lf 140751985213476) (lf 4765048839)) (node (lf 7315234853) (lf 918844284810657864) (lf 7315234853) (lf 7315234853)) (node (lf 8560262138234951729288) (lf 8265060178308352278580) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927441) (lf 891820488761327684) (lf 16040927441) (lf 16040927441))) (node (node (lf 25840603750411) (lf 109955994943523) (lf 1153035866970128452) (lf 25840603750411)) (node (lf 103915996881045) (lf 7084333436405832597532) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 1130511267736879112) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852597305) (lf 1099005862830047336) (lf 7852597305) (lf 7852597305))) (node (node (lf 10671546503) (lf 1144019866924638272) (lf 10671546503) (lf 10671546503)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 936833944174329870) (lf 17114587295) (lf 17114587295)) (node (lf 3293463) (lf 9076734907762302648328) (lf 3293463) (lf 3293463))) (node (node (lf 1368227) (lf 1008893187614048286) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 1008918473160097832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 972886381095862292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1071975468637208598) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 900814493138354220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 7822230229749414133804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1130538757407031332) (lf 7449976939) (lf 7449976939))) (node (node (lf 110510650499207) (lf 878297595318222876) (lf 1044953871946678310) (lf 110510650499207)) (node (lf 7449468943) (lf 1135024763506229334) (lf 7449468943) (lf 7449468943)) (node (lf 1062963875027697860) (lf 954868679756595264) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007157) (lf 118760544624710) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 864785697394393132) (lf 1071975471858434118) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 8264961085922410414108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 1130481581190922252) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106334) (lf 1108019659154571380) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1515669) (lf 1144026463994478659) (lf 1515669) (lf 1515669)) (node (lf 12685058221) (lf 783720896249823272) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 828747553519894548) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 7305649320498383061004) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 107212853870620) (lf 7305739405685070168100) (lf 4630585349)) (node (lf 57727112241189) (lf 1008901983707070510) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 1130533259983028262) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 1008895937198424092) (lf 9002902921859335503928) (lf 7453250302387237781643)) (node (lf 1369129474180087848) (lf 8264852999531353325596) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53331750395977) (lf 8265096220299510841420) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513849524) (lf 1044949473161969744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10182981059645553156114) (lf 918829986596020270) (lf 9076861048134287851600) (lf 10182981059645553156114)) (node (lf 35737953558581) (lf 7822338307344378200092) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368585) (lf 1130517865075179532) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 6789149491433807593480) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 1144052854756982908) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 1144009971319816232) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1098963531162615828) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 9003074034455920082956) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 105564056191040) (lf 972891879727824932) (lf 13221798021)) (node (lf 57728185999369) (lf 963870385479794742) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 8265060175009817395246) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718443) (lf 138003206307896) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479126669) (lf 900827138461597726) (lf 1153052358839484472) (lf 112710479126669)) (node (lf 64325255864341) (lf 6641602571436743295004) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1130481580922486792) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 130856380489838) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957683957892) (lf 1008906378532118582) (lf 1153055660595642472) (lf 7822230220957683957892)) (node (lf 516147) (lf 9371909845535072895004) (lf 516147) (lf 516147)) (node (lf 794653) (lf 698140415144149006) (lf 794653) (lf 794653)) (node (lf 3195149) (lf 8560172030501967134728) (lf 3195149) (lf 3195149))) (node (node (lf 15100797073) (lf 1144000076923781148) (lf 15100797073) (lf 15100797073)) (node (lf 17248559289) (lf 1008911876090232872) (lf 17248559289) (lf 17248559289)) (node (lf 16443547813) (lf 1130517865746268182) (lf 16443547813) (lf 16443547813)) (node (lf 3178833) (lf 1062968268845580302) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 138549405024380) (lf 1153049058962374692) (lf 13355786375)) (node (lf 95119232770189) (lf 1144024266179592264) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 17248919761) (lf 118760410406980) (lf 17248919761) (lf 17248919761))) (node (node (lf 9961593105863866925062) (lf 112161125400616) (lf 1098997069488488516) (lf 9961593105863866925062)) (node (lf 6936804533563976614036) (lf 7822203199355556839452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070630109332) (lf 1130517864806744072) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2089211) (lf 140753058881640) (lf 2089211) (lf 2089211))) (node (node (lf 14429642887) (lf 918844288233209928) (lf 14429642887) (lf 14429642887)) (node (lf 2056347) (lf 7822203200455068467230) (lf 2056347) (lf 2056347)) (node (lf 15101321433) (lf 1044920335231418382) (lf 15101321433) (lf 15101321433)) (node (lf 3473695) (lf 1098997065461956616) (lf 3473695) (lf 3473695))) (node (node (lf 29140078370853) (lf 95667175669800) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 123151745400872) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1130511269615927332) (lf 15638257863) (lf 15638257863)) (node (lf 3178857) (lf 1062968269248233492) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1153049058022850582) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 963864887921655852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 8265006130714777223212) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1130504672680280102) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 864780749122306076) (lf 140751985229862) (lf 13490004101)) (node (lf 131404458746023) (lf 1144052853481914492) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062963875027648652) (lf 9298113881832055013440) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389566517) (lf 1062958374113345606) (lf 8389566517) (lf 8389566517))) (node (node (lf 114908697043081) (lf 94568939372588) (lf 9076861042636729712710) (lf 114908697043081)) (node (lf 135802102669479) (lf 7822284264148849655836) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1130485979237498892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 140754334695542) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14564139157) (lf 138551552344142) (lf 14564139157) (lf 14564139157)) (node (lf 16980091053) (lf 918828887084204072) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 891797948303196180) (lf 1876131) (lf 1876131)) (node (lf 3195187) (lf 8781388846397831544844) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483200005) (lf 10939924520) (lf 8707691955289546227748) (lf 2483200005)) (node (lf 31338833174537) (lf 864790094165835828) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 8264952088618760306734) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 1130537658029604902) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 9002947957855609290808) (lf 42334217805837)) (node (lf 3691421747) (lf 783712100156768284) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 1008922871206674510) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1071971070926241872) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 954870335063883822) (lf 1062977069904658536) (lf 12147925139)) (node (lf 4362543159) (lf 9371864809538799108124) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 1130531059214909452) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 8707610875103090622472) (lf 3293443) (lf 3293443))) (node (node (lf 157234323775510) (lf 774704907478728732) (lf 157234323775510) (lf 157234323775510)) (node (lf 12819292319) (lf 918833285130780712) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 140747891441684) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 6125057700878335901710) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 112159850332227) (lf 9002947946860493013028) (lf 1543577607)) (node (lf 15772000427) (lf 900825488254632000) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 8265096203806836424750) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718383) (lf 1130533261190987832) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 1135014319085289502) (lf 972886384317087812) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 7527046286976412385308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 1144050111280365750) (lf 135254427000950) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 47832446984211) (lf 107215269249088) (lf 1153056760375722092) (lf 47832446984211)) (node (lf 1548459) (lf 774706000279437342) (lf 1548459) (lf 1548459)) (node (lf 1024077) (lf 747682759824424974) (lf 1024077) (lf 1024077)) (node (lf 3244303) (lf 7674737322161552801800) (lf 3244303) (lf 3244303))) (node (node (lf 1581201) (lf 810734804009386014) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 954873077803057192) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1130531059885998102) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 1153052356020912142) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 139647641436227) (lf 1153055656032239652) (lf 11208417415)) (node (lf 130303739076749) (lf 1008918476381487180) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 900819986267308086) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857723298000) (lf 1062957274601717828) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 87420906365063) (lf 116561319460904) (lf 9076843027138708570180) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 9371729701549977747484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719085) (lf 1099008061853302892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782210711) (lf 954873085252239432) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 8264961087021922041886) (lf 4362575917) (lf 4362575917)) (node (lf 15101272273) (lf 1071941932995690510) (lf 15101272273) (lf 15101272273)) (node (lf 3195173) (lf 9003056017858387312648) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044026257412) (lf 109960827043880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 1144030862041055272) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1130517866685792292) (lf 16040911015) (lf 16040911015)) (node (lf 3342697) (lf 9076861015148939018260) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p41794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4e271845b20914b2602a92c8a5a307a42f8821c845f018c965808d0ea61f9c3c887550f6220443e9874d103a1ce41ef818f20064a54830822f204e07a42f8821d082e086c0af828f0526003c7e080a50212074408752cf8bf247aa966c18f20054b062f492c6845f17e40f7822f051e418c96083df082e13f4370870b0e264174327c6170c9d4b2e017803700663f8c82484ed07c2172c964c45b08114af60f48307043a4af43c452c7a0ba4b163369062a5870a4c10d52c18bd219b482e52bf851e043a95ec81b0e96024295dc7d1255e086a95cc05503514ade0d19056a56b069481c52b3802200842ea84eb08114ac63a5808ea55f1f9c3c852ad8b521992955d2130fed4aa614a821aa54f0b5c09c521ba0c21b8438990628a4b0f8c223921a8a47148c29e8524a54b020c8d952a38a5a4a862698520a53f1a342ea85b0a52f4a5c0b3529d8baa13ac90e47f387c21fca94dc04d036e496293fc30d24fd4a6601a80311f314a5e93a87cea52b17b427f8416a5271ff404792918fce1d4a198c60100ee109a197c32f06ca0cc2947c04502224982946c5c90c254a2e03280a7001d48260f39208a5131acc16386b6a4ff07a493f52878f1a1d7e40a875ea50b1434213528383d208fc10d9281a47a023a93fc5e500d6087293ec3e3084149ee0f48129060e087493cc16724ef1e3c93ac80d0ed90c0603e842485fb0c041ae82fca337020c8cd527382e615b42904c1b828e13da608c50b08410e3660d8c6b071a304260dc38306fa0dfc60d46bd83da013c10446b78d7a166c35b52718d3e1a8464f526f8bb20842274c4e90a9d49b605580e0a4d71a3435a52698d1a175435a5267877a0ca2932c5af0059498e93191269f671ec43ff4faf9f661bbc7d741fb83ce00ec13981faa4c744b437790bca4c302ac072525f8dee1bd439946e58d1a1ae2370c6e10b461b9292ec603045d1ebe41683590f7a1eba40cc313104e1ea640c87a8a4b71b7c36e83270a3d496605580e2a4af06c40d580e2a4ab135434a52538156041a928c1f104ba00b2927c06324594936184821ca497007c2d852498be210561ef8414a29f453c37790cca48f0f7c0378416a48b0b0c1bc52438dd64312920c36106e60a0a91fc1ef0bfe16c291ec10d0e95485e21a9216a4770d842a75239852628c291bd237149a1a7452352378d3e1a845485235811a1dfe3bf9233903a1d323cdc8150f3548c6306821b245304343fb479790361e5a90bd21724520232917d2130fad48b61ef8415011a48ae3e4922990361d2a913c43f086633ca912ce6705a636e2911c13524431a746dc521f8d3a2f0290ec3e108ba486e0258408a43316c437c86910a9d485e1ef81e90f121f2410e86c7082d205e1c083cc8e8b1d1440b43f187ba0fc27c7c03b00863e3a208c3df082148563be921390361f22908c54d0931483e1848bc8a41b079c0fd468f8df21a3a905c3dd0b7210e41f8468f8d1e153a904c2d30b7600fc0fe52078d5e1c12075c56f078e1c72073c0e7002603aa902c6f70ad61b6438d5203876203cc0e052018d561a942d8472b8fda1fbc3dc47078dee0eec2b3872b0e3617ec1ca87070c3247ea8ffc5670dee1cac8fec3bb0e39141628287e10ee947ee37a87050e0e1a342e785b0a3f307b402485d705d6083a8fbc05508091cee007873b0e7147d630f847a891302bc24480e4a3e302048f851f3a2de1fa28f8c3e30a36180421451ef878a1c7a8f6c5cb080547ae0f7831d045947a62dd81fa8f0f0f8c3c351e787821c628f2c50b084d478e273854ea3c315cc0f251df81620a6c08251dd85960de28edc2c30655476685e91270dda44ba8dec1ab23791c7e37b871e88470f8c21151d787c207b402b802ca3ab134c2a742f185ca0bc41bc51d3888a47028e8c81d0ec9202640d8808a39f0e3c0f251cd9b0235fc2a751cba38e1fe28e4c5d900ae101a3e2c7e70f89471e40e877ea38b1a3437144238a1a112421151c3889647062fb91b88f0f143422484268e871d0c3c340b7836202da8dfc0b3020d46f62a78363037146ee1f18422a3730f8c21251b78c0a0a928d9c3e3236546d62b1855718711dde32382a8895312a43a38776902719dc1ec47d590261f528d9c605084946c6301822ca35f07bc117414b8282052c01651ad84b60aa28d5c3e3085146a61f186050851469e0f78605045d46963e18759902a1d623b3c80d0ecd201640a8804a3471a3435951a18736467e37a8706a33b20743e0519b8c0a08b2004c009000216f431483f1100a20543e147df90461f7a3a3c7470fa91e5640f87948fc71fbc3f147e18e8a1f828ccc7c50fce1e1238cc6f70e31465e3e0881d0ff146560d681b1020d208641088230f45464e12d82a4a323165c36f518f86660db4156518d83e207cc1bc518b84b60a228c4c78910361efa8c3c4770a9d461637a839f0c861c228c1c0710146004c083518180f2041a3d2c81f0f4945fe1f283e70a9d45f60408424a2f70b0c8bcc25b072e0de23f9c5d508111eee3be810d90361e22085c10b003604323a4c7490f751cde39b87f30b29204e4098828a2ef134c27b517580e2041a8b9c7b30ee3208c3b8517190561de63f78778a2df208c410516d872e0a128b5c5950fee206c3f951699042208c3d95167875206fa8b2c475092d458e31083730a9d) (q (ReplayFast.packedGroup 6 0x8bc21584210ec1200e91e808888431084116830d20c2200c82b52b78a2e4bea942c08904e249ee3a982b90fce1e728bec7930b2a1ec43fa480b81024a123c4c5f70edb0f8c40544218842415a3b0d17d2005108611681e900c2108483085ef043a1e2440d874b20b24b2c0444421845e10ac82c80c30bee08b403081e920b6400c3b0807d1f820a4c10b87890f1e206c406874b0eda108282dc3e30102146c2134421845e08b40309059018617dc1f1842b011200140b384fd0841200e82c80c30bee0f8c401822e845b416406185f707c608bc215822d204d2046035927a884b01dc212480b88561092401c42b18211d86061822f0856470482c422d81061092061c0c31e5608b40d3905688330a4c2f881e907be129c401880b102220543d887cd0f1a1d8420c821f02c203ea116d04d045a030c7958075204e17c40388fc100e6400c02d83df20b240e411c93370f261ec43e9905b0be617d482e9061094e13fc20c505b845a016c82680c31e5601cc8018075204e40e411c93370f261ec440880711f820a4c2f8822f0856416430985c720b64b1c401c4a70ea3185c32840c3a0ae0694061429b903a200a061d039209a415c116805b053601fc03d90030ea2030c830422da62608b23adc81b0eb54a9e40a880aa51709c42de8485262949e63cb82b89f33043c434c28f0571213618684ff24f24b42116d057045a41323e0c6510f261ec440847658b964a9a39cc271090a0312204c00b02c508b611684090537409c81c806f045e10ac82c84312092172c30985f520c21d44966422da0ae08b4031806d1e560644801422d831e0a6c82c85f903de1ce4115822d077a0cb41b692c505511ce6801829b018610260d18f2a81873f0482c85f903de40e41ef822f0856021c21892cb04a2412404483e10b961d3440e87390eae1d943e0840923da4b24028847d1fc63e640928129014e4a2c06280c310d209c409a905b109a18b494f82fc8537063c14d52a789da4b223d5c8230f560d6214dd0590bf240e4117842b0536418494692a68ea30c2c27f822f20b210c496582512092172c95b92c91fc604a40b380890eda20343a852b789d64a9e375905e853741642fc81ef207208bc21592a7263a184c115822d251a41242e3829b0646417c82d92b7008e01147f182fd1f320a1c16b848504e2127c60a52b7a0b2171c82d905f0b3a40e4117842b1bfa028c08880fd033a3e64143802d1fc60bf4138812d256e0b5c26b8c16a54f41642fc822f08563cac21892eb20911f0626f84ed09d63f8c82f8129254d08be82c822f0f8201f47e080771e56020c813805b047602443a987e70f224b0c2f592c6a67f07a41498091247a085a39fc12900721cfa3e0d0590f8208ba961c1e904764b0a99ec68d0db94bde11d808ea56f172c2e492f720911f0698992b70f814ce616b84e302714b7e2f484a708291f063e0818f20ad1f0682692df20ae016c81c8f2b20064ce481385f907be4b2c22d85310a6e022c824874d0eaa20743d887c10fa64a5483081991fc64cf482f85c109c60fca99ec5c90d1a1ae435986e305860e6c17b52df9e5640e496f904ca677023c91e9336a5bf415c02d90032672409c2fc83df25964a34045905f0e9a20743e086130b66172c82492df07e54ce611f85f125794cde18392d0a66b01ac2f7927aa6670f8c2fb845308491d060f7919a845f08bc95b8f2a8e7f17c403781e907be029c149928b0e821cfc39c87b10fce20743e987910eba105c10f816101e94cc61f08408a65f1054996c0f70ebe1f32995c5450a7e1472994d2db20b54c9e161838f05ed4c9693383bd26470db415153218b62098c32c82a88f2f1e5c3c4531f86be0a8a98ec5f92637117c975531982ce1efc3b4c81b0ed14c5e183821ca5ff0f8402892fe812707a404953158c2e18a2989c1a520ad4c460db80e2a61f04a40b352858bee0f8c2279284a61b0714083530b8b4a169c016530987be0c3494a92d1255f4abc3e8530780c6023a982c1c524a54c0e3e0881d0e9a023a980c3e30b8e014422292ff892a101a97ec48d0a9d4bee288854ea5f30a3c08452f789c6417a8f2c3e30bea113c8f252f5836e013407141c7838e041a979d22b01211f26191832506f108be82c87c9045d4bc60f7822c8f931f2482b52ef8e9a022a976c5f7088a4bae2e58612a5d348cc04547c9a5a61f22973c7d10ca21f9c40747c9a09a09443e49038a5cb13c417686b88f931f2411d90268f93018c1ef81ef0bf247ac116900306060c7c830929509fe1f243e7881b101a1d2c3b6808b000a059a926c1e900c2024e2f7924c812302440008092a5c70a5432852e1863e08b296cc3dd006e0fca117d05925b208ba964c3e125914b7e27192dd83323f8a96dc68d0dfe1aca96cc67320c508be82c822f25a6415a96bc26306f148ce91987c0a5ab07a42f7830d04394b4e2fb92c187c6113c212422fa0b6416482683df00c6415c965808d0eaa1d4c3d887e70fa61e44117830325a2409c9609039063e0c74830929520054b0682c92c100c64164965808d0eaa1ec43e983df031e400c94a87530fce1e44117830325a2409c3ce874d103a1d9420b84fd20c241642fc81ef04560a3c96992d520c54b4e82f833505760d140cc8fe305fa04a45de92d302714b562e4868d251a1b7429b87210d65) (ReplayFast.packedGroup 6 0xfc2198cfc320ae1cfc90b818b06624a7c0ca900500ca413c8258f9b1fca0f7c251803d014e12040948978a58713d42a284988663415c39f921706624b0a921c79f0f850cc619881a120ca41b4376903aa42f490c03b9217209610e4832473f83463f0c0d19363179a062c0ca93651f3640147f2873f263a40a29b2d363253e413a4bcc9790e761f6425d536383464d745e6905725874b0c251904ea58706845ee92c32075418e8318414a6c340ec832824120514d7e27887f2a6bb01dc8dd4bcd979a4d6e0d18fc2a53f01dc90b4bcd83462f3403a8077012a4a7c0c5905703424d6481d832f209e128c814900714a92f3694f931d03464a7c90b818b0342415c9ab8bcd26b317d498d4bcda00a0cbc5e65357a07608e48144bcda09e128c8369029061a2f329a8c56f03952076094881ca53f415c9a88077253d4d5623b80b6a6a737e46fd854ea31f0ef48c75351a0ae46ec94fc1a3253d401e1838309200d4d3e24083f0a69b0fc42c38414a697409411c9036a5cb4b9481b5349a32e4cfa914d229267d4d1e99f85b900821fe49a2d19d07e54d0e2f18414a683019c14985e504354cfe2dc860c8fbb1e4c3ee53378bfa109a994d2af25a14c5e240920aa6273efc7e19029261317c41499283a506492297fc5d1080d4b961299050a587094c83252bda5f617c414992829f8b128c2508fc4a50f03dc943821aa53f413c2199064a52b01a497d85f1052608e4941c7d30f26086a815c253047240aa92dc5ff0455490e827842d20951f0630b87c0a437181421352178bee109a903c5ef242d47fe301925aa3d301c48dc441980ce10628b1c23b267d416603092829f8308fc95e484d8bca486a411c5b52551207e2f48fc0903b01bc426481b8df6458a40ac3e125c9203602e90588feb018496147ef87c24a7a3f6c06f26111f9e1ef92948fb701bc99b47d18dd2490a3dec1e723d11ec637a92068e0f1c1c8ff41ff83ce07fa0fcc1e703f107f60f381fc87db0f741f643ef87ba0fba1fac3dd07e9087e0f4821e842f07a410b441787be105a10dc1e9043508660f4821888270f7c209477b8f7a1dea3d6c7ef0fd91d563d887548f4f1f9c3e8476f8fce1dba1acc81f06b11e8641187a68e7b203439e479f902a1f6a160c81d05811d5e40e87568e6b206c39a45958fea16521acc7ad06b10b063cf82c08e7b1e84160400f8e7a003a39ac735001d4bee2f8806f09461052979c5fd24f94b7e03492dea5a301bc968433187c60cc2180c3e3060149be0f6926ea4ab1be492a41fb8b7e07ea924c06f24913e3e01f8f8ea3eb0f948fa5209849a48228fbc3e123ed47f637b91fc8847020421151ed87c247b23c3c0810f0d477e03d91de825b06bc09646958df21a52133c1f104cd1c5e37b87168e371bdc38d471d8dee1c72115c1ef045508a60f7822888f70f9423d41b9835606e2108c1ed0421083e0f6820e841707b4105420d83da0832113c1ef044d10161f0840488170f8420546218df61882382c6f50e091c0e37a8702884f0f8c21342cd83e60b3226ec3e709b908260f68208839706b40e547098dea1c22203c3e1080d100e1f08402a36301fc8d8505b8c02416a967c07f259d48161e0920481d71bdc07551a78106469a8e4c3e123913efe034806f1f7d4b962488406a5c30db41b3832aa5bb00b42d2822a851b134c28e416982d200b2143c28706be0a3296dc44723714b360778162a59701dc8dc521b847a486a964c5fd23714b1e22883e30a160cc2962c5d125fd45ee1de917aa577071408252b580ea13923c9c7b10f254aae38986e0a553094c30650038482400a92ec477093548c618c83789e5717ec795521b83d20a549185061a452183282bd06120ad46c60f783272361466e955860ca0c71cec3e550618346030a82fc1ef063e180c11444e583de1392608c6011821417601b808ea09b06ec0f250498c060c7c8e2503983d20a6410d502789c60fce1ee83f2843b07a410e500383d2179498b4fe387360de27e0c1e925be0a6495d4f2b8e261b726ffc07f03de0c9c92e47ff8b9e4b6a3a9c1ef20b910a6019808e845b07a495440c3a0ae0694061822d20ae40e48018f2b018610a421e9049085608b482b903907c6030c3a984270c0237fa3a9c0c325661bbc82f44299e5608b48268fe308524c4c81c4429a0ae030c8019057259a030c6ff80330186095402f808f07c618043a99027010610a23a9c0c30bca1d4c3f387911f821ffa82ec31d233541662f292c2a09b066482b50038a1637fa7e0c07d23553ece2dc8dfd8bbe18323ffd2c31f8108b682b822d20991d8634685d525c9139630192e0845b3cac03180c3086e178c1ef8255045a105c27e8dfd0eaa1d4c3d887e70ffe1e44272902725a20c0c95a81e904360a5482e80932435139606185e307be105c27e84e52072064c80184ff20c2180c18f91c50c1a16dc82f44e58186178c1ef841709fa139429b87611bff1bb48304dfd80c6030c21b8255011e00cc96e47618186183437785b30b6a417c994906289cb07bc06186091bfe37f447a86ef0dda417c83090630d1a180c36e87150e2619fc39385cf0a7616c4272861b0a9d109604191a888431d547d9860c845f3ecc3aa422d818610dc12a92f28187416406185f707c608bc215822d084a3caa116c22d0476416406185f707c6))) (q (ReplayFast.packedGroup 6 0x17dc054822a81f317ac11640a9809a002c9d6828f057209a40db811324d9002e9d6915b27463e1c7ee805d052e002c86a82d1060a0434909875b015242a42fc83cb01ee02940538fb901f2447c041874104560c6c154825b0b1606dc02680e901c211f40909137279a023425d879f0e9d162e7ee800b21aa4e8c7c3915b060a043405490a924261d6c02e8297079603dc0538fb901f2447c3a083030bf2020c96790210ed23ffc094844b82ce13f48d543cb894a129c89b911f0106470a182c00b21aa0b449d18f8700ba4eb43a5808885a34e8c7c3802f006a00cc83e8fff0583173413ac2e9041d002e9d18f87001600dc01991051ffe1d948a5400b8ece3ee49d18f8722b601749d693ed0e96484c07c800b223d03e69c592de815317ac3fa400d85aa4f82005d15b275a0a5c9d18f870ece01749f6874d0e9620243a7879b08961d6c07c80f7001a002c05491c705720aec329837f07961c34412882b0f2a0d643bc827505a206fc0fe83050b160b02329c6530b1e1952225d15b094a4fac22591368ecf4e8c7c3915b052e01749d68031014e4fb43a5875b01ee129425393eb0ece44da9f6d3a301123e1a9f5d3a31f0e01749d6915b094e447c8e08083011242a43a585eb021a1fd29f4d29101114f9e04091c0a7cb11f49f1c5c507e14f2e2fb93caa7c3170c0fe53df8b8a4d3a9eec5e927b700c49ecc4a1249d4f5e0a682faa7ab11d431053d385860cb23b3c44b223d04e63b38138a7174e8c7c3938b0862014488252bb80f24aea9e8c45b0c254f369d18f87087610d488292ed223d4efe2fb844525194ede046923d04354eb68ad93a31f0e4eb49df915527a24f347dc804f276d4f4621593a31f0e08ec12390a920fa17e49e7c5cd0c254f369df915500224e8c7c3823b048e42a483e85f90b9a4f1489b914b08c2184a9e2d3a31f0e4eec9e2911ea797112c18053c98bee4f1e2278612a78b47049e1c44f2295409e813915ca783111420353bfa74609547c353bd8c0a08aa9ddc5e900c600c425093b9a45610529d6d3a31f0e4eb49dbc24720f94e2e9d18f87085610d4218938aa76701749d953b5834a452a9d6d3a31f0e4ed486a93ad047642a29dad3a304a23e1a9d6d15b27463e1c12a93b522aa4eb489b53b5a7463e1c7828f0304aa45542e69389041e016c041807b05d2447c7ee8fff086a00cc9d9d2df245748ac045427b85ce09ea9d8c4330c19466e8cd8414a75f0fc48cb860ca5f301c408880ab25f14eb633c915ea75700ec136920ca753010416981fca74f01ac183821ca74b175c10753a38346452a9d0c2c3077a0cb29cfc59723714e762cb820ca7370e5c8c5539981b2127a9cbc14d22ed4e560b6812ca727012403a9388a7231734106538fa38e1fe4306440980ca1d6c3b4840901e94e363e3874303f909ee13d8208a71744dc88285cb10294e262fc85cd270f4bc4115820f22f608329c2c5d9041d4e0e1b38288a7031764106533380ee4cca9bdc07723814da63b291048f0701dc22980a28ecf1d9c3c15361866a0cbc1838bcea4531794914535b8856110c99f9104a69b1794121821aa50717c4037829509424a0a97cc5f100de043497c821aa69318fc33f53278bc610cc20a87cd24261e7c3fb9368a42f0a8492d51c5a42e4012828d349262d40061df832c86630cc49ad46158c060c9c8e243318342065419880a12002185403a85f925e2119c82b90510946280c81d8347069229149938a62a0a30cc430a860920a118560d081a30c294d2e1db83d8a65b00f424092e589761f643eb919d24264d32835c06925be0a5c9964615a0d60cc430a9000a59b0b0c17b51a58c0608aa835c1a30342415c9b0906aa0db0b2c92a506b8662469497280a1140503ee13185b081f303ec00380f8a0d348bc20a461580d2415c251840d03de10ac234903b20ca1bb437785e320da41ac83784150c061fbc9bb87cd0c2a41a495392bd852e194294ac297146146968008075235141468d2905108ce413a8d2c45108a64192800d00126b5411e11c87daa06b490c98b50258b7a029c01e8271018a46941f85001834640a4198842b031640940d0905707be068c800845f0be24bec81a87cb0f9e1f4c93a87932599409619890570342062c0d1900108a610ac9a592bd204940062158cab200240a42158067208d40d694a9034a59b019c0f481a10316065481d90051fca0c1c0948041043e4b3439d537389be01041f95361a09e01dc9bd5047a6c240ec832900526e6411a9bfc47f24154dce1839372a08f4dfc2289046a6ff413c223904aa6fb068c234500380d6400a9bdc4a5235617f483452bda0ae019c95e904ea6f3019c95e504788ba411a914d22926814dde3468f2aa6eb11f41f653738bca48a410e53718c321fba917d22f09754c5e01e9316a6df17041f9536da32e0fb29b5c4ed26614da625d860d08fa4da29abc5b910994c96149821aa6270d6c199503780963f0e2e58406979b0a4c9434a518bea184a198c1a31f864d745e68331008a062c82b811d03424d9452893572003128c9894a51a06e40048128307052629449928a2ca6d316cc203521789fe41b25e6d057179a068c90b536798b60584621536580ea028a9b1c5f5267940ae0f785ff25e200b4164812c995740ac81e823d20450cc60d1833092f3138c655473f8b0e) (q (ReplayFast.packedGroup 6 0x2443a59213082a128c89b867122bd0b860058f051e060a3c14f829d06f24e8c7c38255001617fc13d911f01061d048dc82c3085608249e6809084f7095421b85e301221d3c948879b0ffa0ae430682690b6608320ded3a31f0e095400585ff00ba3c1478190d5037a08a43a092f1053e0a7488f801d00224d6c83e915b06f20b84166859b041d06f686a93a31f0e095400585ff00ba3c147818303063a0c6c18c9021102a0a3c14e822106f206f4017827b20fa013c02b80531f7244147ff80a707ba10f42dc8129011a1d34948873b0ffa164c306427b805e4e8c7c382550b764d6c88f91ab237213f4215808d0e9a1d2c8e3876927563ee4026930f1ffd06f61bd90d527463e1c12a805d22b6447c8d591b909fa10ac13d907d006a16ec046874d0e961d3c8e387690f36483415d826b0812059c0de812b06b21ed41e6427ba7463e1c13d82e71f7208249b493cd84d249ea9d6c79b0571456e9d18f8700ba4d6c83e827b05ce3ee4104826922b54d6e2f1843726b5205618c831b001617fc9d18f8700ba08ac00d80110106447c21b85e3102a41f49adc035262316ec83448159e0a3c0c40a826922b63ee413d9310a2b7178c9d18f87086e00c40539369249e1d3494884a30eae1ff489b80c5267e183423e914b220a16cc22a8406902b082410682e70b32099c1bc41278b52166435c400ba2b64eb40059155024e3ee440a935b20fa4e2e2dd85df271e4eaa9b4c03100ba02329add14b27164a443fe8815024e3ee48ad800b22aa177c9d693a31f0e4cfc3069369220a16cc2db913700ae45749ed84eb223e4d6c99853c580c203e29c5c815275a4e8c0488f86a7131434221921aa6d320548ad800b22aa177c9d6860d267e16cc2db910522ba1154275935f80ae4cc2993c0310bbe41a295ec08f0e9a471c9d54815a57a205481052bd801645549d18f87087e44dc21b911f0846452a40ac1271f724e8c7c38031275a017c04493a31f0e002c8aa843d220a452c21b911f087e44dc2158f051e061d2c08692bd264e205424391b90b2e1684203801308f54af6005915522b64e8c7c3808300fa4af2993d3a31f0e002c8aa8437223e10ac8dd52bda1524d7c7ee48158a12141c2a74127801645549d693a31f0e049c215843f086e10f489b911f229644140288491261a472420285b30b2e175483e84df09da1e1c8ae80351ffe408416c8129027304e40fe4127a2b6002c8aa85df275a4e8c7c3812720fa16ec91643cb88fa0fc20bdc1132609049e99393ad27463e1c0938fdd00ba023c0938fdd0796447c8ad800b22aa177c9d6874b252220243fe933f0c1a44142c485b3257a4c342529136824f013c0f693270796447c1f1800b22aa4eb49d18f87015601f401681270226494c0dd9369011e1d2c0868769102a13f40bd816520414da69d18f8700be018481090a902f646a240ac07d27463e1c08491ab051e181440a535f85324d32993c3cb223e002c9d18f87006a00dc83e91050bb24c3433f531184ee0de2986c4410b1548b630691d38ffa1e5694880908797456c00591550bbe4eb49d18f87081a018c1e591d3082a493c3e6802f006a00dc019879f20fa44147ff87950bb244dc3b384bb264e16dc23e847122ba13bc20551d3894e12847ee8115226d0f2e9d18f8700c6456c00591550bbe4eb41e5802f00a244148cdc5b920d34a4c3064815a69a42a21e5d3a31f0e018c8ad93ad07963f7496f87d30eaa023c005867f0f2b4e8c7c38035006e41f488285d90b1611548a543cb81564e8c7c3806322b6002c8aa85df079600dc01991051ffe4c4423e8491226e128483443cb8796441440a91370f2a452a40ad3a31f0e018c8ad800b22aa177c9d684a124591e5622a857f092213423b3c5df0942466a1e5d3a31f0e018c9d69303001645540b1c5b9079502a62e584570b15002e00593ad22b64e8c7c38f051e0602a488f806302c610ac9c584311f7244143ca874d0e96471c08680f9215217e403d876720fa4eac2e1928d22b91e569d18f871f721956018808882c7456c054911f0bd24e8c7c38063275a058c88285cb0caa42a414a9283043644dc3c884572522162c04680311f7119560b1910522b602a488f85e927463e1c00593ad1e0a3c0c03d876720fa195401a93d9226d1d9e02b93888cab172c22b858b1f7241f4143826d1739194e02a935e8b17014440a4163a2b602a488f85e927463e1c031800b275a00dc927808d09421d343a59137233a04343b480f92152058c83e85c507970fcc182c55907e1058e03d85f927463e1c0318f051e064e24009805325e23ffc1818305204204a40b181bb0236041a182c07b1e0a3c0c9c4801305a3046c98640a9a7463e1c054805f2042202c8a540a9801601f43c480a8845b09b415c40a9a2b64eb49d18f8701523ffc01980890e96043407c90a90e9a471c00593cb226e01f47828f03045a44149e28fb905a241f4027938885a34e8c7c380330bee17140fe82d922964574227928c845b01f48e940a980164f2c89b807d27463e1c11680a9006e474c882422da7463e1c21d9369229502a68ad800b279644dc03e93ad27463e1c046874d0e961d3c8ce810d0f3603e4854822d01523ee2116c22d00a6015483e93df220908b67828f032382111488293df271241f2054d15b275a03e4854800b00fa) (ReplayFast.packedGroup 6 0x6bc0d8947d04aa3344024947aa8fb06c40d785df03de51dca3dc02d28f316741065477836206bc8eb8d2d0092334421e922c8f630e6c3d8420b85d6082aa3ac62d0c6e16c2a39c5d10b9e13caa38c6fb28df187c2a7546d83e207bc151546b89820fe42395469898218ec269852b07ee5174279916524010bd6269852b09e90aae17a82aaa8cf098415454658c6a18ac2d854638d4e1ab42d854618b46165c35c545f8c761272a2ec60f28b7106c23454598baa194c998945781ba06e2885c5450a7e1482874c52d28893dae8748f6b0862442aa2ac43b08723e0aa29d0ef1eba10fc88054518c3611eaa27c3a10e0951360a282fca8973cc4838824320590aae2eb8210854f0aac1b382a6a89318ec24b54478e4e510e32f9442a86b1b64a1a5445828e13d2970d2e10549510e1e2871c99631a7c3508cb0a883175c106543f8c0608a2a1ec4db025950ee1ca919e83870ed436681c2a87301ec1135437a0b6486c195543582f20cb2a19c3b50e1d0b7e1c281f7068e0b7aa18c5d304191ebe36282bf0f5e1c320e1c1610e2245c40e1477781da1ddaa17c5d3041550b61d0919ea857088493354298c7218be31785b0a84f0eaca04542587561c32a05c39f2815031e06880c6a847096c1e282a8818f031c01654218a7e126aa0fc5d12661507635f8159065d506e2a2849aa833084c18854178f521dd2a0ac5d5080d504e2ff8228a823197c1e282a5281f01ec154540d89ae04b2a05c72d27fd5026361870ca80f174c1075405828a0beaa01c4d30a3d500603d802ca7ff18f48cf53f98c7e4fd606c8288a7e70ed438693f1a2e207029edc60124f91f56326870e89571c3c3ea84aaa7870db414253b58de61d1441353a387720aa29b7c6cd0e194d161d786c50e191f8e3f1882aa53f180496552318bae082a8aec47b0a9d455602a92fea29713bc35b513780a6082288fc159220b1afc19650d58b9a082a854c081237541f61de92310559409e2e293aa9fc717347dcc04904193e1e229929e85e3017404442bb81624ea213dc5f10435042635c86b305863f8a07fc035246a0c6a058c7950f09002e07f93a31f0e002c13d9217215201849f880b120fa00d4046874d238e0aec0e281091f724eac18d85c522aa1114882410985e209ec15d807d0156044c0844fff8bca16ec30642f181fe4e8c7c3800b04f6485c854806127e202c483e8035011a1d2c08682bb038a0a3c9a693c322a90aee88f800b05e20aea782c5670e350bc613d80b120fa002c90b90a927463e1c03093f126b503fe13d800b27463e1c21581c5223e10dc07f9154838b01f496440ff80164e8c7c3843527b502c600593a31f0e03fc058842b2592447c21b843527b64552058c0ff0162447c00585fd23564b24298914a81634ed49d18f8701623ffc019800b04f6485c85485f101fe43549fa9059051e071401182f0838b002c13d9217215217c49d18f8700c202c47ff803327e2023c3a59213082e13f408692d106064fd407f81c503050b062e693d08393138c9b740b18162455402982c127ea06248a540b1816207247ff819f22950726058800b04f6485c85485f127463e1c03093f10066023c3a692910ffa0724175915d081316dc30641c9a7463e1c019919d204e083c02b93fd220902c6005827b242e42a42f880ff27463e1c03093f11e0a3c0c86a93f508123ffc019808f20b21d343a5828f233a0434909902725a2105c18184fd0dde457489b8023016207240c1513784f60bc60e2810e8163004c05882f1041d10268af840881ff09ec03c807d223e4e8c7c393f322aa10dc9fa800b242e42a407f913727f203fc9d18f8704f601f488f93f322aa10dc008800b242e42a403093f1041e16cc2ec85d7220a11b48ae8037177a023c3a686a126894fe69d18f87086e17c403093f105d20bac7ff915d006640862db808f25221ff49d840ffa7463e1c13d807d223e4fcc8aa84370016485c85485f100f2408403093f127f21e4496880910e9a1d2c9098417229605849fe910508aa27fc07f8b64a7fb46749fdc03702c54fe69f893a31f0e4a4404780370062452c8828fb927ef176422a858aa7eb002c13d9217215217c481093a31f0e01847e090d4a7e7002c13d9217215201f488f85f100f240849d18f8700c217cc2e693b521aa184c2158fc0a7e309ec005921727e242a290bc07b242d4fc69d1823b1f0d09ee8a5819904f54fbe3a5810d10194fb63aa8090a7d7013c1064fdd85a607e213dcfff04f63f748aa535f8bb24d7a9f0c50d23553f760de90a927463e1c12180331fba01744019340a7b719bc89b427b84f6002a9ecc2470b860b64044877f03f94f3602982c0a6d7176402b9386a3eb08ac8bd92f0a04f16cc2ec85d7204e44128f5c07f23d5457e02985d705ea083a8adc53108e5205602884048f6b110c9b544098dde457218dc5bb27550b9e2ec805708150b8605791f4837b3f7400581bd0577455413dc66d22bd06f69d18f87001617fc02e8255037a0b9c115828f04f641f401a85bb26b6447c8dc842b011a1d343a791c70f3607f41a282ba84f7002c9d18f8704aa09ec02780571f72441421e80910e9a457c8ce8671262e44da13dc00b0bfe08ac14f828f25e20cd4170835d065a4e8c7c3827b223e46ac286914a85cf4e8c7c3805d0016020c88f84370bc6)))) (q (q (ReplayFast.packedGroup 6 0x16fc834d20d0e734eb43c0400986e60da404d82a5055223341b082890a9a06bc0d891d7093a014c0d881af23ae0a3c01780090e7241a494291aea8f70ae49f4879ca35f34b421891aea0d306c40d791d7011a1d343a7919d0f360ae41388d2d1a3216f40e483f11a723524a50947b1a7a17e4488c46125191ce66a28e8304e22dba004c1b1035e475c003891101221d343a7919d0eae1e6c0048d450e723a0a004c05f00c6002415c82711a5a34c42de860507e234e43c394a08013185c68e8dcd04e21214004491180c610ac8d7906912223a8a8d7c42b122234c2834c27105721e6414d928b1cde2446302830081df00bc2a685430a9251f483482b90f3a4a4404880890856018ca59409b919a0d841b98289122251f4077809b29023384a5791af0f2e37b28d7c91101365204a578ce106c20dcc14488cd01de51f401781b1035a41a48d794b50e9e1e6ca3b94b0a96b0244017854d0a861524215808900c6017c9a98dc302f2486aa59c30126a541a62ee86050bf237e470280630b6a10dc83454b1821e356aa57cce12936095411585f91c09520604d89112902526c1238249045617e467e54818b7e520404d836106e60a24466891101de185ca3e81b1035a07ec3c088050f3618a4a3b8483295e33d4a568cd4a95f52041b083730512233448880ef0c2e51f42df81fb0f02201431484830f3651dc3c282b9057a0a54a579291036206b4a58810f1add52c60d881ad021e0f24466802f035606b4a5881e50b06362aa58c4cd0112018c8d98d6aa95f06c40d68d5f1c5252b608d8104a903026c1b083730512233448880ef28fa348466882472901520e02f930ea9030d841b98289036206b4a568b9681370d841b98289119a2444077947d01363484a408249046234f49938d24a90316fc0258617005e48343c088050c5252846058d15052e2e5a605c1b1035a520a04dc54d119a012c24e836106e60a2448880ef0c2e51f40d881ad0136302c2df81fb0f0220143cd928b0c525284a3b94831acd51de14b82b89817012c5b78df48137012c04d8df5090a302c14a94811bd9026e02582490462026c2428e7b264e388204dc09b143103bea3e854d1a8a38340778d05009612747418485173e0924118947681df3514017824713ea07ec3c087850eb203ba5b7c485173d03be94880ef02360bc46bf40ef9a8a153424d8ebf090615342a18549036206b46058b6f018a03bca43c10f23992446466836106e60a242a681af0362475c024849d12223a0c6a28d05090a09c45cf823b04aa51de71c8eeb264f17e411549118a9a06c40d791d7093a2334024802f06c20dcc14493271a5a33442de89111a4a08ac2ee85f91a7a0954a3b491184762442993c1b1035a09c499384851816520408794aaa903302c2a183690456180c38f8c2f0c9a3092993c27119da4b74710822b0c0a17e47378e7b00c610dc2da8255264d4b7614a823b172d1e5e14a85eb00c20ae43cb821a923f142c1964911836206b414a85eb00c2086c3c89291021e0bc468a48cd86c20dcc1449479123e0d841b98289035e0da40d8948128fa247446682a9054a07bc01683e11222528408d8846922351f41f08d411c1239fc24088471d760464a4382471a012336a3e81af036224444668efb052a38d40f792dc919b24440d881ad021e06bc0d894ab03de00b41f088cca95b0a5c0878d14a8fb52b4a3e8d40a903247c1b08373051215340d78369036212741f0802d03de0a94a5394ab122252b4a408d40a95b09b41388e08a95752ac14b82931c7152ae2a685430a92357ca54c2952399529e0d881ad021d529671082931acd52066928d151a420a4c1378910a8f306bc0d89480923f51e41b08373051206bc0d8891f04de09c4a408d20a92f06c40d6810f051e4edaa40c20d03da1674016491f86c20dcc144948128f2525c2a6849d123e465448e811b2941528e1d483cc923b06bc0d8891b123a00b2a50d4a1090611fc69654a19a6a1214739549f822e465248fc373035e0da40d881ad05462444466802d123e232ca4f891a919b06b4490891d119a527e0798d67090a3452a4bc36106e60a24a4081af03620f848eb802d292e238ca4ed49908be526ea4d8231048e3392a4dcded04763382a4cd499049208f46f654999c0a08c4718549786c20dcc14481b1035e0f84016859f29021534203849b2932525c12482310cde38c2a4cc1b1035e475c6f69493036206bc1f0802d23ae0da4a368d5b05262442a4bc1b1035e0f84471802ca92b04648ca549382364652a3cc36106e60a24a4081af0362350471a9479005a07b4704826d292308c4471547986c20dcc14494811c6a35040d881ad07c20f8c73f8e9f007a17c403794791c1209b42e28231241a1df40869325291f086c95f8d7aa907046408254818a9a06bc0d881ef005a0f842ce849d29023504a41820d1c11523603185e32335520e1f08e7f04da24742408ebb2906522e3378ee6a90f09b4472548384922392a40c54d07c212741f1948104de16fc48e94831a5a34c402194871a7a178c217948984924e3c3de54878a9a0f8424e826f123a520c696847f290b19bc69a548387c212142418e7307c219c474754818b3a0f84a408271123a12141068df4a9030834690547f8bc641a2488c1af03622444486802ca8fb09bc690547b83de) (q (ReplayFast.packedGroup 6 0x34420fdc5bf08b6110c67e8cf10492178c9d891cb03f52446138848303562b7c488855d0a6e309a488cc21038a10b467841ff87ea0d841b98289119a002440382710a9a06ac0ff83e9090a127456f857f296507fe1b083730512233400483f50346201c01791af19da079c02a845519b207fc22a92c919e20f7c834949319aa029c4885069836201a40368cd505a233725b7c2490cde33f20ffc5bf03ea09c40fd81ff2936092416c85ff19fa4a34684491199b21df439a8129031e3372403c02f19a2012c02480471a5a51f469088071a7a17cc4888d3908ce4a32488cd191a4234b41b0836f0a92352417f84f920d1201e2de82490f7a1e148e387c50ff24dfc69a8d3908c64b24698842f0bc618321fac009119a00bc1fa88071a6217f44888d3d0b6a09549f68b6f0f0a46e4948947f885602429f6c255005e06bc0d891d727da17f48dc84491a714fb6696843d1a6a4dfc9dfd3ed0f8d244600483f50cda3542403c3f50012233401793bf27d234f42f98807122210d4a424911805e4fa469e8063011a1d348ce91c7122234842df8b6e922300bc0d781b123ae014c6968d190b7a0fc40e494a11a7224446a448079a7a233400b801906c20dcc14483690476091c1288d251a42201c11585cd0b524c829dfc02f292634d421a842096df51f49068d208843018c0d881ad021e0a84692823b0be2525a1fac009119a00bc1b0837305120fd45b793bf00c610849f48d77294e0a3c1508e31047617c410d94970f1610c48e38e7b03f6015c70253e980c616d412a843728fd1086031802f084252dc73d80571c0a091c0fd93e90f0952de218881a884316d412a84370bc610849b453bf805e4efc1388e9b04aa52dc3a6879905720a3ca5382f11ad552de2da854d035e150c2a481b1233a471c0fd935323ae39bc242843d07e14efe2a685fd237210ac2208449093a4efca4994b6a97339ec7108255296952de1388d67090a133450c53bf903639da5b7c3f504e223340178b6f0906528475b805704aa415c18d87810f0a1e6c94882b9051e529c1788d6e96df2dbc2a6849b07ea09c40438009119a00bc1b08373051206c40d68a19024a4efc75b8e9304aa0714215810f054238a4a5ac0610bca525a9dfc27103562b7c0438685296230849df84730b0252ce2ab8c2aa96310ac21f81c51d354efe02b81b1035a043c1509499173d02c612380b106352dbe2a6849b07ea09c404388cd06c20dcc14481ab081a2dbc56f93bf086a308423683fd295f157461353bf80c6103404381af03623adc12a935b086e415c61091d708d92dbe031848329423adc02b825526b6415a1fac009119a00bc1fa85bf048e4eac3c29291277e4a1412385bf27561e1494887810eb209c401794af08560224003805d018a120c5b754af848e16fc9d5878525221e043ac8271257a4da400380c5090652846b78e93088a07129dfc66f00114a160318088a04b0314003808898633a5c21a8eb296df35bc0e28e9287eb0fd40048c3104e20024466836106e60a242a681af0a9206c48eb80530b9a12748128b6f041613e4942823b1c42364c71e848509c6309a942cb9f0cde52825b7c2711c3a392411d8b6ea04b09c4128902487eb09c4004836106e60a242a681af03620fd41288c3123ae1274812cb9f0cda12147474c318cda3862614c1b1035a1a1e150810e87eb00242f98271119a0d841b9828904561a1c32c83f4903712148124687a42e021c337836106e60a242a6849b024a415c2418a1887eb485c2f98019035e06c48eb85cd247e026c6b18e49090a4094077c42b0c25026e1b7854909ca4a12004c8cd002e00641b08373051215342a1836906de152440d809b054a0024077824704aa094440383f51c1a3bac3438e60900f0dbc2a48d211a7a34a4343c5cd0bf213949df43f58a9a23342a1854910360dcc1b4809b054a0024077824704aa0944618849d055200bc00b801906c20a24138868718520fd424294a1279639ba1fac5430a920fd46fa8e491cde17343a984e523524f2429043f584e206ac56f85bd25160fd44034c299cf6121450c811b0cfd1a1e3438e7b0b7a4a2c24284311233201c3e283f08d0f17a41ef82710c2e17e46148df11c9217342de928b090a16c440089190d0e1cda614c5f906de152496784e5185217349dfc5b1250b082c34a4c298a8610342a485271bea370c70a848509fe30a2618c01700320dbc2a480571a4238146f885f90b9613942d88695251a4efc21584571bf24eec82b40ef80120dcc1b4809b054a150c2a685491036233400b801906c20a241b780ef250a334413894af07d246bc124824519fa33a42fc85cb259e13942d88cdd1a1a1a5494693bf08ae116c678851f19ea13fc2508c30a95f4a14668827106c20dcc14488cd001203bc017854d0356127467685bd251612144038adf07eb1f142ae83f4a50b0dcc1b4809b0552045c0d881ad06e60da404d8107055141a627182d9182d03be6829069048a0684730400986e6026c14788cd06c20a2400480eea0d334140248e0c81df00bc077928519a2012c0248d2d28fa34842de9068a903471c3cc528584e20ae43cc829b238e4a2c0fd91afa35e015c0258ce0a35f33b40248df481df15346a28d0504e2012c24e8b6f1d0500261b9836901360a94154828f119a00bc004947d01de) (ReplayFast.packedGroup 6 0x222a46cfb325be359aa1bced71f6639da6d3ce771b4e39ba949c4eb08051a1e14794a685a3071409240b1a976095400481b1035a0b44949803101621a1ca1b85e300c64d6c92790570942128c7068d5b292e043c1508deca86f09542a685430a924d4c07f938b00c201747518e25242e35aa479ce6f26b637d2343c03104aa18240d781b1035a475c4798e6f1ce6178c92793dd09463a0c6b38687297123ce0189437291a3a4a058d4bb00120b449498255035e06c40588eb311e638048eb8e77286f4efc98b48f384aa03fc9c5806100ba3b5c7168c291ae502c600494bb05a24a4c12a837306c202c4a5094370506383482b85df20a237d42218031035606640c780911b1e370c3a5805f025223cc4778b9d158e02ec39a54378c120b4400494bb25265284341803104aa06bc0d891d7296a3a0c2ef91d30c1a16dc74394371b9a017c1fa874b021a03e4a5f8e20a99716a432254bf801206c40d791d7297e3a2c37681a51c9152fe28587ff0a6e486aa1bc1af06d20dbc0d681930a1a060c72494370dda14dc3ff8e8aa96b09548e98fb3267e17742f094bf1e1d528605883e3006209540d781b10c3219a42fe80910e9a4a448ce87fd1c3207b42e991d7294216c47479317267e07242f08ec30d1a3b1aa50c1af036207b48eb802d00a6368c98b8d9aa527095469c929307c6528469085bb006a02443a69291233a471c3fe81fd1ffe34940f794cb0c1a34b42ef85e108863514a5a850b266d532e12a82cf1a4200d42dd836107e63ecc99f84df0d4235142ee85e11a92186433494b523f61adaa50c25525260f8c0d781b103da174c8eb802d1a5a00bc0298d1901221d34948919d0ffa07247d9933f1a9235142f085e50c323534692868d247d4a4e0d781b11a6253242f1806323ae34b401b919a85a352ec004866b05a2528400486770cd609542a685430a924a4ca6494cb26a64e2c75154cb84aa4d6c70c54c99a4234c49adc06326b54a4e00486770cd609540d781b123ae53246968d451a6200dc7d98063252553260d881af23ae0954a658e831d46178ca6454cb836206bc8eb82550bbe532473794c52996359aa64c031267e1ff49489369011a018ca658d6aa94309540d781b11a723b5c74b80310bbe4e2c0318e01011a475c94894a11ced0b46004866b297609540d781b1299234e476b80310bbe4e2c70091d71cee4cfc3fe929126d20fd46b982d11bb15326004866b089206b41b98369036246e430282a5021e52ac5d554bb801252eca60c6771a2152eea6494c11a0a177ca5d8ced19f2334467a9051047a339430291b90a6246aaa64d4c11a0a52ec67c8cd10c12002467894c519aa532433b94cb86c206ac1b481ad023615fc0f281a507b153266788d0519da33442a68cf5093211b424084a11951531e037884ca98b029ca61c4a720d55306a5b8008a97f142c8d554bd84920c6aa5dccd1001206bc0d894baa093142c82443f987f200b2a5dd1d719c209249c58d05296f19a468854b584aa353470a80ff2716018402e8f0f1c8230a46c354b3a96617fc2fd8e40a9673c3c3018e38a9431ff499f548f8c3248faa42c5d1278d51fe1008282a4cb06bc0d885ad24c94fb62e88455278f123c20353c58496023a985c1af03624c2a942c309177123362fc8612900f118c769409b89022862004c009013607ee68081f983463b4a04dc00906c20dcc14488cd03f239fc2a6849d1a8200bc00b801903f63824029809b1dce095421e8807250a3a7c9f68efb1f664f1c3fb8605021a4f1471a53eda94e0a84a5a8e34a78f177c8288ebb06024c862248ed2a50b10f412a81b1035a018c2f1808d2522043ca4b87fd1c6a3ecc1508efa900f00241b08373051223340fc8e7f0032005c0178d410a9a12740fd8e0900a6026c773843d04aa16e46bd93690e9a1d2c9488ed3233a04343fe931726823aec71a88070c19369e22492c8900f17842f18f031d3e142c224921a813739fc0fd8e090136201c215843123823a7a04dc5cd0a9a0dcc1b4823b04a238d472e85f90456026c2d88621242e4c82403ce7f03f638242e68daf010e201c3a6874b0e9e4674086879f03923bfc6d391af1d3e4a1471a85f9278e184c783867908d54f1e0d5928d08c23aec24084bd0aae2b22942c1b1035a17c43fa948ea35f17342fb93c71da5369e031805f1d3e3784488c80b1da5201e1fa808d1da63784031880b1d3d07ee12390270f0a4a444038ee703f63a7c03184310119201e12390270f0a4a4421e9369011a4e2c6bd80611df6529c1508e3483f7091c81387850f8a4a443c4936927be35ec9e58eba83f335040178057009651f47048d01048e07ec0fc8ed307ea37844038ee70122022421b80611d3e4e2471a4807805e0fd46f0880b250a3a7a1fac05f011107e66a082470e9a471c90681f9063616cc2e182cf1dce3bfc769854d06c213ac20186b7093619e48cf41fb8096340402b8e09048e51fc3a691c706363b9c22d8ed2801323341b08373051200241fa81fb12221524025804709ea153424e8049100e09c48d78485184e369c0d58adf06c20dbc09a8c152397068417b51af809639da488c1fb07ea33e20ffc0a7018907ee1b083730512233400483f5100e09c42a681a303fe126c67a84831432049448891af19da07ec61081c519e210cc67e90698cda))) (q (ReplayFast.packedGroup 6 0x30240998db2a713467413682690a9a06bc0d581b11bf2475c24c8e6f07ba0fc42c685c11d4e30246cf8133959202ec0994fdd84a21db4225854d035e06c4031805f1bf237448eb849917b6063c2354c6d8eda02c4225868718da018c030805f1c4a37449678e4d04a20242636c031011525ce7068e61279a36ca343c54d035e06ac0d88d3d19fa3adc74d8031086a0f7c031868718da09b470281ed23ae12642368e7b165225cc4bb80bb005a014c6d592ef0267467439d813307dd31b669e8cfd1d6e3a6c3438063086a00c42a681af035606c47ee8e0503da475c24c846d1cf62ca46108977005a014c1008dab18da04d4045923307dd3f763438063086a00c40d881ad048e4f7404692bd1dd61d342c3875703fe35dca4b810f054238c2343c063086a00c40d781b1035a120473d91d71c0a091c136808d257a1d3c2c3879b249e128c7cc8d76889702c434394d319fa112c69e81b1035e475c702826d048e0f8c0f7802d00aa36ac0178ecf271237741fa874d238e3f748cc444b81621db4a698eb719fa34f40d881af07c61a1c0f7802d005e181473d843b1aaa38140298dab27c2377422583030e814f8630293e11d9d112e02f812901161d2c3b4844a89c3017c045874d233a13841f75199834a39626aac43b23323552a6bc6691ded535673b843b1d65534e00491c1089e19cc77154d1a5260022a58c17903514a4e3398d108d0f4a4c3438009295b171c9e48cf8a527002434385c7252608ec9e48e2ca5271a1c00492931a4a0184a5894ad297602343a5810d01f2533e3338d44a95b52c49498d2500c206bc0d891d7295a369c6a294b9811a48f407c54b1a52634943b68d35035e06c421d8d2d23ae52b46d393df1a894a4e3438789252552b63438667001108b61168df4a92738a421d8e20a7bf018440180f8a5833afc21d8e82a5271a1c0048667006246cc030808d0e96043407c92d31dad46ce2fb92c11c5946668cc93dea04f38a47108ded090209b46104687881a1db40588373035e0d840d88d3d19fa3adc7188031047601848138eeb0d0e39ec8eb82831c0a09b44fa812529624af42c394968d0f018411d8031090210ec046874d0e96467408683f10b0e1fd410d86871aed409e030823b006206bc0d8829501f21e343c8879b25220ae4046826d087638148eb8e7a8edb02c494c94cd1a7a3bac67e8031252646cc8138e310476018407c878b0f22471c948808d085646dc6bb876d261601540298e7b1aaa3812813c3e3035e06c40f78605005a01540298e7b1c0a091c813878525221db4a498d768edb1db49b451b3a52602c4a668cfd1a7a4a647758373035e0d841b481b1295a46dc1548d77052e52e48d991d7050638141368b96a36702c4a668cfd25260dcc94c8369295a46dc15494b91a7a35dc7758dab1cf6533c8d98e30a99f0f74053805d006207a407c878b1d9e1cec21181291bb952e611d93bd1c6152b62248ecea52702c4a66929906e60da474d94b925254b761288e58a52702c4a668cfd25323bac69e81b1035a4b740f792931cf610c4a6294ad1aed4a4e69e8009035e06c41f085d123ae123c0168055299e3b3c22a9292a99f36ac702806300624f6477752dda53202c4a668eeb0bd233f40318d3d00620dcc0d78361036238c411d829504361e44948808d086239ec8eb82831c0a09b496e54cd8cea0022a60cd251c723894a628d5ea97f0a94a5354bb806200dc69654b9a9260aa2a5ac5e9249d52863dd821aa53319ac00451559d2e10c473b4da7806a00c46904d55848e409a61ec42b08624b2474d4c0980a60aaa060c10d0fea35da058c009018219ac058493388564b2418d843d086e369a18dccf1085e33b2058c00901821864058842b06e606bc1b0836f0a9206c449b83e10ba2475c141893319a2338467a826d0076092418d84330f0233c467c87590bfa071499b8cd5024a142c0ff884508fa16c420186450d4a1a52499c1b1035e02c449b91d7018210ac12a843f086e34d494c90571d260c6c0e287851ade4a4417840c1816206bc0d880c11266475c49bc937087a10fc739493799ea10e46764933818202c44998cd11a0a338467a826d04920c6c219878119e21e6c15c828f052a4ef4672493384aa10f421f84371ce63acc69a92991d7e415c749826d06361e043c2879b25220ae414a8e292712243e1fa8dd4818302c4215800906e60d84a5a8283297210f421b80c11a7234846968d31006a17442479155080646dc68c84eb1a2a352402e93d8818309541b0836f1bfe03047068ed71d0609b42e8848f22aa100c6d984eb1e160bfc485c2d9173103068db8255121e0304700890b1ae5243e6fa890b1acd03068db825506c20dbc2e893ed091e015420184eb05fe03046c78d55121709b418d948128ed03061b98369236e0aa40188255035603041368d5b014e017414b8abf017e30f4a5080bf026224cc49b873a818300c412a94bb0eae471ca5e8d5b014e017414b80c11216243c60481310e7552ee018874d0f320fd4a3b82b91aae4e24a554dff806209542a685430a924d4c7378ea31d2e09b418d85d1091e100c3c0878509d61e6c9488ea705720fd4374828f052a37447558dff1c4952e6a608008a96b02c400494c1036206bc8eb8009087a19dc74751b786e60da40d881ad021e46dc18054a18e9a) (q (ReplayFast.packedGroup 6 0xa0c058854d035e06c44c2849912621084215802d109652645cb826d1bea10e4702484b8a9a150c2a4884b238224ea4c2c1af03620f84025802c92630fe447d836906e60a8c3ca836112e60a0c058854d035e06ac2a1854903621264210802d126252644c28453127724ec7124985a93215342a185492382409c49dc23126a524c66cf8baa91f70da41b982a30f2a25cc1fc80b11a62349468a8d2104620a4c1f181af0362212c473802c90971534025849913ee02745d78bab09622eb23cac97307f20dcc1b487950546212c6928d151a4208c42518293175d212e1b483730f2a0a8c2a6884b06c225cc14183f90162002449d88fb09323e642408931130a09b4610809d013526166f68fbf1ab617c425180a705264cba498c1af036200b448e8c23130923ee1b48373054624ec0d781b1009600b449894ab0cce526447188fb184709b42518d5a926324c4a4e88e6927706bc0d8842d1f32012c0168c230cce52ac486893b04da3f127cccdf51ace388413684a3052630326cfc09d1b2f26f450080bf13e9308e1b0836f085610cca0f8e051d9e13ac276826d1dde36ac17f82d9122524e61b98369297d212e3ca884a91cb09b46fa484b86e625cc004854d07c212641fc83690546212c47294ab0cce526449c8e311c422f362f1843320a125ce1fc80b1001215341b981af06d206c40f691d70092126401684210f2a0a8c42588e52956199c49c8e311abe388421984a300d24cb249cc5f10526359c2168d77047a4142472c939127a12042518d669097349468a879d89460a4c49e4795a93e02c2210c3e3016234c4737848110c2045c1f18e2506e60da41518d6b052624e21fcc0b1035e06c42108e9307c60fe43b6c1ed009200b21fcc3f91c5234d4058837306c20da4141905704da08c408b82a31ade16361498b96884338a405881af0a9206c41fc84210b1a08f411882391d6e415c72881ed23ae01249e691f9005a39cc6d18ec309f2138c49f8293022e35ba2c6cd350b1a0022343c1af0362238c472802c8b1b17c403781b1035a043c6b780a7179a129c75f844b8cd23b2a210c37306d2045c15143f9a32a38a469a80b106e606bc1b0836903620a8c6b782931096212401680490506415c1368a0e818b0b545cc40b18eda02c42258687018a00243398eca826708ec2f8924e818b0fe44b9813301621db4225868700120314258858d0f2a1204698842109c11e5673784a10cce3a0a2c6c13307f225cc06284b10eda02c42258687001215340d785430a9206c48eb866709c2308c9a98ea3048e09b42c687950f39308e2a685430a9206c40d680630942128c70691cd048e09b4087808d051e49ea270c4e11a6125ce0d781b11b4e475ca5d40c587f2112c0628d31086a1db400480b10d0e25cc2f494ce92e7018c9dc40c581621db422586870266120406283f91cde10d400486671fb903161fc876d0162112c343800906e606bc1b081b123ae0a0c0d881af23ae15342a18549018a4d4c123826d1741031633981b1035e475c21a80c504da3862062c1b1035e475c611845b1742091c7004007885a00f425d932d0fb2001c3ab80c4826704cc1fcc44b01621db4a68868682670024058876d08961a1c2a681af0a8615240d88133086a10ec6988e6f23ae4d4c123826d07f216343ccc6671d4516360d881ad28ee0ae495f8d6a87f300c43cc879d0eae4a4481241338eda0024058844b0d0e06bc0d881331a62018c1fc82471a42475ca5d8d2d0cce4b94270c4a11a890fe603181af03620fe469091d7297634b4046874d0e9e46743cf83f11d4e161c6a2924f0843128c2108d1487f3018c0048035011a1d3c3cf8ea7299d04ce3b6813309c2091c1b0837303ea0a0c0d781b111c62e7c4728b9d07f24842270c0310eda02c42258687001215342a1854909c24d4c031897304a248ac2c64973a7ba3022270c1330eda02c422586870a9a06bc0d891d7093225cc0d881af23ae07b40d584e1173e2f6c56488f908d600b402982011b3e2efc09a853717d513860d881af23ae39bc018823b04a2389472692cf279a37442708d9e92e700c4031922b12e531b67418c6d1acd25ce031854d0eda06c40d791d7093204cc01880b108961a1c004897304a202343a7879b0a9a1db424c81b1035a28047cc812498db485c710497380c606c40d791d7006231b46cb89732712492420a873f1c414e2625084a30cce4bbe2a683730a860da42a481b1035a0a94a43497380c606c40d791d700624b3c3338fdd265a12844b984e11bc93f769dd8e829b2f018c9744c6d80c606c40d791d700623924636823b1c3a365c9774ea7894212ea6cbd19d0eae0fc40ff85871ac6105490b84a11cc131b60d881af23ae39240f681ab011a2e7c56488f90e9a00b48ce805304020fbc6cb8135177d04ce018876d001202c422586870b8e09a41368c6d0e9a1d2c3a7919d24261e7c099858d0cce06c40d791d728f2014c7ee84bb094239347378d9f041607247534fdd9d0625cc73081c904163c2a2c6c54d0a8615249a98df100c6163496784e51b861f9c70a458d80c6526c2c6413398da1d3413680310eda0024058844b0d0e09447ee938927ba04cc604c6671c1916366f692fb0be2525c6ad4133a7ba0f7c8ce8269006215340d781ab0362475c24c86671d060fc42c685c11e16) (ReplayFast.packedGroup 6 0x33d403d8ce5047a33442a6837306c20a24680849b04e224c62418b9e90c7026c01c8cd519a21a1c14789308d0f335467e807b19ca08f402d807d19e217c410d878d0f36218c68080110d0d24c60d6890b8236042a01cccd10136004401c8cf101063394149890b19fa08f49a0878d0f36218c68086878d0e0ae2485c03919e252b4485491d865208e41838ba691f74e4447d490b813600e4678808319ca0a4c1b480ed06e60a8c668801106c20a24680939104e223eea4d8b9691ef1294518486384e20ae20dac48f051100e60da82971a0a33441b98361035a00e41418ce104da218c5b7889196be03cc5d0486399a23384136836106e60a0c0768cf5024a128c50d403991ee06d414b8d05013601fc66e8cf907be334405380ed00b6224467e85e303323364094803911f633d409284a30866218c83148fb836a0a5c6828cf9081a334448588fa9123026c008837306c24e443338288836b22441b980ed06d206d41548cf9123a242e668809b00220dcc1b0836f27da11540cc92b30512340466c8d0904e24e0467082ff16de242a48eccd1036a0dcc07683690552224420688fb99da19ac3378d0119fa0c6c40d468784d21a1a448c09b11ee06d4110807f19ba33e41ef8cd1014e03b402d81ad19ea049425189e910c6295407b815b0eba1cec0cc803919b106d607681b519ea04943a141b5813623dc03f8cdd19f20f7c66880a700b6066466c8129007206d439d875d01ee129c68286711a2106d60d581b5112123de67c840d01da026c0c780848e87128c518468784da50c467040b18066065c68c409d8be2204204dc0090162026c1fc809c889739dc767842f1d2d0fe62e8804b08b24f1a04ec3f9013a026c058837306c2112c0f681ef0506526447188e50d0e09b4a4a81ef1a4a0da4a368d150526239a343c1ab110e169c0f68d21017e23dc41f84c323721a1c478444b8e860d841b980b108960124141809b11f6011c0d18123123a346413689f4923b152402384f5009224741368d38923b0d840d5836f17462af409a91cb173123ee02481a31c011d0e058844b00920fe41298249034237c2225c3f9013602c40d781b1005a112c12987430146118c0d08e548e87026c09180b08d0f10bc6fc444b813602c4091884287f302c4225898507f1112e04e8d3d06e60d840f6801703de0a0c702949904da1a1a1fcc3f92532026a1fcc09d013602c400483f9292a0274775837306d20aa46bb8297013a3bac69e809b01620dcc1b08c0b277a08ac6bb8e9b2616129c02482831c0a09b460643f99dd639ec1b981af06d215240d88e31054a0a541fc94990472174c024820f1cb200b48fc82e91dde13e46d584e3127d0fe609189f6813b533404dc09d0136112c004422d8bc64cfa04ec0b107f207bc4c2822d123a027421984391cdd027648e822d07f2026c2ff822b051e027432380b103de261410987431cde31b42f18069014e128c9974743836206bc1fc81ef0e8600b404e854d0162261424c848110c202844bb4743923a08b400483f90a9a02c40f789850932026c3339217013a0dcc1b08049050623ec24093170f861f1c3cf8743097652f46ad84a31bf124761fc80b103de026c2ff81af03620f8c016809f237123ee02481ab11ca3e646cf8b9c845b0024058809b0cce068c767409d8136002404e86671a7902761fc809b242e345405881ef130a34b40d781b108720274024802d07c634c4251897d0142219a04ec1ef130a34b421c8d15035e06c46908249013a00b41f18d31094623f204ecd21049202740d38d38813b011c68c8d2106c20dbc69482f705a62ef404e89f8813724ec05883f903de06bc0d888fb013634d475b822d07c64ef4016828f0092415c12487398e7252f2116c93b01363adc75f80b107f207bc4c28e731a6a06c40d68e93085e53144988d6e813702c41fc837306d206c40d6809b00924c2c49a409b81620fe449d88fb0a9a07bc4c2849900120dcc1b08283123a00bc02389730c0a4ef41478c23045a026c04e91b8845b39ec6fa8f99045a5204a5e4c239a7a34b421c8c2292e7153424c8973184a2e847cc84811a42092469e4f999cf609246fa497389c22494240809b013a308421684391d35249673784a11d0524760d781b1005a24742ce85ab0c8a248434184b30e5a249247dc2691f3225cc47d4f99809251e24b9c1ef130a23944b984391d4f34f41368e0492e707bc4c288e5035e150c2a481b112e610841f18605005a00bc0238c2304da381470685df20a2094c6f8875309ca46ac8dc84510a41308e0d58d211a7a351468c85c50492177c9a38fb30ff234e48e3845103fa04d45634973930a23940d781b1081a25cc6908d3d1a8a13842e2824911fa2f743b3802d00d202748ca8d1492e709b42408e051c1a40d4753493b81620fe41b98369036206b42fc893584560aa4498c117020d23ee69a826d20ad23964728d2c91271284003c481000d0fe61fc919507f2045c05844218a9a150c2a48d3104da4d4a1fcc36106e625cc14183f90162002447d84212956199ca4c879504da212ca5e87850f8a224c98b94a49127012c343484b9aee0a4c71847959bda0a4c6ad442191f60da41b982a30f2a0d844b98283016206ac21085a7121a224c13680bf1bf224d496d921088430fe447d836906e60a8c3ca836112e6))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc24b83e324ae3a7c03785f10f3a044468080370476525a3cec0bd1a8206c402781af16ce07b401683e31d3e057c71a837306d235ec151879c96cf2d9c6298de096cf2d9c74f82c102be38d41b9836902b240d46bd84a305462e8c91c503580e234040af8e3516ce3a7c2f8805b058202f46a081ad047602443a5810d04360a3c6aac1130215314e5b38e9f0582057c71a807900e635ec680823b26f12e8e1b9836901da128c14980850546025c6284b678102378403e8d7b00ee340402d82c102be38d41b98369035a0a8c149823b16c22eac20e8bb102c2458a160c2c11a0210d421f8e9f235e3b9a3b6c5cd27910b06160842b017a3504027836106de01dc74f8433085a3b9c73f8ed30b9a1d94959820f0b23069c17d42c1817a350402781ed035e06c48eb85910059057e0d781b102be0b0468080750eda475c2c8c3e31cfe10b474f42c182be06bc0d8843508763a7c73f808323ad057e0af807b00ea020c6bd85910bf22d9c1608ed296cf35ec6808e9f1cfe00dc9d98efb0cda3c1a550c037279a0bac6d78eff25d207222c8cd011dce095474f8ee70bc6340425184af17ba493c2388033033236ba0dec2570121057e05e8d41009e07b40d781b1005a0f8c74f815f1af6128c4be81b1035e07b405e8d41009e00b42a683e3095e3a7c6bd84a323ae125c92b88fd023a34041288e5d09ca06f42c892cf08d916461f18e9f0a8615242938de109fe266a0afc0bd1a8206c402784af0a9a06bc8eb84970226495a05ec0b90b2235ec6298d551746340411d8ba31a0216446bd84af017200240188061011a1d2c909810d0e9a07a42a680b9093606ac0d6807d00f23a7c6f083df0be24b4420b816102be2d9c55080bd0e75355671a807b0135314e5d18d01017240d2606c0311aa92e8e2c88d7b017201c4004476d835e06c43b64591817216446808ba309463a7c03b800897472e8c71a80ed095e153405c849b06e60d840d5836905120a8c1498af518a602fc6064ba38b22340405c80750011164607684af0a9a02e424d837306c206ac043859101360a24092808317463a7a831d2cf0bf2150c2a4808309ca46e48d5844f0a41164671a823b0172164481ac4af0a9a126c21a843f08763a7c7738e7f0b964f0400880088b23029c02e8e350b2237840189369204b1d2c149815a92230ba427b45919c6a00c402e902512224da43a6874b233a484c97d8e9f206a043410e83030b2140d62c385e50bde3b9c781905b088a4d3c73f4911886a10fc74f89111dcd16463a5921300ba06bc0d692fb1d3e02040c1851b0016024c2c85027853217ac2529286a04b38d411f8591831a39720adc1e90eb6043410d821701ea16440ad87349f7f14e4297927c9747128c5d1490b80fa529a47bc5b50486183241ec937233639ca270c8f7107a0dcc1b481ad013601ec152890b11ee026c038803900fa13840d28c3089c306b447b837306d220f404d807b054a01f408580710072016c0d58fbf03c20694048874b021a3f742708acb0aae2fda7eecebf01f238a2270c4e100623b5c9ee8fc5a7be38927dfc8411f3319cc7224ef7847638a42508e249c8b08ec7224e1d82c21b346f44df1847638e26cfd20319a345cc1e648f791ee026c02d8011107a19d40d581ad1b3e07942bf84c9098a068497f8cd10071367e47b809b00b6004441e86750246131c2668039034a4bfc668d4bb1d9e0dcc1b482a90a9a150c2a48dbf01164a4466887fd239a359c12a8fb299a336fc0d68d9f19a2308c4204dbf887a39da6cfcbdd175603cc5b24cd1a2aa3b5c12a8297175531b65cf8c25894a128c7514c2381064ef2605c4e50a412e8e4e68a1b017e29e25cfc54d0a8615246b791cd094235aa47bc83d0a860dcc0d5836901360aa447b807520be049438f8985173e2e8c51589c1056a283c31f8561145d2e8e2a685430a9206b415989e314da03cc32691cc973f28c41598a6291ef0dcc41e83690552026c0d08039024a23dc4c24b6f835606b40f248f7847652ac6af8e3911ee38a241ec83d034a19a433581ab0a8606b42c281e512e7026c04a8124907b026c33486670cd6150c038807d00f600e442081a50b0a11c46188bd3107a27fa420c23b04aa38c241ec6670cd6026c04a81a50072049403e810108e230c45d58be30aaa2f9431e82b1173902ee4b986690136016c1b081ab06d206b40f283c907b20d440cb81a113f200e46a881ab137a210441e803101121d343a7879b16de280431f89f501761cec0988dbe96df02fc15e49738cd2150c2c281a312e526160d689d90a9a0dcc2a183690a920aa450189f701e635bc8e694ab0942020c6b549738136150c33485850cce004429c853513fe507c49b8ef6927f0d841b4893f13fa0d441ec493f835606b41e481e48d0f0d841b982890136020c03e805b0cd61a1ca55803128f524eea648d3c926b094470e48fb886a4f72343c09b00b634944318d448073026c008837306c2334401c8cd500f61a1c49a82891a0209c48348ce506e60da468282a5052a23ea49ad2930d0d218e14a927901f11a1e04d803919aa01f4678807b19ca17c403c8cdd19a2016c00f8cfd047a1a1c14a8d0510c633d421987ed20a2343467685fb126a18643f78d090b6e4ec43fb810d24264b4420b830309fa4aac6884935813600e466a8cfd10c6) (q (ReplayFast.packedGroup 6 0x38141ef80630ba6201c04d8d3d0042004401880a7247e083c10682e905d609a46d586950252417c14780f70eba1d7c3ab873b0f9a1d3c0ff85930f6a022c23e8e7b08564722114c25525b903be3338b67100e1db401c893501de094473040ef8eda2d9c4038039126a026c317808318b608a4077807b18b2129c5ba4c5b84a23932077c5f50b8e03ba62cc2511ac52dd62f4876d16ce201c01c893516ea00c404d805b27712dd61288d28926b08a42fa89350b8e2d9c403809b0022083c02d876d0072150c1b485490cce29443398aa11be219d4270842b0e3a0d2c370841d0a3e3bdc9e8823b1a4a38a4712932d1c4108a611489358eda2d9c4038039013601fc0c6862e845319cc5b3876d100e00e411485f91c8918be11d893484532d9c403809b00224e442e3820f00421db401c836906de18bc1968f9906e60da403d82290cce0aa2317c1ed0b8e0dbc2a482eb0d2a18ba403c04f100d2d9e3b69293048e19cc70c4aa186e60da482f940f09c9201e2e9827f04191db60d182c10342395440380750eda01d409cc1ab0362026c09c9256900f08e4716476d823a026a178c11d012a026a160c011008a026a0fdc49324ad07e614c84a726ce2dd20adc4e318b104e631f80e0817b13fc62d4009801202f475d81391dce11847694139817a3aec0048139100e340209cc009017a3aec09c93211d3d04e612a80090272018c73f8037085602349fe874c827302f475d800908aa3b4a004c0bd1d760024008815b1cfe07e41608e3503f635ec03e807100f23a7c6808de1086e3b9c76980a90b961d949598d41266236bc77f82f10062137c0948e09046a170c16c813885e302a41b9836105124e020fdc1fb01da0b0471a815b1cfe002400880bd1d760dcc1b08369054608ec14989f702420a249c0947d172d0b060fc815b1cfe002404180751d3e340421b8ee71da6172c2fc93d083f3056c73f8009002202f475d837306c207e4160812105122e749c0947c858327fc0fcc1fb04aa3b9c0ad8e7f0012004405e8ebb01520dcc1b08289048e4e44704415b8012016c00882c102b601d468081f904aa091c1288ee71c1239742e68aa1041d07e6004815b00ea340401b807b1af6020c74f82c100b602f475d808d0e96484c96f8efb03f2178ca4541f98012056c0418e9f00f635ec16080751a0200dc02d808d0e96484c96f8efb25221ff405e8ebb0cde4cfc773415b8582002402d8e3503f2340401b823b02b63a7c2f882f11c6a340474f8ed30476016c0d2933b1cb9056e71a81f91a0208ec01b82c10012016c05e8ebb06e60da403e80811af60a8c6f08293011a28b43a5812102b6029c6a042f19bc201e46bd92810fe90b060fc8d01087a10c401b8ee71d3e3b4c3b68e090b8a0024010801120d238d470482350102378403e8d7b00b60dcc1b0828505260b046a080a72756056c3be42c18012004405e8ebb035606c409080e0842f08ec149830705e248f410b4009801202f475d812105823b9c05e8ebb206a39fc2dc8f031d3e4b2477d8b67005e01140278d011c1210f4127906307e211f47835063817a3aec81a8e7f233a1fe47d94b6785823b9c05e8ebb1e063a7c9648efb0bbe0f8c81a8e7f0b7206bc0d581b126160384834802d060209a471a81ed1af638240338299008608dc5b3503580a2124492b4f0385823b9c05e8ebb1e0e124473f842f017a3aec78384911cfe11f41608ee703f616e412a80371e060fc2783c37306c206ac0d880e301ce013c1424f03806e018c98142c1801202f475d82c123863a7c09091951af6129c3378efa8f6b10c420a479d809a0382160c0bd1d760b0468091c31d3e026c0548e7f0862048453842c18012057e08f8045014502f6257879d017a35040af837306c20a1408e82c08f3b1e746bd8d0100ba057c7048035048e1ed404690630e9a1d2c72e91c72426003477f90351d3e128c92792df082617b477d84fd1e064ddc783503582be38246808035048e1e746bd805d0f6a02343a5810d017a35041b9903500a20f841b490691c6a0a8c9a082931756111477347b58f3a35ec02e815f1c1200d405e8d41206a01442158435087e3a7c7738ed30b961ed49988daf09d64f6477f5063836202f46a0903500a206ac1b9815f06c20a14074847d1c12091c3ce8d7b00ba00d41f08369011a1d2c3a7810d0f3e418c74f84bd20d238d4151934105263b9c222855715e141a60d781b103de020c016506382be382401a82470f3a35ec02e808d0e96484c2519309249e4b7c2098e350bda3bec27e8f031e0e0c7c95550358f3a35ec0af8e09017a3504257854d06e60d840d581b11cfe125c02190351d3e128c216828501d2418c0088d0120d2091c0998e5d249e38d42f684e51e0541a63ce8d7b1cfe40d474f842d00d2057c70485c5095e153424b80bd1a8206ac0d8824b0576314c6d78269009a03a281ac15f1c1239fc2e284af0a9a125c3ce8d7b017a35040d581b120c6340421d805d206a314c13480e9009a36bc15d8e5d034a3b4a831c37306c206ac0d88045050a03a281ac15f1c1208d4127824b1c6a3b9c8318e5c98a717140218ba3a46a48325b3d4a124191e760af80bd1a8212bc1b98361050a044c160c54d035606c407380e100a2125a0afc0bd1a8212bc2a681af036207b4027815f1c6a0b045b391d7005a) (ReplayFast.packedGroup 6 0x6c49a982291cdd1cd60d581b11d0608a47064687835606c46b382291ab5132e08a91948453125407fc27f01d103be0308011005e525a058c0b100c20dcc1b482a5014e022c07780ff002200bc04693ef25dd03fe0778061011600240d581b101fe124c0fd80e9022a09fc6bf8e0d006a06f69f7808c81ff03bc751808b0a9a150c2a481ad1d7e4de46aa91cc81df1794030808b001206ac0d8829501f22134431878d0f2216242dc8269254e4a44328808d005e03a42498495124a39ca058c0a701160024712935b100e37b2053c08b0012026c008805b0452029c03d80b101fe03bc6928e251c7200c49ee808d1c524a443fe876d27da38b2077c08b0136029c03d80b1001208a407f81bd00f2016c2f284cb297600c40198d311a3a03bc6a28d19298e3f042db8d290ec23522265c09b00b6022c046874b021a4d3414a809b00b6179403c8de51dae3f04204c1a51cc106f604d805b1a7a38c47758031297103fe04d8011099606f407f8e9a837b10dc34340b18012186404d80a700f201ec114805b002219ac33481bd0e6a3abc058828f02021d7c045809b00b608a4053807b00f23abc2cd881f1a7a349407785e3269a1a340868d490fee102240fc09b0452016c043808b0a9a06ac018808d0e9e1e6c40f88e9093211b453789c9017e0ae2474c08b13fe08a40438471013600440458009041e083431f82e70a6624fa40fc08b001206ac9208d97137a18ec3abc56314151cd604d8229003e0084043808b001206aca3a85b10ba2174c31c846d099624ec5638b9d017e2f6a0dec0090cd6022c2fd81bd1d3634c47128dd11d263aac018843f250249fa0dec08b001203bc01881bd01fe38c46ee87ed1de506f62ee843726b602343a5929124261ff4306933f0b6e06f46e38dd5240e37a20dec5dd0fce38547208edf1d163c5c7e084eb1cd20baca3040ef9a7a34746928d4d086e1fb2058c0090cd2026c053807900f608a402d8eaf01de00c469e8d1d1a4a10dc2f18fc1016234a2077c09b00b608a4053807b00f200243348eaf002203bc07f8e311bba17c47e080f5a3323b3a077c5a3001219a430c809b00b6022c2a18369086e178c04692910ffa1994306871b0b6e1a3478d40a78452026c02d808b001203bc07a8e9b1ad634c4053868726d21d2c3ad81bd01ee0a5c39a8ea2837b026c00881bd0e6b00243348eae8d0f10fc3438e92837b34c46b580091d46309474981bd0d0f10ac21e862f1cdd06f6004808b26d24a443fe8fb31cde4fb474b40f5801203bc114809b00b6004404580f5086e178c39a81bd00620234927874b2522484c3fe881f1ae61a1c5cf8d7f27da5232343c05b00fe355c3f38d870bc600242e980210116191c30c8687247e1d5c9d8481f813601fc00484a3094e1a1c6ea866b1bc91a1e2f1805b082e13f4004801f0fce1a1c474881f0cd63b5a474c213296600247398ebf1d8e18643f78ec30dde394418f92ab1d95207e008800927da19ac74146878bc6022c99f41bd8bc610dc04580091a2a06f43a6874b233a484c20a84a31a7234d49f694bb02c634b20dec687037a34a239ac4370136016c04580090e6a00c468a8d25103e4de46a2866b1a691cd604d843700b6022c004854d0a861524046874b021a1cd46af80f9239a19a46c54735886e026c02d808b011a1d2c08685e3011610dc92784a300124d04a60866b1c51108623e815d8b720fc207ac0091aee34f404d801101fe5314a6b8eea81df08a404d805b011600241b98369035a49046d384cb011a1d343a591c7242610841ef80ef051e0a8c110807f01ea381469e8d771bba079c95e826d014e1cec2c38b5f02ba105a07ac3df0136016c0458da7011a1d2c3ad92130bc6105c5b38d5b1a42370c05380f502ba0584474873496cf022c9ad44219d3610843de8df891234dc477744cb81360044265875f886e03fe07f84351d6d132e2158e9b1a6210fc21e8e930cd637fa077d2410452026c0088087011600240d6875f01de03fc2108d6b11222e5a07fc43708623b3c9f68e7a81df022c1148da701de15342a180870ebe026c02d8549011a1d2c90984cb01fe24d49a944cb93ee2eac26584c31766154c5d640ffa482026c02d81ad127603fc13688911aed24d66ad92df1c192396253924e81df021c07747b58cd600223afc09b01161d7c00442298136021c045800900fa08a43afc125017702ec4c242298136020c114836900fa0dcc151805b0022022c004866b10821d7c7188ded1a4a1ed47104841888252123afc09b00b61d7c7758e0d1a8a3a0c3dac43d01fd1d7e6d392410136016c07c8791252202343af8299172e239421e8ea68edb38c471c8fb31c411d7e6bb843d1acd1d766b78dd51a6a38a43438031014e40923abc5b70d1a360a343c08d26d202c2114c09b002200242e9820d04d20da403e837301060a8c043808b045252ac4fb8687024918be24791c88453026c03e80ef811600243358125017502f671482931add022e00480ef0c5e21043ab88070136020c077862f0eae201c04d8229108201ec03f83730a860da42a482551d3637746bb875d01162a841548eeb0a4e3bcc14b80bc8ebb3a6c25384a31dd619ac75b475784aa091c702462f81de1db401c8cfd100e0924670408b8c3203bc1b78549108217fc11491eb04aa091c74d8d771bba))) (q (ReplayFast.packedGroup 6 0x1f40b18d77011a38143a6874b04fe467408680e9264a11f439f40f587c602c405381af036203d4702821183da013c01640f5814e06f40588e31011601840618e7b0b8a058c02680f51b5506f605880a7018639ec0de83e320d2013c70285c5009a36ac04580f5857603d20dec0c31cf600dc0458009035606c474d8063037a381413f804f01d2038423e8493011a3adc3a6919d07e2044c2c38d770946493a0dec063018639ec0b1804d1b56171403180370116002404682bb0e9a1d2c72c919d238e484c1f981c903fa137c7778ecf059e173c35c868d1de61f9c0c98ddc82c7030c73d85c5006e022c0d581b1011a314c3a68269233a0f2c07440c3811600240d781ab03620f842e88051092a4b1420580e924ae09a413f8e05006a030c71881ef20d200b474d805b00f601fc0468d771bba1d343a591c72426483496f87e70b863bac77994b31121030e01a808700c202343a6874b238e043490685870b861fd410d8eef1aee0a3c2758115121611c2058c0a7010e00240d581b1016208440de802f006e00d43b0816301d21db413f80c2837b084405880a700120aac0de84cb0f6a00241f1906900a219ac73944cb814e02c415583e30116132c8348051009e1d7a265c0a70162084415581bd011600240d781b10996475c3b690571d7e38a42dd877e899738843728061099602323b6c5d12619132ea55876c837b0024045801100b6020c03e81bd1082023471093ef1acd0aae10880b1014e022c00481ab03620fa426582ab0022016c03e81bd092619ac074826904fe023462987950ed906f60de8e288557132c108800905561ed63358e2900c2022c2f287b5292e06f60de8d6e8557132c2dc83e90422029c04586e529560aac02e808d0edb1d2c948810d0ffa4d343b642ab9abe0aac3bfc06110991b9604380ed232a0aac08a85df1c52018441e44cb814e02c41f19069009a0844045800923a6132c6d18fb30cd636ca265c08b01620f8c83480a7009e474c0f783e901221d348ce880c855715342a18549239a132c75f42118162029c04582ab04220044028804d009e1dfc3728c290ebe16e48e98fb3267e38346d985e105763c3c73093bf1f6607247859049286d1d7e6fa85bb1d06177c91646e580a2013c02683e3011600243728df51b36359c2dd805d011a1d3494891c70ffa07f430682d90bc2177c7438e8b11e63a0a372c051009e013400b808b277e022c3af808b23a6471c2dc83f309be022c004933f0bc220346c78dbb03fa0b3c3508db70b9e1b92406c08b267e17847d991c70b720fcc26f860507c600240e4893b03fa0b3c474808b00120d8476d9437101a3b7a49dce0d1c2a3844479c6190d1a173c91f48e9a38e137c2dc860507c6022c004836103fa0aec16781a51cc23994734880d8c321adc3ff91fa8f0b044c0d692528eff022c04880a70422013c0268051002e0aac058808b25221ff43bf878525221ff43a6919d07c6022c0048e210eda364c30c85fd03924cfc71e85e10b9e390434685b08f0b022c94887fd1ffd1dfe6fa8ded0e6b16e42f2860c84230aac05883e3014e022c00481af036241a4108847d092a1cd43bf808d0e9a1d2c8ce810d241637d471081ed101a00b403e86868eff06bc0d8805b00c200b40f68dec8e6b029c155821101620f8c834808b0efe023402e873501191dfe004849508fa022c3a69291233a1ff49058fff1c411cd60d781b100b601840168d5f022620fa108c0b107c641a415580a7011606ac0d880e924ae09a410887bd0f0a4a44046806100ba044c6af4211801206c40d580e904fe0f8c834808b1bda01842f2808d0e964a4408687fd101a4d3499f8210855702c40538009035606c40178037006a058c24a92c501d2110c13f8e0084231a1c147890a82c7201c6fa40b1814e021c04580090162058c0178037006a00cc39a84af0efe12544798d9b0ba609fc10882ab05d23a1c3778e488eff06ac0d880e904fe37d46c785d1258a102c27684708e6b021c00481ab03621d84074827f018637d49f68e0082c7058c39a808b00121dfc031808d0e9a4674474847d02ba1d82474c08b00c602343a691c7001206ac0d880e904d209fc3de866b20ad1dfe0458009035606c4749849303f604540748d6b04d209fc02e8df9011a1dfc3de41638e6a022c0b1874d011a016c031805d11d2044c6b54163a33a471c49f8163127524fe2578087011600242a681ab0a8615240d885d1092a4b1420580e908e213ac134827f0f7a4d4c70880630bc6408249dc08b001206ac0d888f31cde07d413f85e301c2493c08984a30d0d23a60d881ad00c6018402e8e251ad60a840824735809e014404587350ebf1d340484735811623cc8ce816284531ef490a84148163029c04580b103de1d7c39a8ea30bbe08a440fd1d31f6508a60458009035e06c473783e100a200b4114805b26211cd60458009035606c403185e3249e02343a69291233a471c3fe881f11d2058c7418735092a1ef4492c26901d123a602881631d05207e0458009094e12847d9935b103e014402788f2903f1d840d581b10d0e038c074811504fe415a3b0c493092a39ca3afc1ef011600240d781ab036200040178003006e00d401987350452530c343807b005a0f844798d9b04fe0aac0748e87092616dc3b38e72845315340d585430a92) (q (ReplayFast.packedGroup 6 0x6bc0d880870112029c060842b018603fc0f786670cea02c41f092c5005a01ec0fd40ff801202243338009014e030406180890576132c10b829501fd132e7128431086a38849f68e28857745542658c3081ff002405380c10186085c1b98369054a10ac0448087011603fc05892c50eca026c02d82ab024a01e42c3879125220aec01880331a31161e07c8fdd086a389215dc90f086a0fd46e842ab835a042c5188c6d173e129c74940ff8182030c0048089014e132c10b808b01fe0aac2188fc485574f7c71042179d4610c421a8e831d7e4fb476b40c38112021c04580090186026c03e86670b0e07ee09289848187030421580890186016c8e040c3818604c603e878481870024044866707c6029c83480c108560024962808902624f9c061413181160024001803701fe38847398d67204e3a0a061c3e3014e41a4a55836906e60a8c060842b00124b141b780c3292653549608c11066604c421d8d671b9a3a2c2528133861a310a098cd6f1baa085c0d28e508187002405380c28183002404486750262029c0458009035a04cc0fd82bb100e37e401a80c11d46170c73782ab00b601741e58d6a8b8707bc0458009035e06ac0d883e1092a00b4074805b00f609a40468d6b0e9e0a5c9d642bb8266002440381fb0262389403080090112022c6fc8035011a1d2c08685c2855700d4046874d233a06ac0d88c5305564f8a0fdc13305761e141f180a720d207ec030805d1abd07ee1f180a720d206c40d782bb005a07b4099808900124c04045866703f50aee099808900124c041f180a720d2022c02d807d0cce201c0fdc2bb03f639cc7ee803725010aee0d581b11c1a3a0c01a8c53011a09a43a680e9233a4f920fdc1ab036207ec13480e908fa0aec07c878d0f221e7c94884bb011a129401b8d66857737b4710803526064f8a0fdc8631bda314c710413383f6022c0538131013604cc02d80090112021c6988031011a1d2c08682bb00f638942e1c0f90f310aee1b983691ad604943338ea318da0aa494a41fb81360224043807d024a026c04580090cce2612099c05b00423a4c69a9069010201f40188e291baa1d746b782171ca104c60448133026200c400486731aa104ce0048089014e04c407f8035006e000c09990571bea125492b81130d0e128c8358c088267201c00440ff806a00dc0d581b1099652ec6fa849301fd04c603180a70112022c00481ab036204cc06081310996124c0fd811501d209a413f808d0e96484c49a8c531ace4b7c7414131818204cc031840d014e022c0048131100e170c046874b242624d415d8b9f18da4b7c75f42bb80c6022c046874d233a00240d581b1249e0aec2f4826901d211f424a93e31d05170e0d6807b079504c61b98369035a0a946aa86e5081a493c5cf8c6d026238a2204c021249504ce00480890cce170c0458009011204cc20485e90ce63c4a204c54d0a8615249278409239a128c75f84611dad102625084a71ade11846b9413380c602343a5810d013601ec0998409094203e471484611c591026031808d0e96026c03d86e500f2043471c8ed708123792372c5e90be238e22e1c063011602343a5810d0136022404380090cce161c2e1807b00f23f740b1810d1c723b5c6f285f108134e9c20445c3824a27fa2c3c0090cea0222099c133249e17a471c44cb88ae5212155c47d1249029e008808906e60da405385f901820aac07a41bda46a06f21e5c11324a50aee3a6874b238e484c20a85870bd2483470642ab80221e1404d4163894252d2060c0890cce0022053c0c1014e0024044808b0cce004404d80511c423894218802f1c7224e42f488e51abd030605380090112022c06086750cce084c0178011127204c46b58d6f250635fa098c061042602343a5810d242603e47ee92fb1d450306008809b00a219d4058c0b1086210ec74940b19cde10d473940a78022026c0448009014e19d49698061009a0144017800901165354058808d0e96043407c86671b6502c602894d500c2022c00484290e96043407c86671dad029e04480110136013c05380b101820144045813102c639dc7008e550b8a0aea0dec5c52751058e2a480110012150c0b141318112029c05885f70261058e9678667154214848d441318022026c027804d1b1e01446cd85c5005e02240458009035602443a6919d238e4f8c906847d04d2199c073801101360dcc1b4811301eb0aa411540ef80224702060c01125a502c604480112365029e00887890113021c045800906e606ac1b480a7016210ac96280c1086e10fc21e89371b7e1d8473780ef002200bc026804f1266366c6fa8e83236e0aa42dd8d6700ba0a5c55f808927be1d343a58e21238e1da4302921b234e07f43c384fd060604c40b38dcc81df0f8c0458009035606c483481fb01d2388408a826904fe17946b38df50fea00d43dd87bc818302c4053800908564b140458e7b08763adc06080c3824207ea060cecf08763adc2188e9b006e10ac1b983690022013461e8dab1dd646dc6bb82a900ba02249ef874b1c621da4302921b234e1e1c27e8303261e3772058c0a7011602c40618e7b006e06f471880f51d36058c2f88061011a03bc060874a82c702c40de8e3100c2029c0048163100e381207ac0b1037a38c403080a7018639ec01b808b001206ac0d880f50022) (ReplayFast.packedGroup 6 0x342631d919e9a0b1c845ad4d0180a213d2487c90f105904ee0bb841d0a4504de09d8005026d33f68b881be99eb0fe488f81be99e3151424e4ced84b60f1432f821b1542180c8c94ce98cbe03aa3bbd4330eee07020b7c145108105a60b7816899cb01c40514c1b8a5a134c60d4ce1835e0b148bc414f829e515a636c34918d93376260934885eb0fdc17a4cd980fe08aa66ac6b305f531b619f8bd098b70fdc24f4c5985fa1a1c27d4c53a2e6070261ec4e3268d30c61b6835f06e603ea614c36d06be0be2612c13f005930461638c0985f20bec029820c976f157c2b18b3a973f0b140164b75a6fa11b25b3c3f7112213ca059c0b301561262492c80705fd1b5e36b892495430a944b982a88da30f1437b86d70da203ee8c680fb06f1261603e846e92f701ec272497380f64bc249fc203050d24ee028840a8d231a442d8493987ee125a100c201050d24de2b783c70e3d24d60a981b89267198c2d849258da216c2487c7490799242e29b944491ef0ea40e048f3873a037c14448e984be1882472c161037d20f61fb8537107922462a2849690970e5c0a9884181be06e241ec14d09f5204e1619000901b096c142480b8cb219742d847f5885a4cb205ec43301791f9e2f288f68ecf10cc3b347bb8bc64ec23dac43920a10c5e2ea83168f330f04a1a479589a643a21fac03307e91e361cc94048f1309249c54785886a4eea39ec24f26b507ae0f5873c8edb0ebc9b7413180ee04c23b0c04327c509ee037827a8417175c10541c98082072230ac50f0c291d7e2e6820e8ebb08f49a0475187c6304239fc06d0fcd1bfe25385e9052e1d42372d14f0dd21bb4865468780ae4e022e1c45f206d161e041921a8a0b015c93744cb8dea123c243923b233d124e1da877122de0fe40df86bf02b21482225d1c9258a0a0a0a8c15103710fe61da870c86af159c1e0871a863713142c24317a8b2100a18acd3b1a72153a178c505037d0b062b783c70e350aee15282a901565002155c39727860be213fc63f051108a6321919e84370f1432f8718842f0f1c9a842118916153a0fdc113253504e618b8357062904ce030934c826311340af40ff8ba609f410640f580ea180c9b540ef835e06c410840c18a161b8205ec06f0ecd029e00891b88113418410d4039811200e40538cf881773a5c73b842d1d65029e1788009058204e404c808b0072029c04d836900ea0dcc03882a313ee02ec03b8009109627fc22583f9017a10cc74b40bb814e022c0048667013601c41b4807506e60a8ca5589f6814f0b0405d40978316148201cc1a30012022404580a70856025c2218ced089e33f42dc83e3018241a40178039009a33640278ce101ea342422480ef1a0a177c7d993470ff2137c8e381fd059e1adc37f868281df0224a5b80088183110c676844f19fa10ac67285e524524cfc66a87f700fa043406085fd121646ac147850d043601ac66e40c180fa24e2053c089014e00e408980890012025c05380c119fa03fc67a880b19ba0f8c1b9836906de33543338d050552129414b91c11822020c686833302663392060c089014e00e400492c50262048449b40a78262022401c8009258a025c0608cfd014e24da060c03901de0302098c0890072025c00481fb19fa04c40778cd50072029c67a83e306e60da48348ce505460a4c3338d05094a31420fdc089001200e49628ced012e0f8c04581fb20d2085c6728113245233520fdc5b9002207ec3fc8fb30c1a34142f093370a16343210bc089007202ee0608008814f0d840d58369035a029a04bc08900120d840d58369035a068c01c8097014f15fc09081a51026079204bc1a30112025c053800900724b1418d8ced0b7233c42f1808b19ea4ec43fc87f7242602ec0fdd1c7009a013c66c8ce12412069467440bb811200e400481fb00b6105425180ba83f707ec251878519a907ee0d781b112f625f401640a7814e02240d18cfc81ff048401c40f583920b649c640978856029c044800901ea025c01c8cf119fa339403780ff099a40d43358ced26ae341207fc0f50112025c67280a719e200e4215808b001211b467a805126f202ee060811319a9025e23180ff0116002404d809700e202ea07fc0ff001103d600480f500ea026c07fc045023a030207ac42b014e02240458009035600e46788cfd0bc603d426690350926030467680e7009e4cfc1348ce10ff2471c06140f599fa33c42f181ef0856022c00481af035606c42368cf507c217440288495005a102c074805b00f613b4134827f19aa336467084a3007e08a2053c0890012029c23392928187010c2e2920c814f0224045800906e6150c1b4836f0a9219cc333871d014e17e42fa82a50186026c01c807100e6149c19994ab035a2d845db8bb11c3a2e9a061c0a70bf2002433386750112022c96280c2814f002433386730cea022404580a701364b1406180f50182011468840c38346030a07acd1101360dcc1b4811101e9029e00486670cea0224045837306d2004405392c5018203fc03a807b19e233d46828ced19aa0aa4636842d052e314207fc11d018733c467a8d0519da33942169282818306ac0d880e1016318fc07140a78012199c1b4854d0cea02241b9803900e201d4151931b093252ac05880a7145902c60388972814f28bc1558a3109623afa044c08b0012)))) (q (q (ReplayFast.packedGroup 6 0x3dca936cf4704aa431292bd1cb0cfd49562e485cd05f141268248a60a497172c9984c9f8aaa154464f5241a2d2509291dd00b219a0c348415239944a28ec1588a6c966f155c2a98551166d26262a98551131148d61eb87329e930e6ca31870889bb13743474d879b0e3d2411e82531e6d3d266c38f3d04723d2226ec2c509b948c62cd94ca89bb0dc416384dca45b48b479d82311e5948b6123823b2051034e069802ca457174c7dc5229858a4e525cfc2e9173d486e2aa85570aa62cf290cc9db056a278a90ac6a924a948461b29254a41315542a98a80a3d727fc52f82b31459477e26c86cf0a412d3e2aa85570aa22d3a612c04d184947368849127086e3da28e5c5d1080524ee2e8893a8d1f06640d2868ea36f0d941ad82fea367011c6124059829201628d7c38106fe0e0c57451a980ee469e02480a298a70ea4629519b809233928ccd199233608dc1278f3aa3373cb41219028a33341947b98235212d45e62ea86b2a2c7418c4f1515586da0d7c17f42ab872e080c2e4828505560db40cb82fea29f174c17e511f80f201ec6b95049945e0ac450c4c95834a13d23bbd0490eed2e7e8e482eb09f52e6e2aa855319292db68c68b9f06f11dde515877716da2e6a84dc2970526426a874c5a30b2e1aca6b5c1ed03e635aa865d289289941ae03c8071035141a64ee89e3056627626b5c5af0b3e35aa831c9db05622772830c03127d132e666881c096db0abc4fe4b618aaa154c2a88cb896bf2db45b082b116bd2db615982b516d9417e17d868d19ab371c66a50518f5a15d2824d049141e0ad44fb504985620acc4fa46e38b5a16943714777855e28520abd16f0ee2096c1de8776803b00740088156a06f16b42ce86b89d8f1a1ca1786bd8d7a127a045cec7011540d69008704a04f48c486c4f398bae1ad2639cc731e7231da639c69f18e506f601b81bc8f93477c3e44ef39de631da812c0130022041a348d17f0d22153a810c34f07b10c4e1d683128edb05843b64841873a2102800d277043d05461ce80db02a13ffe1c38ed69d4f0ef47534c738d3a31ca7eec4d90a9d3f1630092189f8318fc4794f998b464ab2114c39f0451364e1cf8378821317540844633878e1bdc0d6918d233e18cc6c94f5fa4d213da79cc6a1198d3c6e0ba832c9e2f1b649514f1398ca3c3e1c08e931e171b1472e4f079e0e31a419f8c649e0f0d1419d8c7c9e070b2c19542db857e0b6a77fc3bd232538361d58e0c9df71dc48b787769def0df47754ef3866e321a777c04501c53bae1d58ee7868a0f3276fc63b0e053b5e3628ed69db715b49514e4187c20f94720945e842f05c410b4ed7875e0cec15f83f927e61ebc41380ed04b21ea4a0c82a29da71a3436f4ec78c4650ea696c3c11a593a8e2fb85b09b671a5c75143bf877e36ca761c56d02fe4a8a40cc6bf28311db61d786cd10321db275fc22105453aee16483789d6f013c3af4eab8ee238d2753c77122de33d41b687769d4707d416d4e9f8b9a0a1a62dc4c118b53a6e35f92a29d270e941e64777876a1dda472c3ad11c93a2e2cb86b49d0f093c8694e8380ae4e12189c1610626505c0df4e7f8b921ad273dc3b907b139be14482851cd3013c9d2471599561c54732c249048e3d2238ac24519551b4638a917f0da13986027804d05ed33a63908ce89c931abc0a68e491c7139766dd87b2926719844994e598d8a4ed2728c5bb03f9393617d805305f1392640382fc836f06dc6e64e45803600440724e41804e00640704e3d876a06fa71cc39b0d5e1c2271ac3b5038138c6200815509e938b66fa804905ed1d8621587609c5309047a14e25883611c2710c261019a4d5270ec5cd0b920bf270cc3ab079a45a49a24e158c8e03b41534e1187ee13d2103c20705f93836487870e9c1307c40f782a49c0b09840834e01873224d40a98dcc9bff50cc1da93f09bf30aa4152807b24a537d617b8dc7041937c603892529bdb1bec96b4de989a614ac1fb84f29bcb378403f82a29bc30aa415185ff25e1377634c8736829f0e640a74dd58d1a46443594dd18fc614024c9c4db0a9d1a3e17d8dc70d1e1aca4c7c98f132600b26e6cdc727d60bda67ac3b50ee245bc67a4dc785ee175c17d4dc385f2174c604471190561c426dfc63b0e1136ee8b783f89b6f01449364db38ada05fc0e54daf8c021b7a6d5c6030dbd34e61dd8d388c5b195c3164da78a8e13d2406c63d10190bc636382f09b4701c403a82a29b3705d4a154d938dea0b04075856f0bf634526c7c3b90e5e0f626c5c72507b1361e1288255047642126c1c2391e7105be1cb816e9aff3e0c1248f349af710bc7af4d35876a34d26bbcf43047a3e0a6b9c2c3065102c605882829adf33ac1298cfe9ad71acc17c4d319a623d0a6b3c60300f608aa6b1c5f50dbd137626e854e99fb0ed43b6816119f9357e1d9940885c70b8c1bc4d5ba11a3d0c12590329a6b096c151919301da191c69a81c09aaf0ee469c4d55954235462fc82a49a9b080c1554d49a82650fc38c4d4580ea46926a0c2a9054617fc69ec07525e134e639483d89a6b45c4a194d0d8786197c6868aa09a633cd411b8f829a5b1b6438f4d2984b60e6c31e870905d60a12316c62d27a9349634382fc9a43053417e4d1d8cc647ba68cc63f050d34568bf91fa9a23180c1524d0d878a198c1528603126d) (q (ReplayFast.packedGroup 6 0x1bdc1518d790cca4de4a3dc5fd1d394fde37d837506d61bdc2fe81c5054619929f6d3f727da0a22a3cce3300c252e4776546da77e17f477682690f2d4ca637c86f70dba1b7c27e83032651517e2c18eb4a8b310ec74a94578cf23ac2994d329210d513628786dca88b19e46894ea38df61be41f18ea2a87f1bec2a583770a823a3473883e31f894c0e98192d8a87700c40198d1aa86f176437c86f5282d50d637a86e92786399c27590e8a85f4cb49af5419890a0fc2a0bc4eb0d65417621e905ca8270f8c37d86f90dee07b42d885d728265064373850b282d50663778f18a82f1be42a086f70a8e1b7c29054138df21bdc77a86e70a163b42a07c50b0dcd501621b843d1ce15006768843719f54ff61ba836b054a1bdc7138ea506120a5462286c318914fc675893ef9d2210c468953eb99f63a642188e789ac71be437b8d62a7d339e421c8eb4a7cb147c37053e389de1aca9f0ce6d0dda3c7a9efd3df086610e473853df9d2a10bc73a53a9a752395a9eece99085e39e29ecc5d70d654f560d18ed0a7a31bec37b93c6a793393c0378e1ea78f17f433253c38dda395a9e0c5fb0cc94efe37d86f903da0f842ec85b0a7730a3c3324735a772387c39a8e4aa7730f8c37d854b0df20ddc2a081ed27723f142d885fd277e1bb474653bf9f664ef63768f10a7773bf47d98e80a773174c2eb93b90bca1bbc71f53b990464ed63778f00a767178c2f28e26a76319a474853ad9c3e4eae3768e42a7531bb477053958dda3c629c6d38d1ada3584a638d80a71b484c086875d1c764b7c713538b9c5e1d746ba53899d3a39f42188cfea70316e42db8e88a6fb4d7c25f82e6a6ef08f40378088a6eb019c11e829301113e6e1378f9aa34f01d48d347798baa1902388c42d08fe16f420a800107e102262f2808887670ecc901864d0ef21c429b8c4c70c7e1a02749c33f1d254dbe01b85bd07e54da6231815ea6cf09bc1238ba2a5ef0bac73452d78a76134426f9374a48f491c88d436f86de0da419452bf86064b426adcd5b047e08cc79a5189a312446a923cf7b086243ea8c4d0fb085a44c28bbc303021a4b4285fc06125ed421e2f892469233121401e89192515414613780c2a07f462410f502da0ae42fc7f4c2d91fd1243e48794249e971594a01453d8a7a1612380c7011e623d2c1198f3e8e031c04125823f20591c0681f8235210d1b4608e849e8c8314a48bb40eb85860d349eb404da5ae4afc31d855726ce271c07589d7009a15444e792d71c72270c2b7c37d0e5503ae96b92bf26d6155c9b389c725ae15444e786af13860d141be86ab0d4a4da41e3856f035a013437a8833106e414474983cd138a0e9c4e0893301d61c7c32087010da141460269050a6d718ec3908702a6d34b5c95f863b0e421c0c2ab9367138e26ec1d4804d0aa2273c96b86af13860df41a2905107994d9e96b92bf26c30e543978d08a6a31b0c8975051a0a21ee2920c3c50e313bae0fb90568f3b17dc93e472b8aea1cac775404d8aae15444e78833106e4b5c95f84af009a273425a89c90c760fdc24b849f22ca151423b920109f246143ce404da5ae4afc31d804d095e155c2a889cf106620dc96b92bf1c72270c4e684b5139251a41fb860f13a2125c236849f08ee011407082290e421cbc4eb8d11938e24de361837d24823baa026c557139a12bc2ab8551139e20cc41b92d7257e12d44e4863b28d20fdc24f9165009a17f490091ab230a4c82026c63b092e151424f80af22ca24dc1cf932101c246ac02685f709f21c0433d49378c7620cc41b8dbf240217dc33f464186da4afc96b863106ba15444e7864106ca20cc41b89370d2634442d846318c624f5249bc551139e4b5c95f91ef126e15ac4dd89d126a215d2320c6410d561c229a8c7e922de4d444eb935b876a50229a8c7e90ee223944e282cb06ca0d74419883726a20ea44e387250e0a467c355863112661b5c38c53518fd21dc447289c50586270c3f8874926a2271c9abc37d1dcd4d461b2835d069e362a5dbc555176d1f561d987d49c130dcc01c862306c20a2215dce0905751ebe1d787aea5cb10b4972534f82b24d82903c06f240d35362e48d4c884f1434213527b87c607bc93d534d9eaa10e47b9534185f2194c17b509ba1363f1c14a8fd8a67715542ab88c0a66f0b0c0cc818f05f648a61ad832ca103006c00880e89e8b04fc9144ac98aae154c5644d839b06420411d8f449b0709446c1532f89da125a996c4eb05f5205e1d48816a64b0a1c1018612884f0204213532180360044070531b8c0a16c2988c4f709ea1ac402884069277125449d530da3621472985c5530aa22faa132c2650c414c2614b89f6a6034a5494ccf5525323dca97dc597084d4bbe1b2835b05f14a6e0f6929aa5bb21141578848a5af15542ab89d4966315542ab8b30a5a70db41618aa0926b0e6449a4789887e1e22960c4d703054afe2ab8553139548561639214a57b10f487352ad8c7a38e2955c861096e21726b7cd6f04a2095472d5295a52a43c42189112a53707c41425299885e3d8294ac437087a437a647c5530aa2323a62ac5530aa2315290cd21913b14a4e2e98644a5134d7c24f52878c4600e2940c5d5251148a626d9228a4f71814a3a52798aa6154453d527784de415a937c1791ae53eb6137826d1f5949b6936825104a6) (ReplayFast.packedGroup 6 0x3a6213fd3dd0b9a10ac1b186f50dee0dc42a386130be609fc4038eb727e202a434093fd09ee0bec2c09234a7fb4f7421585cd0c2617cc2fa85f91222107c2a0836b06e2151c17584eb06561474a008ead27fa393aa00ccfb086a3ad29f8d3dd04fe201c488841f0a96125c9f6c67927e109fe2a5827f0d0e126433a849c84ff0dd41b1827ea7bb4f74488841f08560d8c1b893891d3a3a0c9af940109d613b491353dd9222107c215836306e23114741935f029a4fb421b93dd1d314fb60a68c4506c60dc467d93dd89d6489e0d282fa988b5014679842f19dd24769138cf7086e3a52488c41f00924fb4488875f1d06247474e8c4527b94d3e08f8288988b01d40398dd31c4e0dac1b88095034e4d3c727491d92223a0c024875f27da01c40398075083e247473e81a327b924761b58375054610bc48e491186d64fb4038807300ea008420f86fb06ea1be41b881ed012a31146b68e271ba6244474e85cd0b620a8c2fa829306663ab41868a2892234fb4039841f1ba601d4713809506d60dc49a78e4f034e24429a7c33504820c1c19489fa988b4fb404a836b00e601d41b88c45085e51b419a8329293209049a7830713f54d3e1b183711bb64d3c6e7549986c60dc47178e23269f06749a7546d86c60dc448881a7033a392c9a7d29d05f5244620f842b0a8e4f7472b935f23f22442622d3ed06d601c42a0807300ea107c1ba8547054651b4a4c85f50be607e629381a106d60dc41998541039607e46e48de71b96356414984a704722eba0fcc1f91ac235949a78d8883f307e470f8e431c7613fc1858297188907e60fc8e631e224d3e11c84ff269d52661b58375054624766bc8e33052606846ef8e3306d60dc448e8e5aa8db4fb401086fb0df207b42d885cd27a94fb6024841f27da1674107842b01460f842d2812308560d8c1b886c927be534c9468e9d1cfa10b475c53ed8856012405183750a960d8c1b8946d293253749f694d91d055376024842b083e152c1ba80a328da52640d186c8a933057c08c80b6a8db012421580a306e2151c0f6802d2932048c9f6c42b0092028c20f837506c651b4364ce791d3210b475a441f88564fb4364804900ee46a41f183750a9607b420f8131023202dc01694db1e8a4d72a6dc37506c6082410785d3051152660c8819d0259107e215841f27da1b24a4c94db03464fa2a6dc42b27da1b248d4837506c651b2a6cd29d29a552668d494cd06ea0d8c73e946d8d0e4fe48e453ed883e53349f68e7d286b53340f685d9263638cc343823b28d94fb620f843f29321a1c9df94d90dda1ba4a1a94811d8a4fb476e54d98a820f8c0f686fb0a960ddc2ec8fc50d0e3b849f68ec8a9331be437b8e7929a2526474654d18dda1ba472594811d11532e1f186fb0a960ddc2a081ed1d0a17649af8fc509d645f67888d758dd23c32624ce810cee3a42364c1ed083e33bc2ec854107c61bec2a583771f8a343ca668cff08564d7c67d84eb0c931ba4685441f87c61bec1ba854b0df20ddc2a0836b0dee0dc40f683dd299616e421e94d126363f142d885dd0bfa35d402d808100fa01dc20f8cdf06660ab466b8ce71a1e341c186829903d231146218c49043e1924364917c9aeb532c21e81ed29a24c6c21584391aea339c37c86fb07c616c42fe85410a960ddc7e28d0f19ee33ec1b583710846337c199830d29af341c673837506d60a9411e8ba69aeb07b437c86fb07c616c42fe85dd26360dd42a583710a8e01248d4820d04d235d40c8819d034e04b401680c7016e04649ae8e2b1bae369472984fd29ab08f44084d759d6a3b6408c8d751c5e08f40338862a9a706742c854d1a99610f421585958bae174c2cb85b907ba0c049cf805b0102020c03b8cdf19ce33ec6818d0b19ae17949fb8d070c2e0a642ca949d1a1d16560f48689061a16543c9821ea99f0f8c1ba854b06c607b409880b7051200b47a28208a9975334a6593d519fd46ce1ba854b06e2151c08c811f016e00b48d9812d03223b42a66c1ed0b9a3a8aa65c43b08560dd41b58eb91da2527477a84231bbe532c3a08e33061a4fdc77682a504762e9e14a8ba6a99752741b58371254a0ccaa07c6f90dee1804a07491f8e82247c2c354c98ce23ac2a61c1851b41530602f905ca97f180c7278e9d0dda3ab2a5dd23f0cfd52e672d8e4b1cce30f46cc54b7806e4dfa98dc6fb0df20f8c98d54b5a76a397aa59c6711a25529628794a4854317fc37d86f7094619941508cd6a65b4d7c276932ca95b1bec37b85ff0cca0a846bc84a31d7252ae3388ef8a94f465ca4a54a58df21bdc30183270dcd528637c86f70c061b72a4fce2f290238fca4e86e91c85527637c86f7293141862a083e103da176437d854b06ee3f1472194810dd238fa317c5d9293a38ac22a858b0c5e349c8308e36a93b520471f85b7086e474e8e987ba9b5f1be437b8daea93710bc0e454998c02142c36e54978bb20f840f694930b6e3b72a4ac5b9087a4b62a49d493087e1832a49c6fb0a960ddc2a08e951d8a3f14a45c6e91d911d763ae80f92915523675486e91d59522e7608e95038a35c29f6c05706ea0d8c9f654818df21bd4a40422f8c1a08bc85f54878e96484c84384fd0dc152162f286f90dea1d2c94892130ffa421c30686c70b6e3c64a40c2eb1e7151f61eb925ea6f338cc37d837506d6))) (q (ReplayFast.packedGroup 6 0x36c46dc84f908fe2fac5f886a3177d062612a8d02823f2ffc08f818903261bbc72b41938326118c08f818917fe07e413f85b70bc635bc30687fd25221bbc7258dcb19d5064e37a827f023e06240c9857d29a62ffc0fc86ef28da392a0c9c189023e2ffc3778e6c8313064c0fc8ef51da239f45ff86f906d61bdc1b881890b2e1b7436f84fd0a1e377c19482b7034633fa15bc06d04fe00dca4c808f0e96484c20b84130bd252b47764189832607e477a8bff1da239f408f827f0df61be40f682b70312180ca5085b1293214c447a41899cb609fc7198189033a33fa0c4c06f006e08fc958810d0fb6062215bce5b1cfa1a5c37d86f906c60dc42a381ed05f613e46d6820f05ae138c00c8049178216c467f8603047e38ca08fcbff032607e413f86f906d61bd437b8371023e39f47688e5b1de23bd42eb915f1b5a1acc02084df060a3ba42de83f30f7e484c15b84291c6608fc8438cff09fa4c12214c6f50bae1be46ee42b7823e07e45ff8ed11de21bd42eb86f903263bd435983051dd23ce48af8e7d04fe137c6d680410b7a0fcc3e1879b0f7e484c1b183711df215f492f867107923bb448c92df1a7e35e46e68269056e0a3c14a8d671c650c1633b8ef8823f047c2dc85b51891047e13f8ccb0ff21fdc3fe919d2522417408f8e89060a068c6854305806e0c1496c411fa426064c13f81ed0bae457c30a811f1d1a367496b846319de018c21452d7a426043437d86f90dee23d45f385b10c0617ec7118e852492193413d411fa2be175c2f1827f0df21bd435984df07e652540008041007a105c66d8d1b09fa118c08f853525ad332e665905d9dba3c662eb93ce9997178c5ff827f199618543064dcb80c6417230ad15f0bae178c5ff819304fe1be437a8f191cd6392c6cc80410d66137c1f987bf24264d3c30a94a11b9613f40368416a69f178c206827f06d61bdc1b893c91c3e105c12184fd19d64c16370819106513c6612b82411e324aa60d18ce69e33175c37c86f50346343c6eec6b30a5a5282665c27f2552399a5ffc19303f209fc982948117fe3bc478c85e327024fec71f8ddd0fee332c3064ddda7f638fc03785e30dee0434909841709fa1b8418192d11997090c0d38d0a97ff4c140c98bff269e3c7a5ffd305290207e413f8bff0c96067c6d6464b9cfa17049fd8e3300de17c40f483df0dea1bdc2a3812f09c6072427c87bf021a484c9e19087249217ec27e8eed0dc20c0c10f864d0c9637746654bffa7f609fc2f18bff1c46067c6ca84e3268e09540d38ce6a7f71be437b8603063e1b7a5ffcbff269f15f4a3e4bff842652049c085e304fe1bdc0cf8bff210e13f4370830327f64b441219459298e526c8ce87f9034e4d3aa63c1a719dd51660d38cda97ff2ffc3e553fb8f162ffe8ce8bfea7871be437b86dd0dbe13f418f90871c654d3e9a7860ca60b064c0fc840d1da23b842f194811dba39e4768827f27f64c149e18da928b233ea982c6f90a821bdc2a3930523fe38baa2cc27f0dea151c8af82e909e63b7412a940197ca2f7c3518bbca78739e413f93c2a7f739e4768827f08de4f0e8fc92b51dba38bc0cd8da9260b138c11e9346832707e420693052786064c768940108dd064e9e1930503f2520423181930c9233fa0c9d305033e4c14a2c948103f209fc9fd8ef11b5a07243df92130e7e064c6ef53fb80c617b42dc93fb0ffa4a4412a905ca7874c140d293c2a7f709fc12a860ca7874c1435f81f9081a09fc2a085471da21474a008cfb2786376c27f825517c14f0e73c81f91da24c14a008cfb04fe09542a0840d0d7e151c28e85ed0dee4cfc5f38be10fee1b3408692d117920c74717530583f24c149e18ed0a60b07e49fd94ab27f607e4a2c94c72612064467f827f1df215f498486f5260a534e5f294798aaa2f8a984ce5b0d7e10342a0836b06e2151c6ef8527065a2f3e27f830b179d4c1626686771dd23bb42de89191a7e4c2401b947900fe4c12984ceed06ea0dac6bc82a92611531e0fc9498a7f751640fc93fb2933068c6b7546d8b7209fc33b86711cbe35bc7318919298e118c6958e1f023e469a9fdc5ed04fe4cfc3fc87f7233a484c39f86ed1b9606449fd8ceaa8b307e4a22d4d11cf95016195823f241d50068fc86e91db94d3e68982431c8d2ffe78e8e912936370213ac05304e9118677c86e91e3906260c48dde83f34d3c266934f08c207e42e6827f0a8e50049e784f31cf23b745ff8da9279a1bac72b4bff8bda018c37b84e303921efc909873f082e376ca0286c317fd501611d82511c5e4b3c72b5401a69e11842a385cd03f2103437d86f90a821bdc0f694010bea47fc2d88e2f0476210aa00c6791e3d4ff66ee87bea49b08fc92653cf8df21bd48af8da70d654d3e0fc934f0b9a19bc13f86fb06ea1be41b581ed0cf24f3c47a85b10bf20a944888e46a79f19e49e785f927bb08ec723534f8cde19e478a4911852a2eaa0fcc675288a173420686fb06ea1be42a0836b0a8e01242328fe30cde107c8cd80a300e6469c15684090bea07e220fc37506c64d3a13fc42b12224f7413f91c9083e4fb433c93eea7db4fb421a84311ce94fb667b842d19dd107e488842b04fe472420f93dd19e65164738427fa7ba244420f842b04fe4d7c9f693f18a961264403849684ff09fc9ee923580a605343af4eb7a802) (q (ReplayFast.packedGroup 6 0x128c20984670f99104e03486f90dee105420985dd0bda13f436e8e8c88cf4a9c37f8e850cda3a4215bc0bd04a6095411e8e4b19de388c03a84e508cd07ee05181f9834e11a20c9ce4b034233ba05ec11f27e209fc0c98e75017a36748af82b71cfa178c9c081f91a5e18343fb9213045a07ec6b4422d80d2128c9a141f981720adc0c980bd1b3a014c08f827f03f209a413894311d0107e61ba83631d2207e41168b9d0cd20a220fcc40d16e902f608f81931cea103413f81ed017a3a0440385d31a5e17040fc846d27623a1425094c51406045c6b445c1a76208b61168e74817b04bc08f819327e209fc37d86f90dea1bdc0f68623056e39f42f185b50c1a1fdc05e88f517ca2f6c3138b9d0cfe170496b923f1d1a118c71145c184fe1bd42a385d7040613e4a008e88817b064c15b8e7d0bc609fc08f840d08da02f42cb85d70b823a3434c93291c451a667448e7d025e4ad437794b88b83064c15b9444817b0adc0c98e7d017a119ea688e8c88c7484c08683df03d24b4484386cb0d9a1cdc603862517e502f60c982b71cfa16d408f8e750df61be40f684630b62180c2fd8e23017a3a12231c40d023e0adc23481931cfa16d42f1827f0c1a1fdc31193f107be1be437a8905105e23e431287370d0a19fc795852b0d321acc74442b78326047c13f81ed0b9a07e473a86fb0df223d42d885f3045b3a142508bdc83f339d437d86f90c1e3a442d8866d1d0a128447e4193823e4fc413f86fb0df207b40fc822d0b9a2ffc11685cd03f216f40c98041025e047c13f81ed056e118c26f8da707e61efc3e392130eaa4c1c67b8467032229446eb873f1d91118e37c86f50d650ade09786fb0df2151c27c8ec51996138c47f8bf0845b07e40c98041025e047c9f8827f0a8e0adc2eb84f908c6178c1168c3d1d8908b69bf91970459118e75c8ef108fe138c5f542b783f216f40c98041023e09fc37c86f508c6178c30693470ff2137c271919d26fe0ada231c1f90b7a188c0c98041023e4fc4206827f0df60dd437c83631d7211fc5ed88f907e211b43df87c3009220141068269262a3bb491f828926f24be471941f98326047c13f86f90dea07e475e85d308523ae42f1934709be138c15bc6b31d8907e60fc8f19032604bc0fc8da7023e103413f82b70c1211a45ef84e31db90ade0c9812f03f2369c08f93f1081a09fc15b8db509c62f7c47f846b08d21eec35141f98326047c9f8827f03f20fbc34d82b71b6a17042718bdf11fe1eec77486a308c51eee37d86f903da201c2e98bf11a7d0ade2408beb09c63c0415b86671de11a6e2f187b5032607e41f785e304fe30f46da43ef8df21bd49ec41f9832604bc08f93f104fe151c27c81f907de14ac2948bdb17c612cc5ee43ef84fe1bdc1f7869b0f762f842998c0109662fd23ddc6f70d862f9c2998c0509662fe234dcbf30d862fb21f7c5d704fe1bec37a83ef100e1914134869b1dea353c33388931e211a6e37c86f726c6528436e8e330bf64a0c77643ef8dee3ba49b1800a83f3137c2f193468327047c9f8827f0dee151c0c9915f03f2137c2798d670d3600f42408bdb11f22fcc1f7852b0f7e2fb408686c310d22f343dd48698df61be40f685cd17e11eee37b8ef529421b8495f8e328d37359c0c9915f0a8e07e4279811f27e209fc34d847f0a6e2f6a34dd15f246a312426f827f0df61bdc34d827505d2165c2e991371dd209a43dd87f90ff646743cd83f300021d9c77e88690cc91a6e8af8db5246a137c0ce869b1cbe1bbc774469b84fe201c669869b1a7d36d678088071a9531262dc85c11de1118e13f8463100e31246814bff88fe2ffa6b3c19322be151c0fc84f309be047c13f8ec50b82067467b8c4980c600dc9814bff97b623e45f8c60f0b611a6ea53822c83f3064c8af811f27e2103413f86f503f23b145ff869b1a6e2fc42368c4897e3457c76286f508523af42428bf10d3a2faa34dd15f023e3b142e093f104fe1bec1ba86f906d61bd40f688071d7a1a6c2e68ccb1ace24142d885f90be638ac1528ec1052a2ed26b3c6fb0df2183c2d8869d11fd332e37a8c4997be23be34e8be48d3710341ef86f51d7211b42f18bdf11de2f945ed860d0d3618948b54bff83f2064c08f819d1d69185601e9418885319cc76641f9832607e423f8481085218543518823900e19cc6a946a38b9a09fc37d86f903da1a8c2d885f90be638dc3edd2831df91a8e47a84671da918562e6915f04fe1bec37c86f503da118c4038f011a0617040318037011a1d348ce83f302c63bf42f985b10d3a2412231c27f19a6350c01b866702c6351a214c48108fe457c21484631a56352c3778d3e88c7457c4038e5f276a3ba2214d15f023e103413f86f504ea0ba42e98f012802067c23441f9823e4fc40fc8bea856f3c342508be883f3047c9f886f50ab62fc20c9c11f27e2369418281f903262fac37a8bf1290248820fcc11f1b4a0c149f8827f0a8e137c27c8da7056e52046d681f91b310c1623f84811b62201c68d42b78dee2f6c5f9852b17da4d8c3618dbc83f3178c0fc87b51a3507e62dc827f100e36c423f936d1045064e08f93f11b4a064c37c86f50d66047c6d2840d04fe1bec37c83630dea0dc40f68db905f6500410780190092013c2d88cdb08da346c47d85f31b69064e1b186f506e2151c2e985d71b8e) (ReplayFast.packedGroup 6 0x33cc101d2b523f25232017c003005e3a8433b8eb083f748cc85f402f84fe1bec37c81ed07c653340178e7d1dd2201c2e98d3f263616c401e8e330bba17f47768295032633fc0248077089a46a48d9820e832708ec03093b6805f0f8c37d86f903da00bc2fe85b10ba619c47844189a54a4fda017c1ed005e04c498d85d3254a11340c44131847a09546738091889a048c8d4402f832604c413f802f1dfa02f426084c713fd00be13f8fb30ff21ff48ce9291005e024410685971daa11243c3859503f353046f1409184fe01240488d02805f09fca1880bd005e10820c9c00303da3a042e9815ba9a250fa098c3e304fe1bec2a583770a8207b409893bb1f66174c98d8fc50e6a3c44a408d7482631fdc08683e30df6152c1bb854103da04c477e85d326363f1471d8f1124fe379c2118ed882631fe48ce85b907c609fc37d83750a961be41bb83630a821bd40f6815b0c023f14a1485d704060a2478081311a064b6476a84df089250020adc7f7021a056c1f183750df20d8c2a0836b0a8e07b461186050e82020c98d9429040a4a948d58289057611240be852082b70dd41b1836b054a056c33b82891c6e04c414a81331a05056e13f8e47052a04cc5d5844d1a25047e0018e95299a3ae403480031d2a533475c83e30df6152c1bb854103da175c7e2948101ef3b243768e52817b1bec37a929280d33b14003c6e91d92527475a40038006047c05e80071d7201a4762825504a608f467b8e531c564ad4a45406984aa094c67b91f91ca5001e08f8003085217340018193017a047c9f8827f0df60dd437c836b0a8e07b475e80071d8217a430b80690b6217d42fc8ec91c5603dc69b82a5052a08ec11c8cf71ca60c148fc93cd1ae23b146d284f9094e056a07bc1e90b7a0f7c30a87bf24261cdc360908680d300649c88003023e3af40038ec10c2e17a40c985bd017a4fc41ef827f06ea0d8c37a8547051201a472993cd25ee369427c8ec509c607244d3883127f901a6010837506d6094411c8cf71c560c141549326800f000c08f866d1d99000e0c980bd04fe001c03486670cda03dc23f80031b1a485c9ee8e471a2608e40d08e6c81ef19b47844069832601a423f848101ee3ba44038d3e81ef001c0c98069090203dc40386691aa503de0c9806908fe02f40c48253047a397c71b92b523f2002c3748f0080d3001c08f93f104fe0a8403488071a7e0adc0fd8d1680d30a840038193017a047c206827f045a3ba469f80031af2485c719823b047233fc72d811103f2466a001c5bd00d2128c25d92e50fb21f5c001829b233a484c3ad871101ee163c1578628845b001c15080bd04fe07ec20984a3245e08b2209c41104aa094c66b8d65256a47e46c486e91b0907ee05e811f081a485c209804f082a09541298ce703f6387a20ac23d017907ee038811103f5104e11e8d26856f103420942a1856e064c20a80b9000e02f408f93f104fe1a142308255262e094c11e87c30f3e12ec25e857324be139490b85ff0542359469e80490696536a272c3d71c3d118605c837506c60a2437c86f71dd235e42de861504e2485c3df8c2f1c66484c84384fd0d863cac77a42b7800e19a408f93f10ba6001c05e82b71c8e08ec72380bd047a33fc05e827f047a08e472d91f904ea3bc42308dad0c963bd220ac06909461fd2208cd79047a358215bc6f9242e523c4c384a31b19001e0c980bd023e4fc437d86f503da0adc2088efd100e174c3228d4704d2120400384a31b02105468384e51dda094c11e8e631c7647e495a917c89cb19cc78a4415881a1be42a0854704aa094411d8eed1cc638ec96785f912f6149c6f394291e2213fc4c64411856e064c13f85bd08fe10446838063006e4ba41f84411832611fc31182b7023e4fc4208867e8827128c5ba8ca8882309fc37d83750df20d8c0f685cd1fc6119c2518d8105120c160388049022249640e69252856f047c9f88193081a0adc25080bd04fe1bec37c86f50a8e07b420888070ba619141348415082650a44be898708da12041298d2b04ea47e427c83051a96138c4cc441383261284403811f27e21bec37a85d30c8a09a420a80bd082612041298255047a34ac6698d2723f2180c6a586e91a9d104e250811f27e2174c206827f195211a423680490826083a20ac0071a7d104e2a5837706c6150437a83710a6e1a3a208c11f27e2064c33f82b7894217a413f86fb0df21bdc0f685cd056e16c420489a1130e11fc2408823082608ac1478415082213f436194a10015105623f8019041e09fc37c86f50f961f348ce92a70ca2162420a8f0122be1acc9b98304882b1bd44cf827f03921a74182814d1331104e1ba836b1c6e0a9414a893c856f12842fc85cd04fe1bec1ba86f906d607b4307846708fe12044118e37054a0a546284193856e39f40c98e810ce63a420c9c11f1cea064c74284a103263a142f4811f08260adc73e85cd1cea4fc413f86fb0df207b423384e50906203c69787a70156492420a8e2300b6018c03685f912e633bc6e7811102e2041a0c9c413242e388c05e823b0472064a272c2b71cfa173408f93f104fe1bec37c81ed08ce13942ee85f30bf23a14711861725c5139637d86f90dea16c4204899f0c4a3a443368e850bd219441478295264e388a233cca9130e2fc2209c2b71cfa047c73a827f1ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8c05e8efd0bfa16c42eb8f0100023a0401b94cd1dd209fc90b81ff1afa0174046874d233a072476a8db1033e52d205ec0030112533408a400383120224a6683e3000200bc25793f104fe1be40f688070ba602f4a14931b0bfa000c2408d3f1a8e349c2dc877e800707b404485d3299a000c0ad8e7c8313022401784af27e20dd41b581ed03f23a040c485d30c8e4c6c0ff82a51c460a545d641f9811253341f18001005e12bc9f8827f0df207b401b81f91dd2174c05e9429263617742fe8e331dda081614a819283f3000401b80870112533401784af040a11cc9f8827f0dee16e490587bf0f8e467408687550ff207fc5f981f91bfa08b20fcc1ff011200040fc8e370bca018410e83030d8a503c00541f983fe022400081ed2636175c78086e9001652940fc4205805e12bc9f8827f03fe2f6a101d2a51c6d07fe04494cd07c6000401784af27e21be40f6825504763ba471980bd0c0a50a2044c001010e00bc25793f1000609fc73880891d3a11b41018ea1100e34cc24081fe8407000c73880891d3a00bc2578001010e11b49f8827f08fe07fe12a8bda811300040018e71006e00bc13f80891d4216f423f83f10f8620141018269262a07fc7524203800639c401780891d4211fc000803704fe16f41f887bf021a17341ee86fb0df207b486a9391003216c42fa85f9040a3ab47138ea9249a0bac7274001805e12bc9f8800304fe1bec1ba86f906c607b400085cd299a39c46798fe301123a84144847f03fe3a942338305023d07fe3368eb08113000ca6686731d6100060018001011233ca08fc4a51ad90226001827f005e39c474e811f1d420224699847f095e4fc40ff8e4f04a6047450041ff8006069c74c40898b72246440d80891d4a485c6b6411f800639c401784af27e209fc40380bd1a6609a401e8481262e1f0c8ce87590ff207fc6b68089242e3a947d982530406393a044ce272766082a000c02f03da0004044811f1a0633bc40385d3045a334c98d85df0416339a116c3e3005e1bec37c81ed100e174c98d85b10bba17f46a38e3b041708f43da418987c61bec37c81ed1d023a142e985fd0b61047e0d18f1907c61bec2a583770a8207b476a8edd0ba61ba47e28ee0811300041f1802f095e4fc413f86fb06ea1be41b581ed1dd239f467f88070ba634fc98d85b1090238cc2fe8eed054a0a5462780a1145d000608f93d50002068c73c400186d60dc4000874101124b1c0c881a7065902260f680012636175c76e81ed00024c6c2eb854709e600bc23f84af27e201dc04484e3032a36a2044c60517d646ac04482531cad02262a085470ea6302a000c02f08fe188c1f184af27e209fc37d86f903da19fc2fe85b10bae00047178e3f0a8e11440ce8d9509f225e2000c23d0bca17f42da86fb0dee18343fc919d26fe00049dc8088823f047c1f186fb0df207b467f8d070bfa16c42eb8d0b02631ba4687949d19f5047e31181158c8e00bc048c4af0cfd00be001811f005e188c08a813103123a740488cfe8313533467984651fc619bc20f811982323a92098c115023e000c09881891d3908162ee85f30bea17e47528ead1c4e185c34481e90e6d062600194568267393c1b583710bea17e475694051c4d04c6a668115026639f401b811f04fe04c40c48605010608148dc41899cb63bb471985eb052a4162098c11f022a0624a6681331dda09fc1ba836b026238cc1528295175608162248ed0831353340438d6f047604c47194133822a5334a55811e822b047c08a81331d0a19c47484133822a047c099800303120244a598d068267045408f813300060626a648ea48267045408f802f0b6a09fc099948103123c3437a82051c76090c3f387f91db2467422488ef26dd08163a0831f0dd23c420aec24302b9062637d86f70bfa1994147813104aa09fca4f815d80c20222099c115023e04cc22481890892182413f836b06e2398c12b815d0f0e247c1948de717920c2ca09415d8c024ef2099ce570dde417208cc0490c8e09fc1ba836b234e33947138d6d055a0a645164115823e00bc3118205022a012403b844d2352046420f94cf25f6083208ac11f040a177c01785b504fe045467782550c1a1fdc08681331c46181404191b9089239e2099c295026504c62a085470c0a1d040418753063e46e48d584490a41045608f8205005e16d413f8919045a045466992f71a1605748ce87f91f6604c437493fb1a1d057613f81c919b609d467d84490b29045613f85b51232191c31186f50dee00dc12a8fb30ff21fec3fe919d0f364a440ae811504fe0dd41b182890416352c0e48d1b05d244da116c11f005e09fc2da8919040a18246b78fb30ffa4a441168cd32982347c2118d3a845b09fc3048d6f1f661fdc404811f040a177c017861706ea0dac11682b70c9e194414d844919f50ade14782951846339a116c27f1f661ff494887fb0f361fe48ce811f040a00bc32386f50dee00dc0ae8115822a08b2150cbdd0537191c32692a5054a2eaa116ca0b141a189c501864d057104561ba836b022a42fc04682a900ba308c6b04205805e191c2da800304fe39c448c8d33040a3ecc3fc87f70ffa4674948822d19e64dbc26f827f2982374c1f78ea90392530a116c003005e16d413f822d26d23a62116c07100ea4e32102c00304a608f412a8e4f1c4e) (q (ReplayFast.packedGroup 6 0xc7298001277e3a0c343836306e21a5c17d84ed26be0b9c0178ec10bf61bb4764402f8c12191c66e400380023a0c1b183710122000c017929d09da1642017c02f00024efc08c86030c02021c0484119805e4ea408c402f8006024400085d90a8e47e4017400380020b9c2ec8091243a000c098868682bb08f41298e1e82330244000811908be117476841198122000c0008e830d0e47249af8119029a0d8c1b882fb253a04c631f8ed4823300049af80910bb2151c8fc8275034e13da048c0010bb2024408c827502620574a1a8001277e177413f8e9d1b4217cc2fc80331d4a0814713415d826200042ec811904ea3a0c1758091095e4efc2ee868704d20f8413f86fb0df207b40ae8ea91b4216dc0198255022a524c71387fb0ffa48fc3cd92911d4a0ae4a3b83f5051e35b46e9831d287105760f680010bb24c6c08c906100024efc2fe8e83026207b42ec82550a820f8437d854b06ee3f1408c82eb0122000c25785dd0d0e09a41f4827f00c2057404692910ffa525c2218863299504c60008e8302320bac0488cf31a1653340988cfe8233024400093bf0bb20f8437d854b06ee15041b5837103da04646798ceb299a4c6c7e285fd19fe339c19581699a1e0c24a6b4119812200049df81190bf21814a5f4119812200043438269277e0464a1a8e9d1c9e389c2f9825100c2218c75241198122000c00093bf0bba09fc3048d6f02d2201c08c8d331c9e389c01881930dda0a5475685fb1d4904663048001277e177434382690bb20f8413f86fb0a960ddc2a081ed1f8a17f408c81891cc6081470f4189a756018437688631e2105a6000868704d24efc7508e370bfa01844318efc812310342578001277e17641f086fb0df202442fc923f02d211c40008687095e4d248e4416982d200049df80910c061bec1f086f90bb248fc2fc81911ade067c0c48f110dda398a0c4c19f095e000413f818902c6457c275943b127619fa0cfc0031dd23bb440388fb1a7d06460b486fb00020f8437c85d9012248fc9df85f91d060bac0ad8ef904aa3c540c4c063000623ec3b385b71b6905a620684af0df600041f086f90bb2024491f93bf0bf2000c741868706c61bd437b83711a0618fc34191c905ce11c429984eb09da1ccc1eb82fa82b71604a3e409184fe00049df809102b6000c0b485f30bf63ba47198ef5100e08ec08c920682d3000c0b48e371c76201c3c28d2682d3000c00093bf04fe08ec9418efd1dda201c2fa81691e2200c4903415b86ea0dac6738cff0be60a9468384a1052a183c628409184fe02440ad8ce71a0e08f4941415b8c12103400093bf0c0e000c13f86f700c609540ad8189011a00c40b488070fb506263a59177290d05a69418d4682b7000c71b8e3b100e23ec693409180024efc2fd809104aa056c7218e2f0c5e1bb470f415b800209549df85fb0006057413f815b217d057630480010bb200cc08c8807001636c437682751cbd056e00093bf0bf61a1c134827f0e961d3c08692130f364b4484382bd067e1b1ca428e6a823300042ec8031287609d40ae409180024efc2fd8e831a1e1bb467582eb0c91000e2578001277e188c00181190122056c67980010d0e188c1ba8363051209fc1f085d9277e000c08c809119fe16d40b480ab0bba1bd437b840d0322339c0c4823d26ee17ec306828f1a1e1fdc3f6846319be036495d41918232000431184af0bb20f8437d86f9297505a667f84af0df61be466b93752976339a048c11900021a1c311837506c60a249df827f033e02442ff8169032235b474e8e270b6a4dd20c8c09100021a1c311837506c60a240b493bf0bf617fc08c85dd04fe07e42518d611b1235e420885b50c1a1fb43fb8d59021a06449c541f980024efc04885fb0bfe1a1c311837506c60a240cf8169023a062c1b58375054615041b885470396149c1998a5503f21d0c14989e9150e05846e441f99ac235641868d888123188c08c809082d30004741805707c20dc42a381ed02d1067e0008687088e46a406c91c882d301c408880ab24a6475c0b48c250259046600086870c460dd41b1828900064efc2ee805704fe15041b586f706e253342f985f50bf2062422f85c326be0364051919b00e64a8c0e58333033e04640e4c4a3094236020cfccad195e31fc67e8b88831333cc6838ce70c2e128414a92e72491021e2a0836b0dee0dc42a3818b06524f92001c6230006021a0aecd3f1a9e1bb46954087895e00049df8087299a056e2fe867e810f0004343837506c60a249df827f010e17cc2fc860f2392036453889ff02b6128411d8e2682b708ec71d408780021a1c1ba8087095e09fc37a8471239223cc7688255158e158c5f240bd80c208ec431408986ea0d8c144402f84ea13da001c001005e000c741854b06ee0d8c2a086f501120fdc26e4089800200bc29b82e6805f0d8c000935f09d63a0c1b8854b0c4612bc8e4932f244d000e00085310a5a4d7a000c0890006020c30294cd0002021c01784af254a456c8d5400380060224a668001005e09fc05e85b502b6388c030815d109a0a3c9e88e8482b700bc001827f00020224a6680bd296e46743fc87e704aa527c39a40bd9cfa38cc01b85bd08fe07ec1f8400381125334000827f00063a0477480370b7202f471b81158486179411740bd800607b437c86fb0112) (ReplayFast.packedGroup 6 0x261c25b897c89cb12cc25a897688ab4f8c17b44438692242220ac38f08290f961378fa2859b41dc11e903280570b3423e83e307ca0f840158443092e126433490ef222244d427285e30b3a201c82b444388aa110c338866b285a164222ad33b082219c422a45899eba16247b3459d8b72010c12493ae8b2b03b46ff42cd8aae12bc208859501ae0b322cac4af082216462aa887a81af0f941f080d68b1f163c2c891590dd6434a2c8c6e90dde436a2c7d0d922c21bb48ab4589885e3e0a2bcc001050913961f183e121de4444217913489c75154a2944dd988a4e2225dc00106ea0d8c1424449872a362a117c965045e2562095c5570aa222c2045c4371ea500ae1f283e10cde199c24b4019897600ac39081d9285a18f41d08d090032009c07281b9028a1122015c4bb0116110c095802b108e0ad44214423878a108a25dc5570975115622a82291c8112ee2aa84571182115431d8e410e420e7c8cf44638aae15d422b84af08220b362aa88c084cf0e3c1a88d38805700ac0ef802b0aaa154c4b5845512b9071e31d942c811715542a989948057216c231887b0e52169401084bb00564bc4a21865f038e0a9a015c3bb072a34e439488430116076c013801926c2038c37b83510b56167401580190b5a009c10782cd06f2099c31e828689770e541a78d3888c7118c42186fd0e5216942ce8021003216b41a8834f10a6083c35a92f10d3e119e83f82312159118e69c83930ac620da230c1ab22fd115e2ab855311511146000938687eb0e7c9ff4117822e0fd2224d42d289e18f481b8449028e09fa1fac87507ea114422ac4c708210fbe0a683ee88a322ec00c802b004e00842b0898e88930e8400c802701ca06640dc412b87ca0f8431f812a87eb26cc1fa887488870f941f084c701af035c24c43f583b20fd2220c0d7126910a60a388408847197c15444218e5e1ec220fc3a1037110561a5934a8827083417e43f58ac622ea1f7c3e107ce1abc27c43db857e0cec363831286171b141a0821521150c16817823b1e6507e62f7821e83d70edc194413182b21afc291412b81be127208bc1d910e9043e0f081dd021e078c42d410f8262132408787270ace1612087c10f07ea0eac08b8889069204ac4168749079a0e0c1bf88c12816223a095c3ab07c60f9ca1294090d7e0c2c45a411787560f8c1f385630702045c4828349079a1ecc8b7942528121afc18589ac822f0e0409884c907560f8c1f0846b060a16942ce80210032009ca05872d03f208342c28565082203a4209866707de045c19882a725e20c0c1de82a904b20db41af8705206e06547168335079a07ac3d9812b22de502446c41eb8ac223e2095c2cf03ce0e041d583db07c238b47c78335079a1ecc3b8916f0f5606fc0e0942502561a2c03281eb056a003c0788920822f045c0e343ef82620f8c1f084c907de11aa209c72d02620f8c1f084c908d616742d6919f0e0606541cd827f0d7110461f283e128910fd646389090ac626e4a0582b51255043e09883e307c213242358021004e0fd439681f90b0a043c2b284110702104c4d088e11212252c079834903423f32209c3ab082620b43a483cd069207844214413a8121c3c4a0864d13350fd61fa841191120acc44b43f58ac62414159894683f31bd41f283e703f10fbe0ca827e863b159c3918584860b0c14098c19102610c2e2b2851c83f306b40fc430587c60f84264846885d309241189096856f159428f427f87c20f9c27a420b8aca16120fcc5690a9d071e0108027038d0646215859d0b4a0f8c0fc820b07c607e41f090df003200840c8842b014610e4091910883f3006401081910856028c1f081f9024609fa14dc26d1f6109fe13f90e7085e449a13fc433085a43c20fcc42b0b4a1674309419187c20f8c0fc9295032219e492341f9832209fc33c81f884ff0f841f1924684eb15ac2a7422f881e257a0fdc38f1a7107e61f183e1253106461f183e103223d547b0842d1ed106461f183e1032210d421d90de83230f8c1f090e70862442208cc98312fa235c25184a11bfd02ee08c83e307ca0f9c05d81ff0b0215dc2168eaf1d62153a05dc3e307c207e40c881fb017507e61f183e10d9212bc0fc419187c60f941f083e7032246242bc854e82330f8c1f283e107ce0464257822f231215ec36480bb0a9d08be1f085810aee3a44747917e845b10f46bd420b8c26444a102c34d24dd0626266818883ff15fc2c085771d963b348bf41fb8b063b8a0fcd45f1dc904660fc8583023107e61f090ef1cea39cc0c841b58aae263a0cfc3ab079906462bd917e83130f841f180a108d504c60f0885c82330f847478e910af245fa075c5bf26cd023e02f808e8123018c01a8ba2811f00d49e2408989a613d2043c6af01d500ce27a941509ed00be02183f2800718043f74001805e000c75a80010d0e0224043915f005e36a40008e8305d6395c9df85dd04fe472422c8457088233ec7688e990066095c031808f25221ff430685b51daa19dc772408780021a1c01780870bb209d42a384f705ce0226248848f0111021e000868706ea0d8c04382e7092206d2043c0011d060d8c1b893d6805f0004741836306e206940178455265900be0438003005e3ae2043c1a500023a0c1b1837108b61d94a17402f8006021c0178ec4810f50dc000402f834a))) (q (ReplayFast.packedGroup 6 0xdc477c86ef27c23b9478e86df1baa165c0ff405b833a344c02d8ef9030207bc0478eb12636000470d8e6d006a1bbc78e85d51d2210f42e78f090b0e05e46f5805f01d5016e0c0808f1d62181402d836b06e23b948f284270659023e00c818103de067473680011c361bec1ba86f906c60dc40478ef90bf216c42e485cb0b8e495478e93ef1e120a1416a826f1825023e20681811cda000470d819d1a26092c01a86f90a820dac37b83710a8e10dc2dd81ad1bd60cb4047874d238e47fc0eb81fc835b060419393e083030c0c73680011c360674689824b006a0dac37b83711c8e0cac194905b1d624b443c591c7001a3c7477281d70a1e07f49b185bb1df1016e73680011c360674689824b006a0dac37b837100b60c0c0d681cb1c8e0ca40c080811d624b443c591c7001a3c74772936303ae394477c41cb80b639b40008e1b033a344c12580350df61be42a0836b0dee01ec041807f044a08840e58eb1081209ec77c84370bc62f9c5d58b650322493a13dce6d0002386c0ce8d1304960d8c1b885c90b96495478e93ef05aa2ef20d6c36b06e23c6a02dce6d0002386c0ce8d13049615042a3805b010601fc7588deb035a3c7c2938bce835b1be437b8daa80b7016c78f81ad1b5e3ac20d6c05b1e3e391c73680011c360674689824b0df61bdc2f881ad0f2209ec9d3828f1bd601e46c6829927823c520d6ce470be2016c78f8e6d0002386c0ce8d13049600d437c86f70f8a3b940d68f1d001a1df4086827b274e37ac03c850f1b1a1b9c14c85fb1e2906b637a86f71baa4acc6b184df1d22525477c405b9cda000470d819d1a26092c01a8e4700b6200c049419d9cda3b940d683e304fe000470d824506c61bd41b8854707c23c7417c83e7263a06745e284f9243d0f9e37c836b0dee0dc419583290bea51321f0c0010df20d8c37a837107c10f8e0008e1b0df21bd416782d51cfe3c7213fc1ad1dca00041b186f90dea0dc413f83e18b92115473f427f9ac63c7c73686eb1e3908be5dc833f177506b67368ee503ae06b20ffd26b09de0bda0ebc0011c361bd416782d505a63c748a58dc0835b3be477281ad258e3ac42f180011c3616ec736824503ae4a747488043085e4e3c0fe41d79df239b43778f1c835b4f8477c41898b2e1b72095c36b06e21afc195920e823f134c29484f2823306e427a84f700a217542468406822f00641de825b058645ec67081b11c123984016911f1d7d043e02b868727364e12077c24904da1ce2069c0190192034a05dc0190ba6523a015c01901de026a013c02700563eac23f8fa68057120c24290e6804f44a47d8848121e500861aa83cc803300ac08b8019021e02ec01080270056045c0ec8442821f02ec0158117004204ac013c0270a5a053413f40bb804e075c05d802b022e0f84a12882b0f5a047c08c879508c5008635f8189004202ec3628955021e25320c8c7d522e2480a0c4c02707c605e4291852d004200ac08b81890aa225fa0c4c02707c605e4291852d0056045c087855112a1043e015811703ae02ec1be872b0aae12d445681d910cd035e1a693a0804f008405d802b022e06b40eb802711ae236449b85550322233c46f83ef0a75009e01081d7017600ac08b8027284a4fcc413882b0fc21eb408785570aea047c28084a301ae22b208fc0bb0056045c0eb942510561eb401085750aaa12bc955841110f5043e0878870804f009c4388027021f00ac08b8557021d009e36180ba804300ac08b81ff045e00840c485370c9100860d6802b0ae2219c0138021035a041c0158607023e11840f2422f805606b430383e107ce08bc0f2890b0056045c221c55110d907fe260802b022e0f841f389891216115a08cc02b022e0764095410f83b222d205dc881017600ac08b83e107ce043c4858557118d043e05d802b0c92045a05dc9831342075c0d688e10056045c25a88810aea07643f888c70e920e0422194a28057043c01580ba821f043c2c0862e81771a2c05d8982805716942d6810f0a5e1b7434581ad00560f8c05d81ff11ae260436193f312fa04642529122835b19440d681170a6a043a0d6c557035912de25a872a835b19442b984b7039a06b40eb88c70aaa230437a917f0ada22d449b83ef113519460e681d50256045a327c3811d2518be087852f005618ba117c5310311075e0eb868b022e181c0eb83e107ce08bc4858698845f045c0eb86490ca1075e30389590322193c4b8868f022e14bc4b286c303ae23541fc88270fc208bc28041d78d1e045c0eb86508d1f181c34786998aae228a327c64f096d1a3e0ec86508d1714e408746518c0e216a327c607021e14e405d89588c5f159c31744b78032045a06bc4af01ae12da098c77122de459c0989424823f00ac08f464b8ace1c5a324c9890256130c06b419f8702067a317c71d0e2e0f04371462987821c72224c3bb0891189e06a82828c4b1c948fe46159a6208d412790a68c0f078c08b81db0aaa155c22b9361118117be12b824d1e6917b665585c1848a092411890848b6f000470145ab800249da2bcc3750af10726219843f1ea1047e08f81c91d82129c6b8411f80560f8c752811f1d291396123823104923cf2015c4e50056078408b4591a04608ec79444e58056045c08780bb0a722172015c02b09ca154c43044e58056076422b44b789ca) (q (ReplayFast.packedGroup 6 0x91c47d415b80d2045648e8249173901a60008114806f000401b92c50cd201a408ad0571c0e338c6fd8d231c1e095447d406984da34fc669873d1a6500de000804301de00dc7058ee90e7a3a8201bc0ef000209bc7038dfb087e09542da91d28063001c0cd805b000200c401b80ef00d2381c1378ee881df0004671826f1a0501a602d819b000e00c401b8043000210fc0348e0b0b7600d408a820280d3010c21f80010b6a09bc9528def26ea19fc0e28d5c808716ac75e4037881a000402180ef20ae33dc12480350f7a1df408680371c5607bc98d85d500d103be01880ef038a19fa077c043000200bc0468ce304924a9466b837506d60a8c2c68ce6811b10fc12a8b9c8087010c01880010df61bdc7038ee919fe16fc1238035241a1e04402879b057a0ae41e4828f011a11f498a93c71dd90236028802f080a02346bc811324c102361498e330b0e3b44294925e808700c4017854b0936030c0218eb91dd234fc2418a1905a219fa021c0310186152c24d802f008603bc124808d1a0624c4669408d887e0232077c0011c16338c6918483087e3082061c001018607fc70540c384de09b46a1408d8cfe0b4450b4043881a000482b8cf71a6e0924a5e877d021a00dc71581ef2636175419086e91d8900de030875c806300bc00086fb0df21bd42e892c50c8a19a493d80370062415c69b8ec11c560a54077403186ea0dac1528043047a00c2021c00119ce37bc71d87891a4d00c600085e5008602346718e0f1a4610fc14a8031032502362dd826d035a334a021cb9d172e10fc14a8d06806f00047038cff1a7e3bb471984e504da1e5a017c00106ea0d8c14192c50af1001e0cd800704f6016a003c00700b6000437d86f5006e415c73a80430b8a09243348ec10bbe02340618fb30b3a1fe423e919d238e191401781fd0b9e137c6588ec48187069c73a408d8002415c1248e75008609a43de91c70ff2069c7d940378342016c003815b087200dc04686691a0d02360008ce30492010c2dc86fb0dea177c7d9859d0ff211f48ce91c7005e030c0fe82690c8a173c3508d0a806f016c003815b03ae10e4000854b0a82151c01b8255044a19a47078fb302c61ff49a992910c0a02342db805f084e3712112c05b03ae1cf412a84390cd2207c9528ea483af10e4000837506d61bdc0eb8def19ce09245f3873d0cd2389c1508e3a83af10e42dc800106ea0dac11e8669054a2eac14a8e0f1a0e010c08a41ad887e067601a811482b700046fb85bb034233bc21f8035022a1cf41128e22800f066c02d800106ea0d8c14280071bee39f4740826f04922e7473e815b27d1001e2a58497033600040ce81d70bb609fc176832720ae3b140d6800727bd0c9e00c82ed00021bec37c847f087206b44ba867f1c2616c42fd86e91c2d0bb600c800106ea0d8c14286fb0df2381c75c826f08fe308448d842d0cfe51ec2d8427f8032152c24b800106ea0d8c14286fb0df217742d8827f1c0e3ae4137847f123509fe0f785e10bca0bb4715847f12e9075e0cd819d0a96125c000837506c60a1413f81d70bc21794176832108fe30841378e1727f637ba190cec927f638aa176c43927be4fa4a4e8ec884ff016c0cd827b82b63b420ebc54b092e00041ba8363050a075c21c81a7a7d210f40d38cf683af16f400081ad20ae11fc61082711a46075c12a8ce3023a29ba0ebc0010dea18349d787f9008246746c883ed05da137c35b41ad8b7a010c1379488833b000437a8ebd1c163ba402185c5049210e40ce81ad267e1fe48ce91c7005e07f426f82cf0d6d06b62f085e500164fec71b419d80323ba400086fb0df2176c780819d0bba17942d881ef1c6d06760008e0b0b8a010c99f87f9233a471c01786a103f9066e00c805b00021bec1ba854b0df20d8c0ce81ef0bf216c4339928d0b9619b433c8285092e06b40cd81d704f6056c76a427b800209ec0ad8e0284f709bc5ce8c21048e11fc2428cf7251e34da0ebc15b1cf1066e2a5849703ae39d4740827b251e066c2418d2e84f74fb4112d2a51ce1075e00c854b092e1be437d81ef0b6216cc9fd81d71d7a3b1476486891d82000482b81e707ba185c2f3873710021df494590511a6e091c9478cf683af10b421d81d71a0647a475041d788fe066c0ad8cfa833700041b1854703364a3c27c81b903ae09bc0ffc2711a45075e000837106c60bfc37a8adf184e30b49118c14835b00640ce85f900b60dd4336836b05524c9c03a8679254a1be437d81ef0b62172c0ad8ed90d92000475a8e991c0633ec73c8043048e058a0cec05b033a19b433c815b0ce64bb49bd80bd86ea0dac152800106c60a1405e8ed9035a3ad421d8cfa835b075c2db826f035a244471b41d7973a06b42db40bd8002388c7408cef1bee3a1413780bc833b016c0ad819c835b08c41238ce6833b016c0ce81ad0397151c2a0851d00020dd41b1836b0cda19cc15282851c5e072c0eb81ff052a2eac5d7840f176107fe0008e0f04de3bf20ebc00103ad072e00081cb03af08c470141cb97422e742078ba4835b00041ba836306d637ec713866d0ce60a9475282851d420a541378231172d06762a085471ac60674190815b0a3d067637c86f7030317d436e408f854a244202dcee5034a016c736808f1ac63c7c3758f1d07c23b92047ce6d00021be41b186f50dee) (ReplayFast.packedGroup 6 0x3992071c01b0022038a168ccd1037d0af6161942a85770b0c1a682fa8573190c47942a184c618c209ec13d03710a2e8b9920284ff17248d141ff83fe1c6a13ec6d50d9e010a13dd169033d02ee12d91ad0546462c05d828284f315ac38b427387361c12136c5670e3607fc38e422784f209f41bc4225813e026401642038d0e48ac24f41ff8bf6467c30c805a83af01f48dd41cb8c3217f4021405d80ba19520e2c3710dea0d8c00082f70d7506f62b2828c835b05ac0ba80d2803300647a441a780322db20cec0192069066e00c893281f7006407d4169803230c20b1c0190dad057600c82ba82b70064a47414b803250a2099c019101504ae00c814a822b0064a3240f9803251a207bc01928e903be00c9462818f006406340c5803240aa060c01924a1024e00c923e811f0064900406980321c1a02dc01923f5010e00c85b0805b00640164037a372168423d403180623f642519116806312842528fd0801b01dc96d400786e21bdc1b58007001a023c018803701f2010c0ae81a3123a024c6224037a0b60ca40604031806203e40038043011e003402d8037034624740e28069087e03da034c37106d60cac0b48cea80b70034003808f008603e40ae805b0dda024c077405b800e023c021800d034603e40ae8d0f087a024c74640379c5610fc954403181f2023c00680430c12001c02d83750df20dac15180c5022a00c46b082971c7619c4795850b006d00c637c8293006219c4795850b00d104560038043011e057437a8bb5001a016c2aa8581176503be725843d034633aa062c37506d60a8c0ae86f5018a056c9d6858101de2ecc2aa8bb481df0a4c0188d690ce210e46b840c5818a1bbc9ca40c59cce1ba47354093805e016c006857d000e00041b1837102b619dc17c819901262e645e180c30922154c5df408f80b6001c021800d254a1824000836306e2023c6b780f9123a13742be815b05f2031437a80ee81f3016c0038043001a18240478d6f0dea2f942c0947881df2f142aa8bc2818b0664049408f83460032030c04b080900d68d2832d044d00360068043000e00d437c85410dee151c8ff93a8806b4a94006c043000e016c0ae80c501de04547178e57001a33ec00083750a960d8c2a083710a8e10f47018edd1cf2175432986770b160bdc6d48ed505160c5416982731731003667d800106e20d8c34b82f902ba10dc7018e99006a023c00680610efa416c08690031bb503be02180c5000233ec7018e2f0b760672075c5e510210316003804303160dac1b88329275202f62a086f70a8e36bc9f240918d6e49a427a408f9cae0b5476e406399ca0cc2030c37106d60cac72b8e2f1dc208cc942404380c2001c02d800106ea152c37c83630dea018c0488e7f011e19e43398285017a031402180930eca125c07590571ca60b5476240eb81d603bc21d8e4b05aa3a22077c6f517ca2e7434f826f1e0103ae0008df71c1610ec23f8bda808700041ba8363050a2ef45cc8043087610d4075826f1bee4bb46fd40eb9d024bb475040c5817a00046758ce301de031468540bd800202f4675824519c502f6000824704a237ca047c05b000e1bd437c80911cfe023c2e585c70cda19e407592a5017903ae000837506c60a149f5854709e6000476a8e030dea09bc6098b9d19620914733408f80321bec37c808e8123006400086fb0df20d8c1b882f924aa0f84047c08f1d4616c42fc85f50cf23adc0e5813319e5023e2d3861280c70184003854106d60dc42a3818b034606540478045023a4d941948d630a423e1c0008da91c063a646ed8e2f1dc2018c40e408f80020dc4003836305ee016c1ba854b0a8e0a0c33980c3011e02442e184f501d617240498c13182e0fac73c40938002024a075c54709ea1bd4000837106c60bdc37c86bb0cf203ac049c0931be6384c16b8d9081d7304c4898ea30d91024e91282d505b23662048c5470a82152c8de837506c60004141805b0186023c2e18adf09ea52ba047c6790935018e12282311c3d0186003805b27aa00047038e5b048a0d8c1b88cff006a018c17c8ef105aa00345de877d021a018404792a509b9023e0008e07005e2e64137826d02c5018667f80011c0e396c1228e3300c2024c07c8ef51dda069c338809080c7000467f8e071cb6091403181d71d7206b49528e33034e04ac77a40638002381c67f8e5b048a3a740ff806311e2023c0cd8e7d037a36b40758ef5030a4c22075c0190002381c01a86fb0df2180c2d885cf01d63ba2047c0011c0e396c122837506d638cc0958ef5265217ec0478eec83af0dac1b881d7254a069c19541d79cb61d040d38e331dea0c240eb41ff89ba056c76841d78002381c72d824506ea0dac10986711dda0a945d341ad88763b440ad8e7c834f1be41b586f706e2416c30083290dbd066e00086f906c61bd41b886530baa0bdc35a41639a7e4b147744007800e058c02d41938002092411e8dee82c70f5c2c1925e82b71be437a85d5282d045667d843f1d69024648e8eb919fe10d474e408d849208c471940078342001a034cd71086635b201bce331c4e10cc71540318a9615042a382932951001e003802f0336016c0008031006e01a404890571c0e02346714091822a3ae47748cff1d3a16fc1238435012101a601b802f258a19a4034815b1d7233fc69f8e9d1dda)))) (q (q (ReplayFast.packedGroup 6 0xbc61d682f0845b10e411645dd82f23c5a07ac00101e90f7639083dc837b14a40de4327878a0c9a043c39b010d17062e4926a82d30d9c0b445bf80024e4a2dbc6f51a2906de1cc81b68b630d9496945ad834a4cda155c5c7055516ae2e38d4c8b4b0e7c319416986ea05a2241c28103d60e846df41eb8502155c0f585a50f661dc48b784830aae2b3c140935b0e422b522d2c63b0e4238e456a8ef71581120e26981eb07520a040df81c102b2120c35583ff0b3b14b427944838aae0a04443804d1596169456a859d10561eb407c84828b4b0a042ab85a5157e480c56545a58ad6221c2d28713254516962b591ef054209f22cec0ed110e50cc3238acb01e62afc153863b098e03e4466867e83d70a040f58d0889bb15ac13e871a83d7155c1408229157a1ec4560838507520d741ad863b0e061a5c1a294a305a21ecc3db87b902b21dc43a287ad09ba2b3c0f588e50de6441456144dd8502155c44380f91596120e56384b50ae907fe2b58395077607fa233c2cb0d2907fe39281ff0c4911560a3841e87ab15d48f9935a86f73a9c3d9433987420a563908d088503155450585550aae0764569426d84b63f020f5c557074207ac56a85510aae0e845668ac9110e0e6c1e4835f06a618b49b587210d56023c32d833083d70e6c1d0893715810356391826c81630e7c32193f48053036468c40178b3a00a400b4025852a3f7c14990aa802f16740f6802525360a1c1cf839d07aa120c05880d9002d02c622a83d4804b00942ce80d5016106d637a8d9281ab07c40f6863d01aa16ac1ea81b50ac625120dac63d03da07c42d582b3120618f426e40d590920acc41f40b18b3a02c431e89690ac6227c06a8856816316740f881ed050616741cf8969072e253c2cf81ef0b5e07b435a869f11da07ac18286730342170419c40258b3a00940588857067623440f781f103da0a040da8282850307b40f885ab113e0dec1408563101a25a21bdc33b11a207bc94d81b586b634d41e1896c81631674014c1df03b602c2012c59d03da0dec23380250afa158c481402583da07c400fc5ab110d005e00b801f005200942b081b488cf20fc1bdc1ed06f615f41e1887710fa0e0c2d288390ac60734419437b83e207b42d5846706f60e0494d863d07a9119e0f681f10b560cec23388830afa158c46e446783da07c42d583c30b4a07b4461857d08cd16ae1ce86268b4b07bc0f6859507ca0d6c19a8239048a4a6c2f68673206516760f7809b122e238c1598845121a0cec1e188cb125216742ca83e5077a0cf448a43e587ca528a2cec1d90b3916560f781f1054a0a8c32385948b3b0dfc1c0888a859b07bc16682310492429a2c8c1ef03da16362c88231048e3cda221c44301350f0e0f781f1078515f61cf880c8af30e7c31e929a8ae31c8431e942c8a97065c64a4527867e23aa287c1ef03e61afc36286c312a6258c0bc83bd066513be33582a687870f141e144e58aae15744d14483890613762b183d48907078443b44678ac626da22ac56310ed0f8e2b383e2884f159ca2343e58f661dc48b783ce87ab22f42aa83d5116d0f8e393831a87ab078441942f182c20bc21e9c6c702c2406a1e7ce351c2a50ca1e1c65f05490e4e2b285290b090cee0f781f10786120a16ccfe120320b64802430b8136215a135ce5d033d026e04d83b907760cec1358351013616bc1dd83b70b4e1b7c1c983b903de0f4c1e7830b11c50f4e0f781ed11ce1b141a0908b0462410a1e7c2af08ad0e4e04d83b7122a23ac1db83b9055e24b2135c09b07720eec135833b92522524157890684d7026c0ef83b70776169c2d781ed0dbe0f3c427885504d6211214ac297052a3f22135c6c5070a0cec3d7826b2085064e26089388137026c0c9839303be167c2d786f50d6a07b4213884f1c2607dc41f439383da064c2cf85af01361bd435a83e31c2607bca488e3e8327026c1b186f503e607b41a882f7029a35aa046c1ef03da064c0468e06813707c40f9809b072a11520f5c1ef03da119a04dc3d3013607ac49383930ac6222a0f5c3d303d6026e0f8801f03e60de40d584dd013507ae1ea839307a607ac26e81ed04e20f92244c2710911137600b8025023a0382244c26f1f410f4e0f5848908ae0e3c1e984e50726005c01284dc89cb167c2d786b503de07b447183e30609137613884dd03be038226ec1ef03da09bc2c882391f29128e79a823b206512260f881f308ab0de40ef8454882307bc0f6922c83d700e40f5918c860b1044182448382060a8a231d029047a419219cc1ef03da0ce2166c1ef03da0b32230c439275d0ce6839823d205d07ae1c7845707a60f54230846303be07b4422818b03ee07ac42a83392089118e22b83d303da07bc2f681f10e02199c15281df25b911860ef884e88af077c41f4455802e007c01281ab01c2026a221c1f103e60e4494d928706f1109e43b869f109d104612382311e8102c61c8801703e207b401280b125350fbe244854e83d707bc0f981ea87db0ad442243eb8636131431d942087cf471482743e392261a7c49343e186b60ca21eec62b07ba1c7429f919f06be18821eec35b233d0cc60b191e686571b5413c43278cbe1c7a190c6af272d0c5654e86c514b1056e154815b05450bb62aa89f085af0b5c176825304a23cba176c2d7207a095479442d7848a) (q (ReplayFast.packedGroup 6 0x54c29584f687bf0f441d884a3135e26ac1d0855307bd128e2aa845c864f1b64193445d8952076443943df852a262a1d8c4a91172155445f8551115e154c45383b107a222cc1ef88a109ba22ac31d80f91c72229425b8898876312a445c88c508ba22141e888b30ad6155445f87212886225445584a91172155445f83d111660ec425984b50aa2229c45280f9115d11760e8883487bf077c41a43d187a212a445c8555117e0f7c450855326c2229a1efc3df08ba1f7c280850302b21afc1e884a91172155445f8551115e154c45384fd0c621b1c14a936b0e4222741ae835b06be1aac3528719066618b4049445d89520f4445c8555117e13f43d984a3110a117431844a387a212a445c8551115e154c4538555117e137425183a9113a021c773889887a312a40ec887307a207642a9885e87a307641e885270aaa21e2293c4a910e50f460ed83a10a4e073446983d1052a25ba1e8c3df07a1149e2d383a1052a123a26ec37d06fe2264367888c88bb1c8467485a50d46225210ac45d08be444a09cc215027112a629384dc87630ec4254468988ea010a318c8c50b4e22ca2dbc72d0f61149e0ea85268af34c848dd45278d1215e4293459f8aca18c22bcc55d0af20ea40f0886b0a6a13141f1887f0b3e21bc1c9872d0ac621e22bcc5790b6d1b5e095802d080213d2367c6af23091b3602887f28d9749f48dd85970022101a364c407023d1a6e393927d27b61a6a360c60106011aee202840300224e7a351c2b111191a6e32d864a8d23166423d468b880a100c00892fa8d13078441d44a981e612a22f3c36906c203522dbc1e110bd16be39685848b4f0eac2cfc3df0d863744a04459585860d343cc44a987be12a40e04591a2ca023a2bcc5610a4f07740f088348a1f0e0ca5144e58db2148a26ec1e303c22162251c3df02c2140c3f2877b11c9123e46281d910fd0f461e887e326b5118e2b69402801b180400642e985d2118a221c6a9008509de49a81530732380413b82f6882338e43578924847f434c7c1823f214d013e12d835d05920a148c5804f00590fb61f69101086244721f6c43d086e43921e8c6c30a01064e1fb8537028e242c0c992c309ae135407b80cd044a0f0e307847286774bbc6b94331891e472a185c233200d0b361668f47046a40ea166c233047e3cb213ed0290496420a029c0530ebd02ee2e7861b0085005e00b80ba8493005c2f341ff802e07fa122c01709b9089e00b8330844b005c11241ad802e06b20e5c017039507ce00b827c81ab005c06a4117802e045a069c01701a5000e00b800283e3005c7514019802e00620f7c0170d21067600b819c8337005c0cd4163802e058a0f6c0170b6d052e00b814a8267005c099412b802e04aa08ac017022903e600b80f881ef005c07b40ef802e03ba063c017018d026e00b87ee811f005c0474069802e01a202dc01700b5010e00b8042805b005c016408d844e083200fc06b25a9005e2ca808d03be005c04d894e802f007c0f68017048a167c2d781f305ee0be40a2814d0d661cbc39684e5113d007e1ad8363088607bc00f81ed002e17b412281f10cda0a94344409b811a07bc00f81ed002e17b42d3859f0c2602841a38590811b1a2c1854017802e02342ca8856802f169c2cf80170c2602840d28411003d005e2ca808d002e0d3404d83c30a1d026e4a985a70b5e25b436f86c50136007c0f782310492429204dc01f03de07b483a823d2061005e00f808d0b2a005c157892f078625b413483ed067623442938352811b091400f809b07220b3494d867301190b3612283d10885064e0c985451c210916122857907da169c2cf801f059a184c050801f03de128c118868f848e3d0a251c01f03de07b4251445784763cd21f6c09b003e0fb442b42458d1e007c0f781ed08ae1a6c11c824520651a6e00f81ef03da4114118908c8d3308e41228f268b2b165400f4689803e143c2cac2b5002d143e00f892f055e005a22bc457003e005c15a82af078624ba22bc335003e169c2cf8017059a0ad415786090c2625a44b68857125e0cec468850f07f2209c3a2855b0abe1bc44b0895b0d2e20f422b4527877a165222bc69f129d007e00f84570d161a2200fc699003e23b42bc809a803f20fc46481ef003e1a6c48380170562239c1f28595077a149a34dc01705620f0c473401f83e207b41bf8381003e238a34cc69903b220fa34cc9030ac6221a347c09b0d1709a400b468991c623b4158883f0676239a32ad44b0caa428411a8f7c8cab093c11b8f3e8ca30e6c35c454386d2150c38e44e3a8a6138c89a843d1ee118ce6ad908d208a08d47a746158c2a34c4819824320ed06fe8b787710c6606fa324c2151f9118cea0e83f88c63134c29485208c331d0498644518d061864342404980ea01242eb84508c5f0b24a1e4627835615ac26992fd0f2918961d087088c2f17242e387028c0f0bac9d245e7835e031c70445dd9d06127a05dc3bd04b60a8c11086f5073e02ec06381af1d7502ee1cf86f5077a096c70491dd0175120e2b585dc83d7154c0f58ac903b228020f5c5510aae07ac56681d9140907ae0f58429050207ac1d083a909061abc0ec89f513f20a541bf8345141a528c3d987b90ee245bc3d681c1286615d42f0c4a51405071637c81c4844f000411343eb8e5a0faa190c52d0641) (ReplayFast.packedGroup 6 0x1bdc13a47bb8b8e3a7a3dbc41b0bea148a096c36d025a03023dac56b1a591ebe26c82108f57166c8c8479b851219fc12f93c08f331b6c197479789b21b7a3c4c6011da5011e025804709e91e060398077280518be369804284fb136413e446784fe148a166d2a5253e0cba0bec17d0c5d09f636984668123024427b42578f020b3413e423f847e095c7a7824321191e1e9f3851c8f0b1a0c22886648f030b3479d423984723d0a13cc3dd03e6010c32d827887130e241c38b248eff19dca2e814a8efb15aca21477b829a0bd2316c25f0c591176269851d01024a820f6c45d03d9036e06d804c8ecf279425a89e8864f15ac19347658aaa155c592475d8aae1b062a88b1e8adb4d7c143417382e615b493986c10a3d1d6e3a68a648eb30ff4237475580964bfa3a6c55d138d1c1e1ad93828de306bc4c94151a5ea06a206fc707019e00b206dc39d01be15ac3a684d302a210a42968795028e120c39581b901961bc4951851f001a10740d480db06a51d4e515920314c51d3e84a830721791d3606f85710e511d2e0cc841e86870ea49ab433786860cdc4fc434386860cf451e47458cf2361a39fd0d9034a45420a9d27118d61a7463340df82a6037c39ac5531505054e39a874502a61cfc06f81cd0aa6290c53c89e71dee0df42b783450f6638342528eaa8e8b037c93c473f81be154c530473d94720644545473b94ca156c535472b8e561e5206dc39d028a3d1406d4739953e156c54947378c42010a39ac0df24111caea0a8c1a8e4b0b0c19940df8e4a4614420915f01bd1c964208573033210a40b787248e0f1c1c01647298aaa154454847258e661adc38ed23722a1102636d86d30811095e12b823e8e3701f429142e380020b8a045cf6b045a022c86e47179d064e942794589806e153a1f6c3ed0b111c461ff84f28e0f03049aa469589b21a52380c17901ad1bfe3f8874926ad1bc60bb86f081b706e406580da8b5318f48c545a188f616a42d086de8c4b18f431246fd84b60a0a379c5510aa62e2a09dc53102751bc60b6802c866f0cdc4fd46e78d2e36fa347c68f20650ede1db90208dc704cc11182a68d9f058c10d46b98442463a351c5510aa632d206dc0db005919260948167001f49d400746318aae154c59c46059cba193a299c4d10cfd095e12b8e28897f12fc2998b668b4f1be48ee41bf96ae1f545a1400f837e003a2a1c1bf0e75149e2bf8f7a89f3160c2bf90fa87b318fc62d40df81be34621ddc55716a90ae68b783f90d7e1dc471e8159065e088467a82c901b9013e0a5804e80d30ae454a806909f10ae603489ed03770734026406980d20ae4293857100d2149ca05904d00d2149c15c81bb0e4a0eec1ec8a34877701a415c85270e4a0eea293c527152a0ae42138a3503c6299c1598a068a4f155454b43d98cbe150c1e291932846086c37b83910f9233b21ddc28f03760e441dd83d9140e2a1c085834f01e6295c6a4864880d3287c2d381db00d2299c50f82b903760ac451a842703c901a629382b900d2013454a45278c0a2a5a15cca99057228d40c88a8685732a6431886a30572149c1d0863d0afa1894734918a85730ae450f8527074214042d342b98a4e096c15c940b255a49e454a4631953218c4351ca1f0a4e076c2d34631952e2a64293826d0abe29f2315c3830a574d148b48e928a4f149c533862b0a56287a315c605152e2744a058557152918162b189d08b4f299c295c2b5140d149e4e88563152e149c39789d114920e1c1dc8ed714ae0e54810452793a2158c54b8503872a140639783511cf513e60ea89ec89bb1cbc20a44b784b63432254c72107e9128e2b5835b06c21c74a38824488ab15ac26986f50e06467c355835b06c20914a37871c83ff175420141bf837e155c0ff43df811e1c0a0dfc4a907be259c22a89b503fe0e041d581bf066a128c168819f1c1a05643d986470ee245bc71a9425281215742b1856101da1afc36289a9134a26c44c889570a5a148c4ce9203128612ce8c780f92549128e0df833509520f7c4b38455136a128c0ff41bf89520f7c4b38455136a07fc4808349037e128e25187b3033d128e25488db07be259c22a89b5075607fc8b794252812157435f86c5135226947618956837f12a41ef896712020d2422a89b503fe0e041d582d1033e38340ac87b30c8e45bca1294090aba158c2b086bf0d8a26a44d289b11322255c29681bf0a464a9461186051bd20a840474455895211541ef896688ab12a422a89b10e420fd449182b51201123e1c0816105a1117630d919e87bb195c1ee44558ac607fa1efc4a907bd0976057802c8287097c12e915c827b0e8420f813d028600b21e8c17701ba061420f43b18b9e1ae206ec0cd01ba00b20c9c4c1032507fe22a855503fe0ec40ed84b683ff11540ff83b107a207340ec855110de21e4435815308ba20ec428837d294638343d987b90ee21eb471a8575094a219222ec86b02a60d14428445588ba0ec21efc1df10e5054e26984b30d5e38e40a98935258a13e20ffc3b107a212a425183df136226a44da84a903fe259c2b585710e42510c49182b112850f7e1d8855107be076443543df87620f7c2a984a309ba11544cb8721285a513c315808f0657196c195445587be0ec425184dd091e1bd4313845489bb076443c44b783b22162259c4d30d5e))) (q (ReplayFast.packedGroup 6 0x180c15340d3835a07644268b3b171a034c433833f1e1e213405c886506560bc465d40d3817207644268b3b010e210a05cc1df03a202e406981d915ce131c60c8c1f068a0df45b88135187620d477b886104d6383460e87b302f21afc32387711c6a15740768c350a5a30cc29181910966303a09ac19f1079034e60f884d185502e60ef80b904f202e4634813501a6131c0cf8c7903b22c2c14f8f071e250a7e05c813518d2034c263819f03b22c2c41f8c3f18f20e2c41d82d107ca056411082c910c5034e634884d18dd02e60ef81d101723c1c09a80d3170a31f41d682bf053e18ec263819f194e1b14386876d104e328c3d4852d09a603e4188871104260d4c5eb85050bda07dc5289042853f034c0d6c1d902030f3459140d3826a076405c80d3098e067c08088451e0e0ad43828bd1053e3012080c1350172034c2638101033f18ec39083dd052a0f7c1ad865b0e3217d433d41018562040405c8c47106a2de2080c87118c5034e433884d171a20d41ed8865048a32ea05cc1d1055e04d40cf8c4d077a1c7c31d84c717ae07dc355850501721af40d682c901a6040411082a70546196432e835f011e36fa35ed05717ae18ec24f8c5b1932322c3058f9d0cda4bb47cf84a11f2d02e682b8bd70c7602e4138849f18b63264645860b20e219b497690790942414a282c5050d791aae38186810d561a94099471f833e0b741e6c561192503a684080e8870b208c8dc40e981d204ac680419f879a0abc16e81350e3e18ec42784c7068a0e140cf826b05a238343d986bf02b2191c3b882c91c6a034c076801104121ae45d9887b18b91c7e42682b517dd0f3609a8227079a329a157c2b1055e2f5a1f0c35d07c10b26164814128190b760ec8849164504d60ef81d90e3e3c1c09a8c6918ca2c2c16e8c3f0f4631e4362826b04f11e8e38587210efa21541788c7485bb0ac4634413583a20e1438f8f0703b21fe44358c9d194e2e145918c7d0d4204d415f86c505ba36ec3d1486b8ff21c7c0ec884510fe21dc41a855d1909211658b8ab7106a2d6a3fcc1d910d621bc38f81d9109221fc43987f9108921ce2ae8c8507b6331238fc8730e3e31a2439c1d110de0764439863b10ea21ac43c8345109221f443fc55d171d21f62638385033e38343d986470ee219fc71a855d21aa32fc5fd887b894a3baa43ccb5b10ef157466448758d9e2112439c873193a15646494873909a21a2438c2b1194d21be0ec82b110d521b6434885710d732742ae8b2290d3210c59d486798fa21346414865994e213465e48638c76131c0694705909e2e12113c72107ba089c3824401856a0ac45d940d381a61002430cc19126e30da42fc4c30a6e2d9a42ec159068a0b42200c49f0936100423b802c8e231aac388483b868a20ea42dd323066520fe63c819118e10a2e2ac8b4c84b30a2c41f42498f4a0d6412c824890af158442b485983a22de41598b6a90af076457d82b315a1215663c8ce916f9214e15a8bd0853f0df47ff8021053e0f92428c3dd00b6086a427c2b516d521362b0884c879b0ad4602437b86f60f32426c1d915ce212615a8ad084f307445be424587ba1c844048279048a07cc3529210908f1034238484598be157457d483d8aba30d2382c3dd0e420f7c0478635107a0452195c72106561c12421c55d196d1c7e15a8bc284930e7c12442078782476c9e982070e3d04fe09f81490059202629684d310110a36296828c90830cfc247483fa9460f341d38b78907b058c836483b86922f0a06ac39b01a900861d486c5067e4fcca1280ed104e20b415387a90e92084c010831086af058c1ab482b905649f241cd1cb23da1a1241bc115233d20d67858ef68d9f1c84367483382c61c7a302c6c50c0920c61cf87091c7239ba417c4070026004401b482b83ae208e2fe881fa54a0a9a113c5970cb6089a40ecaf305622b7a40dc26100591b3e1ee865f0d9e18d430b867c90330f7439086cf0c6a467a124c2851b661c220d3c24720dd031e37b83c519c2096c1cb8423282203f412480c728fe069a408c2610ff5203e1b6835f05f5203637a8d29022d202e2b089c6837f357c0df4809a8e61152402c37f06fa2842401c669003120068f78819054d1fee1de9244809f000402747f98e421df200bc017022616a23fbce5926891fd631c893e840f17fc66c41558d62055410347ef9692480c55d462793ae02fc512448f875a123a208c39b08210f5e37b8626811b174c04642ef80824ce216bc3d705ad04662a2811884f31c8413c42e385de0b8a10ac44704290f460b683d084ef0db413b438986fa0e222d4c39f0b5105ee06d806880f301e40bd44618b721182168c3a905a1045e1cb81168fdb0e7c31e87088e0b1c841ee839b01de1c123f3c5570aa62bca132c47904c90e368d783890719013e12d804e8b3b134c2ce47e58ac61f8e4e081911399036e3ec80da8fc328ec4f980f315191f7e2b189d68fb71b948a147d983b6013211dc9f7140628340c889d8847308e4846823b1e9d08e612882388faf28142ae89bc8f9b2a142ae89cc8f933fd41208fe68897472422582848f8f095411d90a68f8b0954123907681d7090407540df83160654a1e80de8f2f1e5c29147bd8bde3e0a1bcc2d51fd1013e110804f00560de23ccc2230f31013e1658223009d13960bc84e484eb) (q (ReplayFast.packedGroup 6 0x1b841408d8704aa1d041298718895b0ef416180d71b36499c11182bb259a371c3468001005603ea10dc399239d07ee10d81fa847f13ac276421b87361c841ee84ad0436214430185f5047e4c2a0fdc1bb0ae606643cc81fb03c91e6632f83c507321e643d181b703711e8e1b685b11bf224d487447998cbe0f1415d82fd101e108c5509025273914ce322853284ab3d3c12a90d2834f1a1c0d3479784724bc42fc871904a609547a7477b90162982392c2230e4903f682b82471ee103262ab81eb158902de13080fd08ee032405b476d8e8234f43a7c6030a451bae12982511efe1bac7c040db81b627c217cc2c30ff6000417c44ed8d0e13b417e4747886a444a38fcf791e4613fc7b04719a2b2447427f901e8e231f146bf47058f8e35da362c36d06be1af692a8c08834f069c7bd45dd90363782221d01109fe4422220c38f0cda4e8c153836d04c617e492a804282ab39340aa844287b343e427f900c873f1e5c28f42dd84b60e5ca3f42af89a638c2133c0d907b102e62a980b903be0abc05c826703b6155c16e432b93aa156c4e742dd8fc6275a157c0b90376077c4f381db26c21b9a06dc55b13d502e62a980db01720ff464882b317d903ce59a8191167d036e2a980f307fa02e406d921b06422cda06dc0db0642076409dc555150103ce05c80f306422e6a079c0b9191d0306161834d036d02e605c85dd07fa01a406081d90775030603482db03b20e6c14a82ae817311042ee83fd037615cc19580b90e66030417581d902161ca429685551fb603cc54540c1872e05ec263863f27f20b749b840b987fa1774220832b0ad63d1435e82eb072e05ec31f93f901b218b405c87f50182131c0f9817702764a8c1cf42eb8aaa155c17546bd86561b140ec872886570cac16d80db055f155c2a88b5103222d0206dc1d901b6154415744418bba0ff40dd85730d7a1c143998c9f0a5a1c4422087648e23042c7ed855501e6326a382c2db0aa2325c0c88ca08d7b0cac35e87650d8b0f5c49a46bd8656327a321c36706b64fe40bd45dd837617741fe439f873e05ea2eec5dd17060acc5b445dd8bba1af432186c50dcf15542ab8ab88d8b076442590628bbb190c2ee46bd8c8615545c346438c8618ec71c86ab03b2036c83146ab8aae154455946438c7638e42a88b80877715541dd45dd8aaa15445c843fd870e0ff42ab8aec87fb076451383878aaa0e1a12ec4d307ae09749884387870e0ff40ef8a3887fb076c210864c84bb15ac37b84d30ef63d140d581d9126a242c06d8e450a9e0ff412e438783760e1c32185dd0d561f9c16d864c8d5715442a981d900d20bc451982db010e3102321cb7b0aa615445b982db16ed0e1e1c385dd8bba155c57e43878642190c1c3864d8aae154457b438786560c841cd81d9028a107c06d8a3b070e28a4161834d1b990e1e1c386e718a9190e1908551189517760ec8a388a0b0e6c68444ad87360a52255c5a31d151006207910880b30bf402c84eb25010f7639087b0879b2c7425a8b18875f1b1c52e43ad8e9e40420ddc1d103750e7e06c863f251200a216dc39b05b50e2e1588ae0870f0cfc3fb42eb85622ba216ec68504be17cc33242db8d5e36fa157c2b114390a860a6828b89a614b427b4279898e036431f85dd0051090e2638ec6845308a47999073048640ba124c35d2625005600a8011030508a61148237049e3d02114d0a3046a3dfa100d34d1ed1070e02a8406835b3dd489f8243213104060cb81a51ebe152a069cc7321b102e60688200806b00d4194401781720e7c069870b0c7a005c06c918500524fe4263918b06ce097c9cc8101255a03bc175935f0c1e33743cd86470bfe17f48ed81d1014204942388d8701da14c45e88b6b03863002080c0b9002e00a431e84c72732015c9d29184802f077c0ec810103b2074400b8ab70ac22e3200bc0b9002e06b440692ad03b2034c13c860505162cea00bc0b903b218f406981ad0afa07d400b8f0703a208a46348b2318fa2e143628387075e0afc12483f88453076413c822901a602e43f6869704b109e658b8561190509661be86c505b62084a1242299616158463741ad845207440d64229845202e431e883104be1fb404780d3076a09646268c93193203cc32687d5095620a425784b10e8e322c25680a10a6e183c423425990ae315c1598bee84930924412422983b221b20d6c8591709034e05c80d303be12a465340d383a2034c05c839f035a0364321918b052a2e546448cc318c6076419f8b5b070209620d6c1ad0452158465e4229895202e20d6c0b903b212a45ad40d383a2034c1c080b9073e08a406c8643052a462c5ca8c63198606b412c422981a606cc1148857002e02e2114ccbd044e21a2069c0d3017208a40ec8d0481a7076459d8b5b0d9e215a05cc27901a602e431d81d915ce38e441e427983a202e4069863b1c724d8415782790aba327213cc2af071609e405c80d305ba0eb4150852b16fd0a861a6817905420ac45bc43ad875a09e43028852875b02e4069834d02f21004150c39b1b7e1a9c356863b02661e64150801885bb0abc05c80d30c7638e443f82790172034c31d8e390aba3314361826b06922fea157c0d326c20b7214fc133004109e605c839b01a60a5431d8e39199207642ae8b5a835b0d2460240d383be0744069413590a2) (ReplayFast.packedGroup 6 0x2d3a061c003070e030c010873b0562155451140c3847e00862ab8003070e008406181d90aa21d741588ae2826b480c5a040c38042000c1c3855100f20ac4532402183b64d8459b4003804204d40dd80c3000607642ab8aa306fe1b9c0ec8087155214ac1ee8aba818700840dd800303be07642ab8aaa804304d400181b70aae00840dc8555010e076406141b9800607640db8557004206e42aa80c28373155c001813503b20c8416d85530c620bc45894021826a000c0ec8557036e00842aa8ae880431ec471c808707ba19a456c802115d506de09a800303b2077c0db80870ec906de001813503b2077c2ab81a706421d920d3cb1105e22c820cdc7710fd215d209ac13503b2000a0c1c41f01de3914929416583761aaa09ac5570269056e1788ad8826b04d40aac55115c504d62ab81350aa20ad45664135969e140c3ae40ef8cbe1c8409a924081870ad4569405fa54a04c2015c38f06a2355a001c00300561bd41cd80c3037603bc0a2841f034237341b2836d00bd04de03883ca81df00ac1cd81bb0a024782061c2c3069a030a06dc5550aae2ba2015c02b009a076c06bc55514d5030e0778e2c805700ac00181bb0e5224d40d081b704ee0b0c1b2805f9a82368c1e5402b879200660dd91e08007000c1a8801900560c8402f855114c9017e00c802b00be0c840f582b500f3154450e405f8186000a015c00306a215cc0dd81e50032065c20f818d034a0d3419a806900be1b84015921900f2035c1e9855118f500ae3d8802b0821017e1a8841f069a06ec02f921900d2036c1788a4e81b70cd4034807901af035c0b082d10aa20dfc50e40d7856a284a03cc1eb05e22f1a02fc3c51c721abc20884fb06da0b1c02884950ba249840ad4019859e000c1a885730376079439484df00f21ccc14081b3032e06340d2834d051e3dec7fe901d00be04a409b8763021a1da400c80d7034e1e5206bc6e100d2454c0b084ff22361d040fc909e803315cc399901d0032059203cc00306a215cc0dd81e5032e069403c872904ba24d2061c3510376486203cc00306a206ec1a680788033407490c8161003101e603c806880ff05841684079a43215541788a5a8033155452d4003800615cc0dd821b1b1e07940a285730376086c0018d8f03ca006420f81b7058e01e4a27942d05ca045406d863280f315cc0dd821b0006363c0f2841f036e00ae1b6836503f5006600185730376086c00c81451b1e079200cc0030ae606ec0dc81a900560c8400c8505261500662b981a900321cbc0f2841f036e01e41b2836d1bc900ae03f80198dea086c1618d9b055213746e6813d03c9000e06183b9000615cc0dd821b003206e473d8281005605340a481850306066c6c387450cda05541538dd50e36035a0c1c01903721b8403481c50e8249b40c1939107cd07166c3939104ad035e1dc813f232a098417182d70cda3552015c21b1cf60ee40d4802b02ee3d1406b8c590d621aa409981c51bca1774153844104c60abc3a087590a6507161dc9025020e37d410682610b62354416b40d781ae361c33682531c0a0a9a0cdc7410a4637546d5859b18210556152836d0d8a370c33f414f8e821d3c97840c3837215cc0dd81e5028a06a400180c3126a380413b807906ca379206dc5f901b61ef47a740db81b63a1c82240db849617bc83b40c38372000c00c85730e6606ec0f281450352030c0bb80db043608e412a836501ad036e00c800313f627f4506862b1415035e12a92f106da197412940c3837215cc0dd81e5028a06a4001807f843600ae00a8df506ca0b1403f400381b6076c16185730376086c0dc8e7b005605340c280ef01ae499c2a3854106ee1be41ba86fb000e088ca50851f05f2010c00185cf04fe11cc6b784c11416039c2b180c3157900ae1618d9b077a06e40dd82bb259a06a46e38df50d0e00ac0bc90251bda053c35486e302a9053e87491ab033649b40a7419b8cf211ac309414fa60211bc4ff40db85860ef42b981bb043600645b781e5028a1e347008dc71bea0714359905f029e1fec7819231053a15cc3998681095e15d43f480db1d4e1ce2077c2c31b360aa409f4019837615cc0778449078a07940a2841f036e0db416380188307091c38f407f802a060c6fa906b00fe4c8a077c5730376086c6ab8573037607940a28798803337e43318661033603bc8a7801884ab37d412a82fa862f495430942a9836220420dcc7d903710956874801125e1094e55082a90b2e43a48128412847f076c5a741b98ae606ec0f281b90e9606dc163836d06ca39240fd8505285a18d408a880702660a942fc8711261507ee6fc865d0cb2200a0dcc573037607940c78199043612b40fd81b91c0209dc2968537047e0d9416382531c3a184c0998d5084a71b842b9873304a60fbc388825505ca1baa129c82b07d906e62b981bb03ca063c0cc821b095a07ec0dc8e1d04a6004418b85310c26168c874865d0bf23354407836505490c5e2b9873300d21b8429d8281089e1e5a129cdf5041a432a0dcc1990ae606ec10d81e503f6063c25682530a620c5c3998b6f03720fbc6c3871104aa138c268865d25e20044a2086ea89a31a0c33e84d1029e50c2271d05f058e36aa1f7cbc917ca2f4c3158be6862f0c5c69241b9800e0fb427185090a0e13440a783ef0371094e2b9873300d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc48b7813d037e1fba0a3c00700322ab45588abb096a15d42b787e922de1f549a2815b1549036e12d80db028e2cda0adcaa9154e045e1a68116828f18f4418413d95fe502457c41198c7e00a408c80d9273504ee5868b3d072e4fe2064c1d1154e03245874135838a1b5a098c3bd25c104be29f81ec823309e412140d181a20b7205cc4fd017103e616780b881df462c3cd40e59f5a415a02fc9f10ac626ea00cc01903b6017c02640dd8aba275206bc555157103360fb83472089030e06182711f35030e14d906680f3423c87890032019017e0ef80198aa601e400c805f14c1023e2e786b48033154c02f801900f2286200cc55300f20334061837f00f200640d5800301ae0ea402f80dd028e14b460d84d30f2a107c352805101ca1cac05780ad04ea290c1a293570f662a0c70681310c8e106c04781150c41037602f807924f1030e2a980c300f2033602f813a8187006403c81d92092033400c81d900f2051c1d080c30376060a06bc0790376017c4f340cd80f22d842a980cd018601e4351801900f2035c00c807903b2412206bc3a10aa20bc440c8c80819b06ec03c86f2818701e4001805f00d21cd42a980b7926e290a03cc05f00f202dc00c833901ad02de03c805f142a06ec03c805f0032000c51f8a6d01ae02dc2a88a650326297c2ba84b514c502de1d08dbf0d2e278c1da87e90fd61dc48b787a51c6a38f41fc943328124d1407681590d7e191c0348a4f0ea638848c783bd044227f409e82df057203740978319287901e6061805f003201e451285550672288a03cc0c30376017c4ed80031422201400c8079028e06ac2aa8a230dea0e8420f80cd126e14ac77b834500d2284c3d98e0d05ea14b426983d1026202dc3b886471436046436b807d256e12cc9018a0e80f3030c02f80788187030c15a81ea8187017c06181bb05d9030e00181bb00320e8414a805f13be27cc2a889eb032604d202fc1d90033155c00c805f01f2017c061876501de1b0202fc55700bd02de0b582c880bf02dc02f815b01da0ea40e087710f66154c00193571609056e05b81bb02a902de0dd91e100be02dc07683a903821dc43d9800302b64d5c56b415b875207043b887b300064d5c0fd40b783762a8c0b280b7098e06ec32f815b0dcd05960dd8aa3016e092c0b2415b8c761c84340405f837615cc02f81e4828302fc50941358ece15ba079c4c7033e1d9202fc55701e6017c07cc553163503ce2ab813500be030c0778555164903be26380a10a6e0fdc1e1863b0b22217a061c00316020f34106405f8aae030c02f8553103903a60798af281930ff40c88b068187017c06180ef2435030e061813500be032206dc5551679032626680a1024a14dc12385570aa60df459f852b126e0d145898b391c1a0ef4269864728ce03a2061c55700be030c2a98b29166a056c59f40c38006154c582405f826a017c06184c7033e155c2aa80db05622bf2061c003026a131c02f819f071a06ec32f82a7018603e42ab80c881f302841fb85370282109423540c98cbe0a9c00192a5019203e41dd852d0ad62174a0140f98aaa2c32064c21b0aaa2d1c1a28b3104ae103c25a81a52165030e263819f0dcd017e2ab80c900be04d412a8253047e0ff42aa893715fa03e4061425584a608fc12a8af0847f08fc129425587fa056c57a425395d60ac457f423f83220e2a064c05f03762d7a05bc2b11549017e2ab813504aa02dc263805f01420fdc29b823f08e611ac3088425054e04cc33684d50a9608e40f5405f826a000c12a80c904a62b745998b03165a0dfc296805e84a7095410d837d04ba14b41298575096a2d2402fcef7068a017a12ecb571686056e25a856e8193000c0648b33126e2c0a064c00304ba03240ad4277926e2d22064c2b5019109765878b07096a0f5202fc7b300be0f9212bc4b5080109562ab824b83762ac40dd8abb00062a9c05b856f126e12d455a8aad0a5a08fa0a0c0a109860fdc23586f709a615ac17a823f083a05040e2c1b1038908fe05083f709860bd4235841d025507e62ab81558aa62aba09ac75d03f205942ab8b3702aa0ea41258551169e08fc3b881350ee2459c0ac916f0c76131c1d480ef16a224dc387870d079e2d2c32386bf0262442c33f92a5088a125a09ac13515ed094e1d486fe8497000c0fd40ef88460d7c07741f98eba07e412381650aae0ea437f83a90aea15445a78b41096a2cac9ab85310f662d2c3b883db24062c54367864c848f155c10dc00315ae07ee15a8ac083f31d742ab81fb03f205941d4855116a2086c11fc7b326ad086e3b8916f1c6a50cc2528b4083f707e40fd875c841b2b6c26382431dd62b120fdc5750fe21d241a1816483f3155c0018551161107162a784770dad02ce26080b283730ad450041b7856a28320d3c9d71a22270a0adc93715d5030e5908af905622b92010cfb905f9000e00181bb0186056c0dd802101861b9a010c0c3000606ec0ad85530aae008406181bb05b62aba0adc1d903b6458a061c15b0186000c1c38555034e076451182b114d5069e0ad80c300060e1c175876482b7076c0ef804c81870b3c01081b703b2030c0438003070e02e427e8557034e0ac40ad41b78042030c167800301720e1c0db82b105e2021c52741b780420b3c00180b905e2021c50940c38842008601080c303b2) (q (ReplayFast.packedGroup 6 0x6221fec70521aa08c6347823108ad0fde255928c848f092c2b0824687df0ef442d43e780d21afc76d43e5a3da495a1eec3d30d910f562f5903887a7047c02a864081f31ccc07c43d184aa0f3e2ae82dc81a71ccc06941519dde05421e6c04b25710f0e05c82fb0566090a1ddc4331ee50cce21f874681030204199840927b50bfe5b18ba917aa06445ec4237a122427427f9008845b0f0441941c9a11208dc0e3408b8776022c11681c885c70b9c17f85d105c50eee04583bb087610b47b143bb9eae10d487043b98ea24bcc3254373869a52c20a1c37302850ebe36183ab8756243a1d3c0511f850e8684790f505323f3a1cec5150b42153a1c8d1cb0ad90e360ea89da86e312147da426d84da07844df407b80f6041a17bc37100020bda1bbc38b00060d24138838d0ac60dda1c6c1d90715013602681e4871702e41a4824285530aa42b08266870f172c2e8868485c70154205422b86820b8a04ac09504550dde1a4824a86a318ac12e4343850a0ad4138428d81b218fc263849e83e7117c0259330833b0ef436d8724802f134c37a85650bce1154404854f0c36128c0f9819d0c9617f414640038006005a18ac00306290ce60018c728643000c63643198006296217dc003146d0be60018c6085eb000c5ac42ed800629fa175c00309790b960018b1685c7000c63e42df8006321a16ec003151d0b6e0018c5e85af000c66342c980063332162c003156d0ae600189ee855f000c65242a98006324a14ec00319150a6e0018c76852b000c5104285800630e2140c003185509e60018bb284ef000c5b5427580062f5a138c003180509b60018ae684cf000c591425d80062d6a12cc003165d095e0018b0a84ab000c4e9425380063012125c00315a1091e0018bee8487000c504423f800612e2111c003198108860018b448437000c5fb420d80062a22100c00315f507ee0018c5c83f3000c5c941f7800632ca0fac003199d07b60018a9c838b071481d41eb849a090481741c7a14641cc11990d0838b431411b908280e301c44c241bf8a72160c23941bb8d6e1a52088c0ab02223bba0afc0e302bd067e36a8d1c8337000c0f08ca483271be437d80428307000c06d8b2302f7000c00b85631949036e06d81e102de158c0018017056a300a0b7c0031091036e001817b02de05ac0c181e116b230e466780db03a22e4a06dc34506fa000c66080030752205c6cf87b318c21dc412d80db0845060e2b1800303c22b9c13c8bb682f7000c0b5817b03c231da0bdc56300060784585416f82d607840b78003126e2d4c2b18ccc82df000c63b8563161505ae00181e1002d055e0ab87da82cb077402641578d2e1f44372914482ab000c539414789222052026c04d016f02e400180b6826708040999127087643c2099c43f257903e600186b718e64542069c0030d6e034a079c301103d032e001883b18d20d1c5eb404d83b60132060c0c117fa1a7c5e040c18d3a1a845e2407f80063bca026c1dd0006013403f8a9b04da055a026c003017201fc1ce81ab14960d142b88625153a1a5c2be85a903ea175c0658259009a296203fc00314d2292c1a2837d039a27bc51b8003074e03ca027c1db039a000c0aa81dd00fe04f4027813305860d34700855b151d013e03f815503ba0e640a3825b039a013c099813c80ff05540ee81450dea073420f80b901f2030400181dd039a1bd407c8a2106fe01fa07cc15503ba051c0d5917b01f1056e1de82212646366a0aac1dd0006292c0ed81550172000c5048003028e09b415a8a2082ab000c0aa81578abe29fa05bc0b7144105560aa8937017105560e6800313de2a6c54e815507b629620aac3a11032051e0ee813a827b000c54d413b800628dc0ed800301720acc50441338172000c1c1807f93de296419f807e8227000c52540f9800627bc1788a5881e7367c54440e98d860eba05cc00314d102de15a8a0881631cb40e3404f835605141a692cd00021fea026c25b077a169c099825b077a169c8c98223009e052c142401999fa293a001c1bb0162013400c8003016e10a490440b7809a000c05c801901d2076c0bd92ad0aa602dc53040038e5215cc93c936103ca49e49b08003003202e40bd8551148e2a4c49b8a64816f02dc541400382de000a06dc0ed11ed02e605c80da81d310a400c40db8aaa00640588553009a1ca42148a8081af0e441db40c986ba48a205cc4a9003102c62ab81d903be02c405c85510aa62c7c0798b1a8173006405c80b109522d3c133921a817302c40e880190172096c063842301da044c2d480d7075207043b887b30aaa4d5c58640b98162074400c855509521b9c5988b4715fa480c25a819a8163077c0e8801901722c745938aab03222bbc12d8553163602c43b240b983a2006407c80e90aa6155406480b901b6096c09d40c9828e07e205cc3a901d207440ad813d01720322074c0f9099a02840e8801906fa0d142a98155075232e4076812501b22cfc074893702ad05560aa814784ce1aaa07cc1d10032051c07c825b02ca154c2aa813b01b7096c05880da82cb096c1d4855526ae1ee43d681650aa6055c59f80b116b9055e1d493570f66096c41a8efb02ae190c589416584ee15d449b84b5166503e600c81d1028e0ea40ad813d09fa03e42a9827901d1056e1d487b326ae0ff415981ea827b) (ReplayFast.packedGroup 6 0x78c0154235872a4bb430990550bf208d4849422b864209d4190822a809f1004015804f07f2271c1fa856307d60d1a027c3df081e299401585350aca01a40278401098a298c2b4853f281618ec99083b312720f2c8dd81ab07ad103e015856500d2013c3a644098e0e46b21efc3df068d10063bd83f9805615940e943f58aee00aa1efc02b0aca0fd403443b3805615ec2b489e30ace29b42b2806914c61b0c1d98a2b0cb219741ef834707eb013c1f9c563138d0fc634b8641018109ae0d881af0449090e13589d704862752135c26b0ac60d1a135c26b0e710fb64fe826b14190f9e153877687b7012c019840487b34464896837b21ed0c3e2b2830f28050f5e018910887ab0f6486f43d18ac628e21e7c42b0c190bae21582ea878710ac1f943bb88560fc21dbc42b082d08fe215823e82ab10f40aa43b5896205521d5c43b02a90e9621c8154873310dc0aa4395886a05521c8c43302a90e2e218815486fb10bc0aa437b885a05521bac43f02a90d66305815485bf14b416f42dd85ba444a10bc529042d050e1ba814285af116c16b4355902a0e4200bc723002d04be2a6812e80cf019c1ea4347833629aa09ec13d03ed0bde2db81f683e70d8c17b419f8b9607ca0a4c56b033d035606a81f680b3052402c433d876a0dea0f7c19303dd0cce393864a86334d743ce81328623172c0e1430f8aca167c26986410c0213d48dc801102c10bee95084d30f0d0bb68cf86510e050b7e269845d254205b409a42dda02613fc8a242d78a6a47b2164c2010566099a160d4510a9d0ae60ec829d83ba00aa14aca4d0ac6270a149d41b2842126c29084750c5d0a46289851904210a1695b815684f7134c995854e84d351848dc420d8f6e516a099c13308e605520fbc003005507b600091c926be121c8ea41cd84da000c8da41ab881e05520cec0e900d1059631b80f703263f720a2c7af01ed04f61cd813b8e5a342207dc15507da472438840d788e20ccc0aa40b9870e4cc2045c46d0116055205bd30102a900ae06681ab02ca0e6405b82c300560d340a2878d02f20bdc6e380b9027a1a9c06b83bd033a03ea06bc13b019902e605b8165005616540f680d7017203340e682b907160e0c28783ab0f661afc3b88701041a480c17d40b7816e04f4066816504d20b7449a81f700560f5c2af82ec84d302dc2ad813c83ef035c0f680b7027a0c6431580b8805700ac0e9c04f00d105960b280cc82ab05540e981f6842f15942698393099602220fbc217053905560f181df02a9074e13d81d3079247aa0e9c1d303ee09a40f08a7684d3109c0fb41d383a60a1413441d383a609ec53a41d383ee0a440ee81d304f61584537429183ee1cb428284c5052209ec034893714810a4629781c0850b07740fb427b83c207de0aa800303ee0764134c56303a509668a891470dd2454a12ac3b50ee245bc71e870d26b6056435f859f00d1090e1c183aa842f078c0f08a5e83b72a843bb41d384b207844e4417fa6be4d020b8c4070ef210120b0c7f30baa026c8f18475080d04e692f8e6c82270bec2b181d90401040e0ef80d783b6033612a856300fe05fc0b882550ac6074c09e402b82fe05c4081825500d200ac2b1813d072a0ae40f683b719fa0c62015c06902fe040c15c80cd0226035c18c88e50d8e05843ba87a904860d0401540d782fe05c420a40cd80d205fc0b8810305720b3c1ed8319042e04f434f834f01ae033414a402b827200ac17d421782060ae41ed831902fe05c40e9c395076d05c60b8817f820607920b8c2550e5e0eea081c29104f605c410b8ce9020505c6148826904aa074c05c8381071607b41d586bf0d8601a40bf881302e109ee0e9838b0172095417d829303da09ec142429384aa0a4c1484285850a07b2149c3bb044e0f3a0b8c171052309542b1807e84d309540e980b907020e2c134841104d2074c12180b9056a0f0c25b829484d3090c1a6829102e20b040d0831f04d216941fe417182e20a4a148c34d02e20a44149c1ed022609540e980b907020e2c1e8893707ce0eaa148c72104d3074c10b810307850336134811304860d1c81380cc850b1f5410641c18e5a082a0ddc1790da60b2c95181ba82cb076c0b240978346025a03fc0b7027a0a4c157807f0e6609c40e08285018e0b220e0c0b705260b7c03f8733027a0c3c14d82bf055e0cfc1d281b301b607442b5829103f20be440b865f0f661dc43d0880101da0702164c2b305f101fe05b8293027a0b7c03f82c904e20b5c187c1d905e90b5e157833d070210240638285856a0a12164c2af053f0be4159827080ff02dc14982af027a0b7c14d807f053e0b240ec82f506aa0be40e8829185ea0afc15783a503f218142ae81f505ae15ac111920305221dd43d4830f0622056474d4291857e0df41d292030ee60a441ac43558efa07440fa860503f10c5612d811b024213bc38382a2853f02dc14982af027a13f42004293816e077c09e40b7816e000c9b082ed03b6158412a40b780060c6405c838b016e1c8418a829304aa0e042084293800607b41c580b9074a05940e682b907f24fcc1d5882706aa0dfc3d48311052a0a4c31282fb0d5a1a9c14f40b787ea000c05b4411817207b418a83aa881307d470c82ae8803076406d41038206095408183bb8ac604f2199d1cd06660eec7b041898b36))) (q (ReplayFast.packedGroup 6 0x89e0bc852f0aca068416685230da63d2c0ee8585032a1adc1618cd5098a0e5c0a442058736060a0e7c34d03c2065415d82fd06b6469c10241b9869a0b0c0db852f02f20dcc96681e10b06469c19781c120bd06de2978565069a05e40a69403059a0dca0c1c72d106d035606a827514c103560c180d5053a272c0e789e7070200aca5187b304aa089a0c1c3491401035614e89cb0372290c5418183078203540db418395060a744e5818314a506e601581b903ba272a0dcc1b9044f157453d41b9839e279c13a8a610ac62a0401581b91506060c1138a52830709d453081cf13ce00ac393870b04622a04a05818305e201a2118c27514c2073c01589e7018e1c9c015833f0ab629ec247839300d108ae7b3852f0a6a15fc888822d26be07841ba911d0b9601a43098375223a172c2fa85f3046a449419981fb8d8628320ecc287010d07465368e9314b9060e0c18561005614bc2b2831b036f158c5404183810e06dc015852f018e0702043c01700561cb40c1802a802f00ac0c18275010e01a414e826d03a2285401587b11422075400b89db144a06e61d98ef6810f021c13a8a14810f00ac0438183944607742b1826c810f060c508802b0372284c0ee808704da07462ae8a1c839f075401541b9830628440dc89db03a22894a13882d0e92073c327826c839f06e40e789da83a30f1c06a41b9805621040ee826c830700ac1a281dd0306284c36382bf06260e320c1c26d0ac624dc2ae8a23144a089c50e417b82f614aa0a4c08d01b2052453081b91431052604680d90ef602342b0826d056a26f20a0c7ef15fd048e0a089c4824327d405f89bc82371d5c4de40c7811a031c213802a818f031c0ee80fb81b2023406384c501f6202c09080c7011a131406c80fb0236502c09182b31415048e063808d098a03642af80fa8243031c04684c501b2048407d411b81b2031c262808d0ef6046c090c5611381046e2b082b104d903ee5308a2f0566280206cc1e3018f00ac046c4cf098e02340ef81d901b20aa2049d0d321620df485d408d899e0e3c26781030006131c090811b024607440498183011a05240638733020610ac07d8321046208e417c8b9f05b503ee0d28238818f040c0a487f508564a9439988cd01f502360908183072e024c26781230236040c263842b04b6023418a840908964a9433b81fb034a08ac06341838126133c08d81030006060c18a8321022507ee2158409082e19d48e480b6830710ac952809303b2048c08d8121099e040c00180cb0e6607ec0d2818d06a60c7c291818283f7131c21584cf21ae031c7e690bb23920a5c253841703f5024e0e881230242133c08184c7085619ac338866f050e4724049825f254a0e2c0d280cb018d097e267812303a219c433783150e0a0522049c3970fea4e6c1448f9904be0524049870481a7032c06940c7a176031c858438f855e00aa14fd0fb053e3dea157c1d9019a158c157438b8cde048c05b42af855e00aa1bbc6b722310abe1bb800303be0aba1bbc07f07920dda1bfc02b06ef076401442db8ab60b6a1a8c02b0ac6076406641c9839241021a5d12921e60dec88a43278a6a066417e923685eb10c487742e58afe433a164c30720390b1629384f9053f0e2c88d428da4a646fc24e4279a1ce3da41c5910884ef41542c0904e84cf0eac7c485811ee909760e184e904af165c0e6801b2371094e75983751d9d092e1258f4f21860e541ba90bb25da434a125cf4f21620eac86142479eea0e5488a422d845a0dec1ca8f5c845b3d9c1d590e4844348f402e421ba1e6055489f4207875643ca100d0c11e9a0e5485c41cd8b320ffc23d417b87020dfc1364173a1f644c41d58f7a82df05cc1df41638586058c309838f069649520b1c0290e65052613b821b04a6064413c40c787163d3a014c0290056000c0b78149053d00a6015832702de036c063802901b3091c15a81cc805300ac0b780cd000600a419380db018e073415a856304e100a6001816f02f60364263862d0c7e0a3401494210bb208b40b1865b008608040dd80da84030d34103417b800603348da816f00060ac4089c11305f105be09c802a8293158c066413982f6033208ccc53102d033608c80cd02de09b409c80c702060b241254139823205240818267086a0b14110816f04da097421b8117869a045c1bb81388233095c0818267068a040c13380cd0232080421a82c50752088400182f50706367a08cc0cd00060bd40b7826d02322eda0a4c10304ce033400182f505ca0d44125810304ce03340b7826d0592096c1e2865f018e2a840a480da886f0644100443583a203320b7c10302de099a219c1d1005510be06b85831ef610bc1cc914688633dc41c59110885f44442bf911a885b0d6c98f442b899a13240154429a3c645e2212c443225d108e1698ff281bf027c04c80de884346c40a7441f8d6e055a20bc6fd06b646b220acfd31fa20e447ea44138c824b0427b44119eb60dec7b2440fa1da443c1c58f6e86af0d5c32b86288803098412d80e0808f368c05183cd008a33c40234067894a17ac03382990f81073e0e7802a87f315948ea43f58a7a0ada1efc1f723450f5e921823e8797004499843b384aa1eca140ca1903c20a02190c7330049034680590b509fe4332046c2c3072e382412d80d127360ef4046828284eb) (q (ReplayFast.packedGroup 6 0x36c00180a101ca0cd41388733023238340768647094a02340928681100e03f2072c02b01b207dc0cd829b03ea01fc1c0843303f2088c0c88345067a044a06cc1f70056066c1a181f70056066c0fa807f086607e4111811703220be2066c2b90199034e26d82b6818310ac5ba85110aca153c00080c081971cb4001853102f2148c1978c230e02107a01ac565000614c40bc86110f6e19cc33680350a46442c1978521184613640b48736806b19b4339800302f214c43db861103ba1cb4369827f0086099406582b70a8a136c31088e9044a0db41b3835f04c606a435e801d0069032e339866d04ca10ac29881e103ba1cb420e8445266606a409f916500a605441438087246e0394244907b22063edc6068f84818310ac3968b75037e176c95b819503e61ada04dc6110ce619b413281ee809b07240f581c68053030c01382808007000c014804d01b20402026c0290b06000a014c003011a00a4015852d000601340bc859f1e960f4c08f86db254a026c8dc836f003602e4243800707f102e608f864107a6159400381608053013413e8179005614bc01481a1039e0b3429186db01721c72014c0290a5e000c257804d02f2030421791b90db60962060d1c30a460b142e58a508053000c29781d5057201340bc80110052065c00e82bd095e030402d842f26fa4a9419d40c1821609cc902924b058a4a943378025147628e43f289dc8053004429782b9000601340bc837303520cd401480c10ebe131433a80e3050e1c0c162873f254a0ff41f840c18a5e00440d483350052016a05cc1150e05016e7bd84f902aa451a014c4af26fa0cc49258703085e4a9430a80c10e7d000e01480030a5e082a001c081086600a4902804d05720794001805b017206840ca80d303420aec17e83971fc648ac34240b980b600a49028081009a05e407c80b90332032c2d682fd0a164d7c09740b982e60f3405c40f988660ae40f28003069a069407c405b809a134c296805b032e13da02dc52d09a6013402d819509ed016e2968029000e013413e817902e60f3402d40cb8196092a02dc387080e016c952836f065e4adc36d868880b7148c06b86db0c2500a6014852f00b604060158003055e1cca02dc0290a5e040a014c05b02f200a42728f4b08c6049a040c1e30205016e15c81790052148c02d80d70db6013430985cb07b202040f1872f02c60ce2040c1790a4619cc36d86130b960ae42728081056e1cb40f08891246e0aac08040818866020203ed1190dde444a02dc05b0206016c01484e503ee1cca02dc1a102f200a402681dd1e9607840e7805b00ea028c1e6807c80b7016c03ec3d90e5a48da02dc19f1d0617b43eb402982f200a40d082cc80534a940bc805b065e0d3c15c807d086600a4040407d82f24a9402d832f069a01f4099834f009a07542b281e10a42167c74192a50e4e1cb40ad85970bfa4cc4201902500a2463ca0d92370c7e08a404382ff056227da0adc59f254a0c048dc80112662507c2cc867f07de199203ec2b902f24a9402d832f069e442c124804d0cda47042fb861325da19cc3da807d0d721c2424b873303c2038c3dd877680b74a9436d8511060246e402d815a82c347dc20381cd09d1056e36c816f024e078c0f082b902661afc0ad8335069a052474182e882b7361c0ad823a829327641f689bc80b714440b786db23720c0428b86d90d7e4a9402d81278572040c040c7330006079202dc66d02de001c02681790e5a19cc153805b0c26078c0f081dd0b9a1ddc83482ab003a06a419a9237060a090c17f405b82f213dc08f81970622172c1b792fd052501360bc804d000e016c2b2852f0b0602042cf81b728061b4c36d929f23720044093872d1cfd049e09981610127094c67c4081809a016c396804d00b6160c0ee80810a5e159400381790d6e43a40498195259606e415b852306c20e5c2a284d90ffe10a4448810181ce025601380d481271adc1a6804d00b6160c0ee852f02f206a43298133040a119a040c1e100b70134015800301021adc2ca805a8103000c241805b83be1cca026c05b0866024c1a6834f009a024c0d0834d00b6481400186b707ee12ac296808d0d0604043c2845101ae4b242cd82cb077a4a9404040938126016c01580030d6e0b0c8748179011a049c380832f01920254952817f025f08b417a412787be09fc2e786848127016c09392a5005605e429685230db61b4c26981df01260534358837309ea010c9ac808d08a1024e00192691cfe032c049412780b605e41f0832f0da61b6c41b92050056023408082c324ce0c5c3c241019cfe023c342405b82f21594297814900b60e4c95194030da61b6c95291b90036004404d81a9029a0f840c186b50b320dbc00392b7098a11ea04dc4d30aca05e4951852f069a04040cb82170065016e0a4852f02f204bc1a6812728c24a3402d8523013602da02dc6b728c2049c2b292a500b6148412484d90762467a02dd1b900361bd42b2805b06c208c495b412f829214bc2b28179035207743298227016e4a9419786db2372006c00e82f31ae60da41b592b7025e468c2cc8231863611ea113c227040a19d41fa4205a54a47042fb832f003a1b4c102827e844f089c95291c1065e00748d0827e844f172429186d305da09fa0a4c52f0aca0c6c113852f03ba15942c2940b0291) (ReplayFast.packedGroup 6 0x2460b18183012204fc08f4091812e00d4006809114a2058c0e08161012e003401081830a461474995818d031607ac26c866d0d660bf4407935f0c4222441a58279008617e406a847f076a360c501409182c607047a280210306183c1cf8193031a062c0bb846b01221474995854903d61364214866d0086203c31040918306145413f82fd05ce02448eb4097806a058c0c181850446148c2fa8039827e0e7a01ac00d02c605e41a68035044500360b181bf038204fc0068039012e0a2c07b81bd044e17d40bc8ed281ef058c0c185f7088a000c76982fa812f00340b181c1007206fc336813f024a058415c8185029a089c222800301e6017c14a83890172025c3f281d081731cf454f409789a6060c3d987710926158c0a0403982c6060c044859d030a05342e092a0801b058c0068089032a04ca006c09709a600e40df813f02c6070407b80b90316003207bc1630306063495086011da60d3493440b9812e175427884d30072058c0c181a902ee05b428d80b90002475c02b82df036200cc2a7841b08f2010c354820e817700cc04980130b1102e62698163012e13c40d4818302f2186438a8163057205840e0811a812f134c01c81630382058401082b905160a840f28197032a025c11a92a50e2e052a04bc28b032a134c01c8163012e04ac20e80930171025e145818509a600e40b18183254218040ca819703ca0a842ce81c102c20ae400d81b123720fec0c992b708f2010c0dd8717029e052a048c1b1230d023e0b1818303164ccc28f405383064a7c04b403982c6082c0c580d68043058c029818b004219cc9998222804305140b18053032a03dc04481c1011e02040b082b902ca11a404880210c7218dc2e785d301ce0bf491b81010495008604f86230072058c0ca80890326008435b94070176010c30d8284817705840c181bb1a7a02ea010c13f013e058c0ca80890306008426c80970da603fa010c0890efe1acc01040ff8ffe1b7c17e869301fe417a0b2c1630306047c0a280530316058c0c18003027e4b2c1cf414580a6062c0b181c1011e060c0a292a103c2148c3398248828b058c07b945d0c0217d411d40f780a6062c0b181c1011e058431182b90306012c2e8811f0ce600e4006893b0816149431f848b0a46080c0b28603017717b408d400d844e00340e7405382c6023c0c180bb00a6051406b809302e6134c003821101ee4bfa0b9c1632396507c1e68007052105160c18673037e06cc41c405382c6060c0298673023d014e05d85d102c6070404781610c460ae40c180d71c4a10740c98039028a03dc20584d30a9e186c0218173035214840a686d30842014c0a5417389a604940b08163030606140bc91f103f2186490a93a502971c5408d40f782c6060c00983cd0a260b0205dc163026619cc048c16303c1023e0b1808f0ce60782047c163034206340488255030604cc06b85d1083a064c047946b01ee49940a2408f82c606840c6809104aa04cc2e8819301ae07040cb81250102058415c8183011e0d343a080bb01ce48c4322868709c2072c30d861d08520a2c8db840b204a0ab43bb40bb8306052c1cb84d904b60b1c2908ed305160b8a047c163034206340488255026617440c980d70382065c092808102c20ae40c183530376052c0e58043011e039c1d1861d05161384205902520fa1dda048c18d032e0684092808102c2058c00181730126035c09981c10306098c0e784d3051602f404886010d5202ec8f142638266035ca0f91cb002218fc81283850eed05ce0b181a1030619cc33381bf03660f940b9425fa25a3ddc1d590f684b7060c8ef42558f6e3892056c0e7015a45b2129c18323c509468a0912b0722445a124c6010491092e7d78fa4849343a40ab4243a16a42f41bd90ae847708e487390df072243c211cc23922120df4893423986f60e94889402b8b5e00aa069c0d300550306060802a8197032c0154035806a00aa05cc0b9005508ae115802a846b12fc0154231864e00aa116c267005508a613b802a844f3d2c015422387ea00aa10bc3570055082e15b802a840b0fe401541f9882600aa0fbc2d7005507d6187802a827704ec01541f3866600aa0f5c53d005507961e9802a82e305c401541c1838200aa0f1c3dd00550786105802a83bf0ee401540b1816200aa0eec4f90055075634d802a839f167c01541cd9e0a00aa0e4c4270055071e1f1802a837f0e4c01541bd837a00aa0dcc3eb005506de18e802a83670c6c015419b9f7e00aa0c8d40b0055060e2b2802a82df14a401541698a6a00aa0b1c52f005505860f0802a82b714e401541518e5a00aa09fc727005504e62b3802a824f1cc4015412583aa00aa090c4c50055047e2c2802a822f160c01541158af600aa02dc02b0b06016a079c5f701e5040e08181151ede0e947c0411582aa0eac89941138b2e4cc2081d0ff1eb60dd48764019803229b2080c0d5010e048415a80bf138d01c6038925281fb160401540f98afe00aa05bc46f016d0396015858101b700ac06b84af085d0366172802a811b1634128869880ff0e0c168402b80fe00ac0ef82b9027101fe0468351079207dc0fa837f00fd02361e4870b0119014e7418053026502361a8808c819b00447e140a19f1244e41ca9120811b033406c81f70056066c0fa807f070210cc0fc81b30446)))) (q (q (ReplayFast.packedGroup 6 0x403c18390b4808307a403785f1076e1f2c1648feb201601040948542807b000408b800502c6427a014c001022e00140b1909f02c6000408b818b0052407201cc053256d00a60f48001022e001403c8163032a0684092816109fa01ac01c80031ffa04a401481670ede1e4401e8a552306012407889e080933f2c8018fd4807b19bc8c182a7213628a201cc06b03d2000403c818b034206540b184fd089a11940698225014a00a47f58fef1fea17c41db92af200500a602086488003001403c818b03420654092816102c613f4010800100ca00a489490951fe240441d680490b7a01ac6f88027012d00a603280010042001403c818b032a058c27e803900e200a47fc9017229201ac2de847f012d00a60b18161024a06540c58079000a0084032803900e206842f580291fc2402c80a8095008216f423f84a1094a0eec8078fbd0f7e4ccc085810d20260a3c12082188053058c0b082b9032a01e4002802100ca00e4038802900d617ac0f4847d004e11fc0888eef1fee3f5c052804102520a642a1878b043d00a627e816302c2049415c819500f200140108065013e00e4038806b0bd602640d080ab007a2244146808f005102ae2f58299094a087c3ee823e807b01ac01e81111f763f5c2de8096807b00f42d985c50b7a16e47eb9067227e042c3af939b1f7100f603580971f223eec01e810b07760a3c81f4097808204a498c83ba80730194010800500f206540b1803900e33f9c84c80410b7a11fc1dd87c30f3e0baa01cc001031606840b1803921920c1c80b403982c606840c5800500ce0c0c032826b013200040108079032a0224092816100e2129404b91bf020e099405593330072088a055c163041a00840c1867b018207ba04bc031266600a2038c095060e3fac03890c6812b3f8480a8071808216f423f83d70775019e91d83070612406a032c0010042001403c8163032a062c0d0812502c2060c27e80032306047c02483a506f601c404a809700ca019c01c823880cf4ccc94f91a901fe44fc1858066812f425c9999090812b4504999911680e33f549998fd080cb0a6425282a71885012684a912b1fe240441d68fd300d617ac09482992002059a000c00102c600840028079032a062c0d0812502c201948ba804900510196999866d04450126010818b057205840b1818301da025c0228eef028a125c44884bb0a9a442c062851e80533f1c7e58fbb1fa63f5c7ea804108fe179412084608003058c0c58161028208340d880130382008400281950112068415c812500ca19b423480010092125c0148071028a02b425d80c5083d01260578477005100060d881c1011200040578048800300040e081830a9e4adc26c93d902ad019611184530d09012600d8013030646fc885861f016a047c3898665054610b41b2870720be0822002c163032a02240c581a102c201d43b6800302fa09ac112800524b617fc024802100ca114c32c868501961b4c02180c1015e11dc04a4029850e00a2032c00302c6088c3368b748093058c0c5876d0856000a002c19502c6062c3b6817d00060894052826b060601e40d084fd000a3fe48649017008204a4032844d0a46445c301806d009101960b184fd004244ac8a485bd08fe0eec3df876902ce01b40329116800b058c0c5876d000a000c226802100cb114c33f400582c6062c3b6819502fa000c112826b060601d403c808903420ae4040816109fa148c1058d450c060c94191854728ce019400290b51fd601b42f4809b8252024694b83b680cb098405580b31f2604048fa81b5246e1adc80c400584c2029403a800500ca01b47e880ab01663ea408091f5036a48dc1bb4005860601247f785e9076e1f2c3e7919d24ea059c00280911fca17143b08559078502462df8469022e3ff2024c0410252059c3b5927523a2150c3e782ef0b26079c1db904f0092446203cc18b034206540b184fd215e40347f68129025a01e43b680030122437c04d806d21ea059c2f492750f9e0eda04dc079242e026a048c163031601e43b6800301be114c2269217012101e60b1818b034242bc09681951fda403409484fd211e01ac0b3876f0f2201e4999900d208e437a096d00d06060c1c3b6908e81bf058c73c81951fda062c80681a1215e39dc0b084fd01be113400191a900a61d0482592b7211e08cc99a90f881bf026c0c58163034242bc0ca82b902c20084873814b21ea01dc7f6900d09fa01140a2878321e2177c37690f90a2204b406f94d5211d037e6118741064a05f40ae409b82c639e40d090af1cee0ae40b08165008a0774010814501361e0c87880c50dda43e2062c18b008a01dc0ca8511025a058405185fd02c6060c08f92b728e21c4c05782e10cca031406f83650545026e010804503160ae40b081630306148c10582230bf6151444880e31dde028c04d8b7482cb058c0b0814b03ba439a0a7c2410139052e0b184af0042025a0a2c0e101ce02bc24b40398a4617d40c180388283004c00d80a280a71514029412b86fa451a07fd0af074a431207bc08100190246010867e806b00d42fb80910c25025e24f8094812317342e480350bee000c0b1809102c2065c8aa91b703c219b415581da8123000c3a085c90b9a4bbc614816302c2078433685ab054a1dda01ac163030600d404b80910b2e38740c680390445) (q (ReplayFast.packedGroup 6 0x68c0b0815b02c6002476f80710f3a4f6c2c7407181fa03e4038815b045644ec1ca8f8a80e3056c0b481a501f203f4097935f0461016637085fb0dba0ef47cc40178dc217ec36e8693065100260d28091001204840b1816921d24cf40ad927d0d6e05840c780fd025e4d7c36687f300b205fc064819d224a44f41ca8f8c8013056c0b481630122048409d813d02a218ec0c880b106ba0d6ca30800924fa4cf40b5818f034a0cb40b1806902b605a40ce80170f9a01c413781ab26be08a2048c121038e04fc0e481a3034a058c0ad81610102077c048809303221dda049c15b02d204bc35b935f0d9a1fcc2ea8059234605fc1ad81cc812304840b081c702b605a409f816303be01a404082b9033206940d181391dbe015409785cb26be085c17e8091066e1d6a048d2370f9a06ac85b408f89aa1a3427b400f801e40b203eccf91d9e055473b407783f601a2037c79d025d01761a483ae80ab01740378055072a3e0a02ed13522220e647b84055872201ba01bd2f30d05002e0a88616801301740058037072a44a4004805480bb0024005910d048e015607e80a0806f00240058f6d048e03f47c4400b81f2045c8a640098012002c02a80fd006e44a202ac117001500de1f482071ee9002e004800b045a44e2005c0f92299002600580550012023c89f400980aa00dc005807700121e748e080112496081424380f680ab00dc090800b21fa17dc03e8054806f002c03b8055001200dc87e85f700ba01f6875819b040d017633c9106806f1b2c0c1805d02e2004c00891b9006e165c20191e303c501de7748e810b9607c202ac00b1eb24bb47be400b80aa3d640058f74807717540ff840700260044365803704a5007e30093db00ba46e40088170801701dc0b786bb00ee05bc9af8f310b761434792850b0016141c0c18d030c12002497e8f21254a00ec79f8655003e1e2c8e381fd059e1ba47c292b304d101de03e84eb1f0a1d44374800a80ab015403b405d84ba47da02ac3750c12023c89480550b0e06b42c3909921524f6c36581d7202a002c2488fd7003e08847d8405586ea023c8948ed50012060c0f69067049e0154269854f090e095c41740558d764a9484c81471f62060c27e8ed50012121c2a792b70a26002c80a830d003e1e3c3c892752522520c02e8ff71fae0154089830080fb46ec03e927c811f058c0b4819b237601f62cb83ca80f305a40b1868a80ef0dd4304821b01f243aa038c40f08220eac1ca90e280df44741ba8f6680db44c47bd8395223501ae0d784d725f901967d58fa706f63ea2024c0490ce60192024c0fd022e01ac024800526b90126024813280d7045c010879c80cb045c07e823b0eaa0392024c049019a4702024c0410d96001c26981830126153c12b84070386004405d4041a3da100c03084050b2e029c06b403f876a0352018cbe906923232000c029038e014c0229365007e19b40008069008201240928137054e4424018909b146100fe01481c7023e060c01f80410092446a029c49f093219cc29f811e80930dec014818b084a17d40c48612808300a486f90fb0cda19cc24f8045023a4d940928137054e439c1d087431f9d00fe01f811f0a7e126408e8068807f19cc368806880030004014c27900523d541bd8f60807b06840c580d0805309e41ca83ab21bd003e1bc8422800b058c0b0818b000200e411385230416034c2a3854909b20014014800f007a089484882150eda351419282610dde042488c403d801e0014000818b02c6058401c80030eda4242007c029000a00040c5816302c200e4113819f009606840ca800f1fce00f49af87f305fa425c81482d3049a27e201ec4fd02c606540c5800102c200e4113819f000a00a40078fe708b2008484c9009212e16d403685e3007a0edc3d387fd06820f3a007c0290316058c0b080010072082c26c85490a8e148c113819f01a6012c0ca84fd01ea01d43b68d45064a028c016830304c20294084803f20263fd4832806d0252003a01fc03f0dde3fea01fc5e3007a1bbc80c403d80da026a014c0050002062c0b181610072089c0cf81a1032a13f401490831fd6402c85a90c50eda04a403685e306060242007d30f03ce00fc0074029800a062c0b181a100061db4841400582c2000401c818b034206540b18005005242d201cc04b00ee111c05140298096060c27e802901461e0403b819f0fe601f2014c447042a403c0758fee800b0004025818b034206540b184fd081a01bc2f88227033e00148059013048200a422c83b700421e9c80a87fd0b6a0f3a014c16320161034113808100064d7c3f982d905fa08ba002c0010316058c2068227033e17c40378213032a058427e8005060e00a41db800326be00e404e814f0466419201cc7c913f500a618382130f9e1f4c93a879302ce087409487c8800b00040c58163081a089c0cf85f100de068427e90c5000a11641db80210f4e431c3fe85b5047a0f3a002c19f218a0e4485e811701b100060c581a1024a05840b180790002045c014803d008200141be901d060e431433a866f2306431c86484191f95001602081630342062c0028029007a019c02483071bb6376401c900e809301040b181a103160014014803d00ce395c72a80392169010601e80290002045c03c818b034206540b184fd089a034c11280a50082) (ReplayFast.packedGroup 6 0x44a0d800d26be015c30384f680230684014800fa3920032003c081000d00360b0800b81860762003c0090006003c18c800f000e000c004816100d2074c000823b0052014c0c5800b00ca365c0068011065e0f5411b848100ce2f2a006c5f90f76184a005c009001e00a40ca82430476004c2fc86130b92002c70e84fb001a0f62009c009001e00a40c5824302c2004419780548023001c00481610002003c11d8053007e090c2fa86130b8e009c018400f800e000c0048161001e00448e4803f0026005406b804b00c2101c05180630baa01d4690804d038a0b545224015a392170c97585f90119004e0b0803f140500460078007000600240b081d30002071c092801100963394051807300ea004c20a8015032a005c197806e802f05840c49331011e1b742fd85e104a100560b0806902c2012c051807500e6071c2f68e8304060e5c31f80ef06b20b72009c0110012058402580a300ea01cc09281c7001e000c03481d326b200f419780208023002409280010372071c007800302c201a40e980d700da19cc08d92eb0bf217d40b0808d26be015c741810f2722053483487070352476c0ac8055017201fc00c400f8012000c0b0803927b64bb40ab8653215206a2003c00f000e000c9ed800925da4762003c00f024a000c004816100d2000400881c7000e4bac2fa85f90be610940c5806d0ce649748c08fd3054e007a003c00900060584034800f0022071c06b804b03160654051842500ea1b840c4836f2662023c36e85fb226204540038013042219fa009c4e724c5004609280090006004406b804b03160654203842507b6062409f81ea802300240b080031f864bac0098011079a17d42fc85f3002a07cc0988105003e3f4a007c003001205840348319047600a4121818b032a10942fa86130b9a17240058e1d20ae13ec1ec800f13f200361a481528003002400d8045000605840e98023001a000400b8ecf1d660e4474b401780360034022800104764b1400e81610006074c24680332642071c0d0818b002e100402386850cfe00bc08a805923c6055a00bc01b034200040068161000608ec9628069008a00740928df1091a00cc03a81c7031610543f086c3000e005c08a92fd23c600b200bc67b22a6016400b403382c2028a016c4d502ae3cac33f401d80060034000823b003601143f99331102a166c2cb81c70dba06840ab4001803601140068161003a492c000801b008a058400181d30045007600d8045000605840e9801d0047038c051401d8036000c0e38023032a0072011c01b031602040b0800300d2003400d8125038e01149b281d303420cbc068802180aa01ba00fc16126a21f8200ec08f0301006e0b08003001a00a4034801b038e014406b924b024a12340e9801d02a2049c3368007003e033c01080ed0216494c03d84011bf23bfc1b4811509d241ac19a805f01d200649f9811913ad0086006801b003e033c00180d7003a049c0b0802900d2071c028924b024a074c01085f50bf2001c028811500d600b4042818d02ea03a4037805504010086006802925d6035a00fc003001a035c00d801d0cda001c093816100524b14028924b0b96074c9908db701c2008c132801f0086135408a8134803f17e41f3401d801a01b200dc029074e035a006c00302c2074c00681610af10036001816103a600340b080e32375003631f800325e61e7433f400580ee0522001c18302c601c4001801b003a04840e381b3057204940938005000e00349af801f0042014424680cf24961bc4072802d010646640b0806e8043007c00d8071003a04840c181630366049c006935f00420a1a00fc16300e2058400e81210042006c15c8183000a06cc093800d00664d7c00f4033830606cc0b080512642492c998939f01c9007615c801b00e2007401981c906aa02040b087768067006c038801d03fe47b40b1800308061eac0208025822e096200fc0c3010d007600f81bf003a072407d401d803e0204038801d02c2021c06a8003004a189c09180bf02f6271a012c16302c2007c00e80e71f69007e0938117001900760b184d3003601c48e4800302c2060c0a1801d09ee078c0c285970a3e4a8c05e91b9003e038c1b08282803b060c2698143037e472432985d50066162c009828306c20d8c251803b04f60e740fa401b80e2058c00d800500b600d200dc005006a058c0388679053e01c40b080350cf20ae409091c301c617dc33a8081024a006c8d0932502c219bc07993cb254a19e48b180c7247200941e887e2803700d4040816300e20ae48e193e70036000c00e8353035100d600d807102c605840e08079000a020401a86b7246e097a03cc163000a04ca00dc1630112053426984f300e2000c0c1801b05f6170434685f5048a1b7a00dc16309a613cc04480710006060c03c801b000a1bd4122807d0a9e06143c4910a80f302241138187016d006e0b18089029a134c27984ab00e2000c0c192cb237201f4099801b02ee117409080bd24d61a4495b4071810210ac006816102b6070415c80710ac60caa038c0dd152101be4de89d913f627f43028a0c80ab0d241a08a4e8013058c0b4815b02c2068c07c818f034a03f4004806f00aa4f6c0ea807080ab0154045406f83ee01ba038c15b00f2058c2c38069065e03a40814055a3da0152004c0fd034a))) (q (q (ReplayFast.packedGroup 3 0x69c05f815b1f690016000815102b60644043800303a6039c06a8fb5017e15644e74001800203e400080050cea04840b08007239202a4005400780060004002879d0cea19e40b081d3024203540b0829f21f645340af8370800b000c0008121000a4d74365805a800b00040038117000a446a003c00701b6000c00081210096101c2ea81890049001e0638000800b04ac87d4001800600343ce80370012001c0d0800300020204006879d0266049419a816103a604fc00780110d0e161c0b0800480231e7431f92f30cfd00168cc8004801f01240078132801b001c0d0800900da002400381a101ae00a40cb80010ce6) (ReplayFast.packedGroup 2 0x56c0e3800303a61f7c00580090006074c4de838300b9002e2b180098002056c0e380050006074c04089d5153e0d1c003ca0b07020172002c00303a60004215815b0102064401581b7024a021c0278005027a0ad40fd89f9068a0522002c00102a20204215815b0322021c0db800303a60354073800505ee)) (q (ReplayFast.packedGroup 1 0x584002808100020d1c5058007153e07241598a38800f00040028081068e000c0e9800713a90006000855f01a9000600181d3010200241f980090002) (ReplayFast.packedGroup 0 0x2000c0b080688003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41794 : (runProg 6 (evenMask 217) (s41794,get4 s41794 0) p41794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h60 h64 h76 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s41794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,Z7311,(R u1 Z3 1)⟩,⟨Z926,(R (R Z4790 u8 8) u84 84),Z926,Z926⟩,⟨Z1756,(R Z5403 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z6374 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z129 65),(R Z4048 u8 8),Z7578,(R u65 Z129 65)⟩,⟨Z1141,(R Z4874 u8 8),Z1141,Z1141⟩,⟨Z1937,Z5673,Z1937,Z1937⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6552,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z332,(R Z4295 u84 84),(R Z7758 u64 64),Z332⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨(R (R (R Z2210 u41 41) u44 44) u47 47),Z6010,(R (R (R Z2210 u41 41) u44 44) u47 47),(R (R (R Z2210 u41 41) u44 44) u47 47)⟩,⟨Z3197,Z6680,Z3197,Z3197⟩⟩,⟨⟨Z558,Z4568,Z558,Z558⟩,⟨(R u29 Z1503 29),Z5261,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2480 80),Z6156,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3491,Z6872,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,Z7390,(R u65 Z27 65)⟩,⟨Z979,(R Z4808 u8 8),Z979,Z979⟩,⟨(R Z1812 u103 103),Z5464,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2731,Z6410,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z185 76),Z4147,Z7618,(R u76 Z185 76)⟩,⟨Z1193,(R Z5057 u84 84),Z1193,Z1193⟩,⟨Z1983,Z5737,Z1983,Z1983⟩,⟨(R u60 Z2962 60),Z6584,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4340 u103 103),(R Z7790 u64 64),(R u80 Z394 80)⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨(R u120 Z3292 120),Z6726,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4648 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6200,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3559,Z6956,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3987 u8 8) u84 84),Z7519,(R u1 Z44 1)⟩,⟨Z998,(R Z4828 u8 8),Z998,Z998⟩,⟨Z1845,Z5523,Z1845,Z1845⟩,⟨Z2777,Z6442,Z2777,Z2777⟩⟩,⟨⟨(R Z268 u8 8),Z4184,Z7710,(R Z268 u8 8)⟩,⟨Z1278,(R Z5075 u84 84),Z1278,Z1278⟩,⟨(R u120 Z2068 120),(R Z5830 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z3002 60),Z6616,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4400,(R Z7819 u44 44),(R u76 Z489 76)⟩,⟨(R u60 Z1422 60),(R Z5165 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2320 109),Z6082,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z6815,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4754 u8 8),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1592 93),(R Z5345 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z6232 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,Z7087,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u8 8),Z7544,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R Z4850 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z5579,Z1861,Z1861⟩,⟨Z2828,Z6518,Z2828,Z2828⟩⟩,⟨⟨Z294,Z4252,Z7735,Z294⟩,⟨Z1335,(R Z5094 u103 103),Z1335,Z1335⟩,⟨(R u46 Z2154 46),Z5974,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3048 u124 124),(R Z6648 u44 44),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z531,Z4526,(R Z7852 u64 64),Z531⟩,⟨(R u93 Z1487 93),(R Z5194 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6120,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3390,(R Z6849 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4772 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6274,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3719,(R Z7181 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R Z7325 u44 44),(R u1 Z11 1)⟩,⟨(R Z930 u84 84),(R (R Z4794 u8 8) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,Z5418,Z1762,Z1762⟩,⟨Z2628,Z6382,Z2628,Z2628⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R Z4128 u84 84),Z7585,(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z4878 u8 8) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1954,Z5701,Z1954,Z1954⟩,⟨(R u49 Z2895 49),Z6560,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4312 u84 84),(R Z7769 u44 44),(R Z349 u103 103)⟩,⟨Z1369,Z5120,Z1369,Z1369⟩,⟨Z2220,Z6018,Z2220,Z2220⟩,⟨(R Z3209 u110 110),(R Z6688 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u76 Z595 76),Z4596,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1507 29),(R Z5269 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z6164,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3498,(R Z6877 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z7494 u44 44),(R u65 Z31 65)⟩,⟨(R Z984 u84 84),(R Z4814 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1817 u103 103),Z5475,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2757 u56 56),Z6418,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4156,Z7625,(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),Z5061,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1999 u37 37) u47 47),(R Z5753 u103 103),(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z2982,Z6592,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z408 1),Z4366,(R Z7798 u44 44),(R u1 Z408 1)⟩,⟨Z1407,Z5148,Z1407,Z1407⟩,⟨Z2269,Z6058,Z2269,Z2269⟩,⟨(R u120 Z3299 120),Z6795,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u76 Z615 76),Z4675,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1556 29),(R Z5329 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R Z6208 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,(R Z7002 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3994 u8 8),Z7523,(R u65 Z64 65)⟩,⟨(R u24 Z1002 24),(R Z4832 u8 8),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1849,Z5531,Z1849,Z1849⟩,⟨Z2801,Z6494,Z2801,Z2801⟩⟩,⟨⟨Z277,(R Z4190 u84 84),(R Z7714 u44 44),Z277⟩,⟨(R u93 Z1292 93),(R Z5079 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2073 120),Z5846,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3011,Z6624,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z499 76),Z4418,(R Z7823 u44 44),(R u76 Z499 76)⟩,⟨(R u60 Z1431 60),(R Z5171 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2324 109),Z6090,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,Z6833,Z3339,Z3339⟩⟩,⟨⟨Z767,(R Z4758 u8 8),Z767,Z767⟩,⟨Z1606,(R Z5353 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6244,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,(R Z7106 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4021 u8 8),(R Z7548 u44 44),(R u1 Z101 1)⟩,⟨Z1095,(R Z4854 u8 8),Z1095,Z1095⟩,⟨Z1865,Z5603,Z1865,Z1865⟩,⟨(R u120 Z2868 120),Z6526,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z298,(R Z4265 u84 84),Z7742,Z298⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨(R u60 Z3054 60),Z6656,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4546,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1491 93),(R Z5202 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6132,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,(R Z6856 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4776 u8 8) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R (R Z5382 u84 84) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6286,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3758,Z7240,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R Z7370 u44 44),(R u65 Z19 65)⟩,⟨Z934,(R Z4800 u8 8),Z934,Z934⟩,⟨Z1786,Z5432,Z1786,Z1786⟩,⟨(R u120 Z2666 120),Z6390,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z4133,(R Z7598 u44 44),(R (R Z166 u8 8) u12 12)⟩,⟨(R u24 Z1149 24),(R Z4887 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1963,Z5719,Z1963,Z1963⟩,⟨(R u113 Z2933 113),(R Z6568 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z4316,(R Z7775 u64 64),Z380⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨Z2229,(R Z6026 u64 64),Z2229,Z2229⟩,⟨(R (R Z3237 u47 47) u61 61),Z6696,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u76 Z600 76),Z4603,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1528 93),Z5296,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z6180,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3505,(R Z6910 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3946,Z7499,(R u1 Z36 1)⟩,⟨(R u24 Z990 24),(R (R Z4818 u8 8) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1822,(R Z5482 u103 103),Z1822,Z1822⟩,⟨Z2768,Z6426,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R Z7696 u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),(R Z5065 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2031,Z5772,Z2031,Z2031⟩,⟨Z2992,(R Z6600 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z465,Z4382,(R (R Z7802 u44 44) u64 64),Z465⟩,⟨Z1411,Z5155,Z1411,Z1411⟩,⟨(R u76 Z2277 76),Z6066,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u120 Z3310 120),Z6801,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4703,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5334 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6216,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R Z7017 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3999 u8 8),Z7533,(R u65 Z68 65)⟩,⟨(R u24 Z1006 24),(R Z4839 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1853,(R Z5543 u103 103),Z1853,Z1853⟩,⟨(R Z2810 u56 56),Z6502,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z285,Z4210,Z7720,Z285⟩,⟨Z1309,(R Z5083 u84 84),Z1309,Z1309⟩,⟨(R Z2078 u103 103),Z5954,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3038,(R Z6632 u44 44),Z3038,Z3038⟩⟩,⟨⟨Z503,Z4444,(R (R Z7831 u44 44) u64 64),Z503⟩,⟨(R u76 Z1451 76),Z5177,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6098 u64 64),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3355,Z6839,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4762 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1639,(R Z5358 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2554 113),Z6258,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3649,(R Z7138 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u8 8),Z7552,(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R (R Z4860 u8 8) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1869,(R Z5627 u103 103),Z1869,Z1869⟩,⟨(R u120 Z2874 120),Z6536,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z315,(R Z4274 u84 84),(R Z7748 u44 44),Z315⟩,⟨Z1351,Z5105,Z1351,Z1351⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨(R (R u60 Z3074 60) u64 64),Z6664,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4552,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1495 93),Z5217,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2433 u103 103),Z6140,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3460,(R Z6862 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4782 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5388 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6358,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3764,(R Z7265 u44 44),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R Z7380 u44 44),(R u65 Z23 65)⟩,⟨Z958,(R Z4804 u8 8),Z958,Z958⟩,⟨Z1791,Z5438,Z1791,Z1791⟩,⟨(R u113 Z2708 113),(R Z6398 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4139,(R Z7613 u44 44),(R u76 Z176 76)⟩,⟨Z1167,(R Z4893 u8 8),Z1167,Z1167⟩,⟨(R Z1972 u110 110),(R Z5727 u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u60 Z2947 60),(R Z6576 u44 44),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z386,Z4333,(R Z7779 u44 44),Z386⟩,⟨Z1388,Z5138,Z1388,Z1388⟩,⟨Z2233,Z6034,Z2233,Z2233⟩,⟨Z3259,Z6704,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4624 u103 103),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u93 Z1532 93),(R Z5314 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,Z6951,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3982 u8 8),Z7514,(R u1 Z40 1)⟩,⟨(R u24 Z994 24),(R Z4824 u8 8),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1830,Z5501,Z1830,Z1830⟩,⟨(R u120 Z2773 120),Z6434,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z247,Z4171,Z7703,Z247⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5071,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2051 u56 56),Z5800,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2996 u124 124),Z6608,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4388,(R Z7811 u64 64),(R Z483 u12 12)⟩,⟨Z1415,Z5159,Z1415,Z1415⟩,⟨(R u76 Z2286 76),(R Z6074 u44 44),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3319,Z6808,Z3319,Z3319⟩⟩,⟨⟨(R Z722 u110 110),Z4732,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1581 93),(R Z5340 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,Z7029,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,(R Z4007 u8 8),Z7540,Z87⟩,⟨Z1042,(R Z4844 u8 8),Z1042,Z1042⟩,⟨Z1857,(R Z5559 u103 103),Z1857,Z1857⟩,⟨(R u120 Z2817 120),Z6510,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z289,Z4232,(R Z7731 u64 64),Z289⟩,⟨Z1327,Z5090,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5962,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R Z6640 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z512,Z4516,(R Z7842 u64 64),Z512⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5185,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6108,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3375,Z6843,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4768 u8 8) u84 84),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R Z1654 u88 88),(R Z5372 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R Z6266 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3690,(R Z7154 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4043 u8 8),Z7557,(R u65 Z125 65)⟩,⟨Z1128,(R (R Z4868 u8 8) u103 103),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z5646,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2883 120),(R Z6544 u44 44),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4280 u84 84),(R Z7752 u44 44),(R Z324 u8 8)⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R Z2187 u110 110),(R Z6002 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6672 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4557 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1499 93),Z5230,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2470 80),Z6148,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3465,(R Z6867 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z904,(R (R Z4786 u8 8) u84 84),Z904,Z904⟩,⟨Z1751,(R (R Z5396 u84 84) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z6366,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3794,(R Z7274 u44 44),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,Z7312,(R u1 Z4 1)⟩,⟨Z927,(R (R (R Z4791 u8 8) u84 84) u103 103),Z927,Z927⟩,⟨Z1759,(R Z5410 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2616 113),(R Z6376 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4122,(R Z7581 u44 44),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R Z4875 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,Z5675,Z1940,Z1940⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6554,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z334,(R Z4306 u84 84),Z7760,Z334⟩,⟨Z1360,Z5117,Z1360,Z1360⟩,⟨(R (R (R Z2211 u41 41) u44 44) u47 47),Z6012,(R (R (R Z2211 u41 41) u44 44) u47 47),(R (R (R Z2211 u41 41) u44 44) u47 47)⟩,⟨(R Z3205 u110 110),Z6682,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z564,Z4588,Z564,Z564⟩,⟨(R u29 Z1504 29),Z5262,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2481 80),Z6158,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3493,(R Z6873 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7490,(R u65 Z28 65)⟩,⟨Z980,(R Z4811 u8 8),Z980,Z980⟩,⟨(R Z1813 u103 103),(R Z5465 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,Z6412,Z2734,Z2734⟩⟩,⟨⟨(R Z190 u84 84),Z4148,Z7620,(R Z190 u84 84)⟩,⟨(R Z1195 u88 88),Z5058,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1984,Z5738,Z1984,Z1984⟩,⟨Z2965,Z6586,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z397 80),Z4351,Z7792,(R u80 Z397 80)⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨Z2239,Z6048,Z2239,Z2239⟩,⟨Z3293,(R Z6772 u44 44),Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4654,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1552,(R Z5320 u84 84),Z1552,Z1552⟩,⟨(R u113 Z2512 113),Z6202,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,(R Z6958 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3988 u8 8) u84 84),Z7520,(R u1 Z45 1)⟩,⟨Z999,(R Z4829 u8 8),Z999,Z999⟩,⟨Z1846,(R Z5524 u103 103),Z1846,Z1846⟩,⟨Z2780,Z6444,Z2780,Z2780⟩⟩,⟨⟨(R Z269 u8 8),Z4186,(R Z7711 u64 64),(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5076 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2069,(R Z5831 u103 103),Z2069,Z2069⟩,⟨(R u60 Z3005 60),Z6618,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z496 76),Z4403,(R Z7820 u44 44),(R u76 Z496 76)⟩,⟨Z1424,(R Z5166 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2321 109),Z6084,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z6817 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z4755 u8 8),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1593 93),(R Z5347 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6238,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,(R Z7088 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4017 u8 8) u103 103),(R Z7545 u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R (R Z4851 u8 8) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z5580,Z1862,Z1862⟩,⟨Z2831,Z6520,Z2831,Z2831⟩⟩,⟨⟨Z295,(R Z4254 u84 84),Z7739,Z295⟩,⟨Z1341,Z5095,Z1341,Z1341⟩,⟨Z2156,Z5976,Z2156,Z2156⟩,⟨(R Z3049 u124 124),(R (R Z6650 u44 44) u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4530,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5197 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6126,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3412,Z6850,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4773 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6276,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3722,Z7207,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R Z7346 u44 44),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),(R (R Z4797 u8 8) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,Z5422,Z1763,Z1763⟩,⟨(R u60 Z2648 60),Z6384,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z4130,Z7586,(R (R Z163 u8 8) u12 12)⟩,⟨Z1146,(R (R Z4881 u8 8) u103 103),Z1146,Z1146⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨(R u49 Z2908 49),Z6562,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4313,Z7770,(R Z350 u103 103)⟩,⟨Z1370,Z5122,Z1370,Z1370⟩,⟨Z2223,Z6020,Z2223,Z2223⟩,⟨Z3211,Z6690,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4599,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1508 29),Z5278,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),(R Z6166 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R Z6882 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7495,(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R Z4815 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u120 Z2762 120),Z6420,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4159 u103 103),(R Z7629 u64 64),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z5062,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2001 u37 37) u47 47),Z5754,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z2989,Z6594,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z420 1),Z4368,(R Z7799 u44 44),(R u1 Z420 1)⟩,⟨Z1408,Z5150,Z1408,Z1408⟩,⟨Z2270,Z6060,Z2270,Z2270⟩,⟨Z3300,Z6798,Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4687,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5330 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6210,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,(R Z7009 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3996 u8 8),(R Z7524 u44 44),(R u65 Z65 65)⟩,⟨Z1003,(R Z4833 u8 8),Z1003,Z1003⟩,⟨Z1850,Z5535,Z1850,Z1850⟩,⟨Z2803,Z6496,Z2803,Z2803⟩⟩,⟨⟨Z281,Z4194,(R Z7715 u44 44),Z281⟩,⟨(R u93 Z1293 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,Z5852,Z2074,Z2074⟩,⟨Z3015,(R Z6626 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u76 Z500 76),Z4420,(R Z7825 u44 44),(R u76 Z500 76)⟩,⟨Z1440,Z5172,Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z6092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z6834,Z3351,Z3351⟩⟩,⟨⟨Z776,(R Z4759 u8 8),Z776,Z776⟩,⟨(R u24 Z1611 24),(R Z5354 u84 84),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2551 113),Z6252,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,(R Z7121 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4023 u8 8),(R Z7549 u44 44),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),(R Z4857 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1866,Z5606,Z1866,Z1866⟩,⟨(R u120 Z2869 120),Z6528,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z299,(R Z4266 u84 84),Z7743,Z299⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨Z2176,Z5988,Z2176,Z2176⟩,⟨(R u60 Z3056 60),Z6658,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4548,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1492 93),(R Z5203 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z6134,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4777 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5383 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R Z6292 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,(R Z7241 u44 44),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7377 u44 44),(R u65 Z20 65)⟩,⟨Z936,(R Z4801 u8 8),Z936,Z936⟩,⟨Z1787,Z5433,Z1787,Z1787⟩,⟨(R (R Z2678 u84 84) u124 124),Z6392,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z4134,(R Z7604 u64 64),(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1154 24),(R Z4888 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨(R u113 Z2934 113),Z6570,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z381 80),Z4318,(R Z7776 u44 44),(R u80 Z381 80)⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨Z2230,(R Z6028 u64 64),Z2230,Z2230⟩,⟨Z3242,(R Z6698 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z601 76),Z4604,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1529 93),Z5305,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2498 49),Z6182,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3506,(R Z6925 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u8 8),(R Z7500 u64 64),(R u1 Z37 1)⟩,⟨Z991,(R Z4819 u8 8),Z991,Z991⟩,⟨Z1824,(R Z5483 u103 103),Z1824,Z1824⟩,⟨Z2769,Z6428,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z4167,Z7697,(R u65 Z233 65)⟩,⟨(R u24 Z1206 24),Z5066,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2032,Z5781,Z2032,Z2032⟩,⟨(R Z2993 u124 124),(R Z6602 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z466,Z4385,Z7806,Z466⟩,⟨Z1412,Z5156,Z1412,Z1412⟩,⟨Z2279,Z6068,Z2279,Z2279⟩,⟨(R Z3313 u124 124),Z6803,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨(R u29 Z1568 29),(R Z5335 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6218,Z2522,Z2522⟩,⟨Z3614,(R Z7019 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4000 u8 8),Z7534,(R u65 Z69 65)⟩,⟨(R u24 Z1007 24),(R Z4840 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1854,(R Z5551 u103 103),Z1854,Z1854⟩,⟨(R Z2811 u56 56),Z6504,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z286,Z4211,(R Z7722 u64 64),Z286⟩,⟨Z1321,(R Z5086 u84 84),Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5956,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,(R Z6634 u44 44),Z3041,Z3041⟩⟩,⟨⟨Z504,Z4470,(R (R Z7832 u44 44) u64 64),Z504⟩,⟨(R (R Z1461 u84 84) u124 124),Z5178,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6100 u64 64),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3357,Z6840,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4763 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1644 80),(R Z5363 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),Z6260,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,(R Z7145 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4031 u8 8),Z7554,(R u65 Z116 65)⟩,⟨Z1114,(R Z4863 u8 8),Z1114,Z1114⟩,⟨Z1870,Z5633,Z1870,Z1870⟩,⟨(R u120 Z2877 120),Z6538,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z320,(R Z4275 u84 84),(R Z7749 u44 44),Z320⟩,⟨Z1352,Z5106,Z1352,Z1352⟩,⟨(R Z2183 u110 110),Z5996,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6666,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4553,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),Z5226,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z6142 u44 44),Z2435,Z2435⟩,⟨Z3462,(R Z6863 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4783 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R Z5389 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6360,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3765,Z7269,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7381 u44 44),(R u65 Z24 65)⟩,⟨Z959,(R (R Z4805 u8 8) u103 103),Z959,Z959⟩,⟨Z1799,Z5441,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R Z6400 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4140,(R Z7614 u44 44),(R u76 Z178 76)⟩,⟨Z1186,(R Z4896 u8 8),Z1186,Z1186⟩,⟨(R Z1974 u110 110),(R Z5730 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2952,Z6578,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z388 80),Z4334,(R (R Z7781 u44 44) u64 64),(R u80 Z388 80)⟩,⟨Z1391,Z5139,Z1391,Z1391⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨Z3260,(R Z6706 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z605 76),(R Z4628 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1533 93),(R Z5316 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6194,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R Z6952 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3983 u8 8),(R Z7515 u44 44),(R u1 Z41 1)⟩,⟨(R u24 Z995 24),(R Z4825 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1831,Z5502,Z1831,Z1831⟩,⟨(R u120 Z2774 120),Z6436,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z255,Z4172,(R Z7704 u64 64),Z255⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5072,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5802,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2997,Z6610,Z2997,Z2997⟩⟩,⟨⟨(R Z485 u12 12),(R Z4390 u103 103),(R Z7816 u64 64),(R Z485 u12 12)⟩,⟨(R u60 Z1417 60),Z5160,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2289 u124 124),(R Z6076 u44 44),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3320,(R Z6811 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z724,(R Z4751 u8 8),Z724,Z724⟩,⟨(R u93 Z1583 93),(R Z5341 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6226,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z7046 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R Z4008 u8 8),Z7541,Z88⟩,⟨(R u93 Z1070 93),(R Z4847 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z5560 u103 103),Z1858,Z1858⟩,⟨(R u120 Z2818 120),Z6512,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z290,Z4235,(R Z7732 u64 64),Z290⟩,⟨Z1329,Z5091,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z5964,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,(R Z6642 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z524,Z4518,Z7844,Z524⟩,⟨(R u93 Z1484 93),Z5186,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6114,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3382,Z6846,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4769 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1659,(R Z5373 u84 84),Z1659,Z1659⟩,⟨Z2574,(R Z6268 u44 44),Z2574,Z2574⟩,⟨Z3691,(R (R Z7157 u44 44) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4044 u8 8),Z7558,(R u65 Z126 65)⟩,⟨Z1138,(R Z4869 u8 8),Z1138,Z1138⟩,⟨(R Z1920 u103 103),Z5656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2887 120),Z6546,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4282 u84 84) u103 103),(R (R Z7753 u44 44) u64 64),(R Z325 u8 8)⟩,⟨Z1356,Z5110,Z1356,Z1356⟩,⟨(R Z2188 u110 110),(R Z6004 u44 44),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6674,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,(R Z4558 u103 103),Z551,Z551⟩,⟨Z1500,Z5233,Z1500,Z1500⟩,⟨(R u80 Z2471 80),Z6150,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3467,(R (R Z6868 u44 44) u64 64),Z3467,Z3467⟩⟩,⟨⟨Z906,(R (R Z4787 u8 8) u84 84),Z906,Z906⟩,⟨Z1752,(R Z5398 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2612 113),Z6368,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3795,(R Z7275 u44 44),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R Z7313 u44 44),(R u1 Z5 1)⟩,⟨Z928,(R (R Z4792 u8 8) u84 84),Z928,Z928⟩,⟨Z1760,(R Z5411 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z139,Z4123,Z7582,Z139⟩,⟨(R Z1143 u88 88),(R (R Z4876 u8 8) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5688,Z1943,Z1943⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6556,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z347,(R Z4308 u84 84),Z7761,Z347⟩,⟨Z1363,Z5118,Z1363,Z1363⟩,⟨(R (R (R Z2212 u41 41) u44 44) u47 47),Z6014,(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R Z2212 u41 41) u44 44) u47 47)⟩,⟨(R Z3207 u110 110),Z6684,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4590 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),Z5263,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u110 110),Z6160,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3495,Z6875,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7492,(R u65 Z29 65)⟩,⟨Z982,(R Z4812 u8 8),Z982,Z982⟩,⟨(R Z1814 u103 103),(R Z5473 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2742,Z6414,Z2742,Z2742⟩⟩,⟨⟨Z194,Z4151,Z7621,Z194⟩,⟨(R Z1196 u88 88),Z5059,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,Z5745,Z1987,Z1987⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨(R Z402 u88 88),Z4352,(R Z7796 u64 64),(R Z402 u88 88)⟩,⟨Z1404,Z5146,Z1404,Z1404⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨Z3294,Z6774,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4655,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5321 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6204,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z6989,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u8 8),(R Z7521 u64 64),(R u65 Z62 65)⟩,⟨(R u24 Z1000 24),(R (R Z4830 u8 8) u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨Z2785,(R Z6446 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z270 u8 8),Z4187,(R Z7712 u44 44),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5077 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2070 120),Z5838,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3006 60),Z6620,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u76 Z497 76),Z4414,(R Z7821 u44 44),(R u76 Z497 76)⟩,⟨(R u60 Z1426 60),(R Z5167 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z6086,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,Z6829,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z755 80),(R Z4756 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),(R Z5350 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z6240,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,Z7091,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4019 u8 8) u103 103),(R Z7546 u44 44),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),(R Z4852 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1863,Z5593,Z1863,Z1863⟩,⟨(R Z2839 u103 103),Z6522,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z296,(R Z4256 u84 84),(R Z7740 u64 64),Z296⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨Z2165,Z5978,Z2165,Z2165⟩,⟨(R Z3050 u124 124),(R (R Z6652 u44 44) u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4532,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),(R Z5198 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6128,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,Z6854,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z827 80),(R Z4774 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5380 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6278,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3724,(R Z7208 u44 44),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7355 u44 44),(R u1 Z13 1)⟩,⟨(R Z932 u84 84),(R (R Z4798 u8 8) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,(R Z5423 u103 103),Z1765,Z1765⟩,⟨(R Z2651 u56 56),Z6386,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z164 u8 8),Z4131,(R Z7587 u64 64),(R Z164 u8 8)⟩,⟨(R Z1147 u88 88),(R (R Z4882 u8 8) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R Z5717 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2921 113),Z6564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4314,Z7771,(R Z351 u103 103)⟩,⟨Z1380,Z5125,Z1380,Z1380⟩,⟨Z2224,Z6022,Z2224,Z2224⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6692,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4600,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1509 29),Z5280,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),(R Z6168 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3501,(R Z6883 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7496,(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R Z4816 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨(R u120 Z2763 120),(R Z6422 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4160 u103 103),(R Z7631 u64 64),(R u65 Z226 65)⟩,⟨Z1200,Z5063,Z1200,Z1200⟩,⟨(R (R Z2003 u37 37) u47 47),(R Z5762 u103 103),(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨Z2990,Z6596,Z2990,Z2990⟩⟩,⟨⟨Z455,Z4374,(R Z7800 u44 44),Z455⟩,⟨Z1409,Z5151,Z1409,Z1409⟩,⟨(R u76 Z2272 76),Z6062,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u120 Z3304 120),(R Z6799 u44 44),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4688,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5331 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,Z7011,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3997 u8 8),Z7531,(R u65 Z66 65)⟩,⟨Z1004,(R Z4836 u8 8),Z1004,Z1004⟩,⟨Z1851,Z5537,Z1851,Z1851⟩,⟨Z2807,Z6498,Z2807,Z2807⟩⟩,⟨⟨Z282,Z4196,(R Z7716 u44 44),Z282⟩,⟨Z1304,(R Z5081 u84 84),Z1304,Z1304⟩,⟨(R u120 Z2075 120),Z5855,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3018,(R Z6628 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z501 76),Z4424,(R (R Z7826 u44 44) u64 64),(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),Z5173,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4760 u8 8) u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5355 u84 84) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6254,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,(R Z7127 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4024 u8 8),(R Z7550 u44 44),(R u1 Z103 1)⟩,⟨(R u24 Z1107 24),(R Z4858 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1867,Z5608,Z1867,Z1867⟩,⟨(R u120 Z2871 120),(R Z6532 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z300,(R Z4270 u84 84),Z7746,Z300⟩,⟨Z1349,Z5102,Z1349,Z1349⟩,⟨Z2177,Z5990,Z2177,Z2177⟩,⟨(R u60 Z3061 60),Z6660,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4550,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1493 93),Z5208,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6136,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3427,Z6858,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4778 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z5384 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3762,(R Z7250 u44 44),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7378 u44 44),(R u65 Z21 65)⟩,⟨Z941,(R Z4802 u8 8),Z941,Z941⟩,⟨Z1788,Z5434,Z1788,Z1788⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z172 76),Z4135,(R Z7605 u44 44),(R u76 Z172 76)⟩,⟨(R u24 Z1155 24),(R Z4889 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨Z2942,Z6572,Z2942,Z2942⟩⟩,⟨⟨Z383,Z4322,(R Z7777 u44 44),Z383⟩,⟨Z1384,Z5131,Z1384,Z1384⟩,⟨Z2231,Z6030,Z2231,Z2231⟩,⟨Z3243,(R Z6700 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4616,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1530 93),Z5306,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6184,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,Z6946,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3979 u8 8),Z7512,(R u1 Z38 1)⟩,⟨Z992,(R Z4820 u8 8),Z992,Z992⟩,⟨Z1825,Z5489,Z1825,Z1825⟩,⟨(R u120 Z2771 120),Z6430,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R Z7698 u44 44),(R u65 Z239 65)⟩,⟨(R u24 Z1212 24),Z5067,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2035,Z5796,Z2035,Z2035⟩,⟨(R Z2994 u124 124),(R Z6604 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z478,Z4386,(R Z7807 u64 64),Z478⟩,⟨Z1413,(R Z5157 u103 103),Z1413,Z1413⟩,⟨(R u76 Z2281 76),Z6070,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3317,(R Z6805 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z689 46),Z4707,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u29 Z1569 29),(R Z5338 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z6220,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,(R (R Z7021 u44 44) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4002 u8 8),(R Z7538 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z1008 24),(R (R Z4841 u8 8) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1855,Z5552,Z1855,Z1855⟩,⟨(R Z2812 u56 56),(R Z6506 u44 44),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z287,Z4212,Z7725,Z287⟩,⟨Z1322,(R Z5087 u84 84),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z5958,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3042,(R Z6636 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z505,Z4476,Z7835,Z505⟩,⟨(R u29 Z1469 29),Z5181,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6102,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3359,(R Z6841 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4766 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1648 80),(R (R Z5365 u84 84) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2556 113),Z6262,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3684,(R Z7152 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u8 8),Z7555,(R u65 Z117 65)⟩,⟨Z1120,(R Z4866 u8 8),Z1120,Z1120⟩,⟨(R u109 Z1905 109),Z5638,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2878 120),Z6540,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4276 u84 84),(R Z7750 u44 44),(R Z321 u8 8)⟩,⟨Z1353,(R Z5107 u103 103),Z1353,Z1353⟩,⟨(R Z2184 u110 110),Z5998,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6668,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),Z4554,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1497 93),(R Z5227 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z6144 u44 44),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3463,(R Z6864 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z883,(R (R Z4784 u8 8) u84 84),Z883,Z883⟩,⟨Z1737,(R (R Z5391 u84 84) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z6362,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3774,(R Z7272 u44 44),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R (R Z7382 u44 44) u64 64),(R u65 Z25 65)⟩,⟨Z960,(R Z4806 u8 8),Z960,Z960⟩,⟨Z1800,Z5449,Z1800,Z1800⟩,⟨(R u113 Z2714 113),Z6406,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z180,Z4143,(R Z7616 u44 44),Z180⟩,⟨Z1187,(R Z4897 u8 8),Z1187,Z1187⟩,⟨(R Z1975 u110 110),Z5733,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u60 Z2958 60),Z6580,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z390 80),Z4336,(R Z7786 u64 64),(R u80 Z390 80)⟩,⟨Z1394,(R Z5140 u103 103),Z1394,Z1394⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨Z3261,(R Z6708 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z606 76),(R Z4631 u103 103),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1534 93),(R Z5317 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3550,Z6953,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3985 u8 8) u84 84),Z7516,(R u1 Z42 1)⟩,⟨(R u24 Z996 24),(R Z4826 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1834,Z5512,Z1834,Z1834⟩,⟨(R u120 Z2775 120),Z6438,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z256,Z4182,(R Z7705 u44 44),Z256⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5073 u84 84),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5810,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2998 u124 124),Z6612,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4392 u103 103),(R Z7817 u64 64),(R u76 Z486 76)⟩,⟨Z1418,Z5163,Z1418,Z1418⟩,⟨(R u109 Z2318 109),Z6078,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z6812,Z3323,Z3323⟩⟩,⟨⟨Z741,(R (R Z4752 u8 8) u84 84),Z741,Z741⟩,⟨(R u93 Z1590 93),(R Z5342 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6228,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R Z7061 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4012 u8 8),Z7542,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z4848 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,(R Z5561 u103 103),Z1859,Z1859⟩,⟨(R u120 Z2820 120),Z6514,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z291,Z4246,Z7733,Z291⟩,⟨Z1330,Z5092,Z1330,Z1330⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨(R Z3046 u124 124),(R Z6644 u44 44),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z525,Z4520,Z7846,Z525⟩,⟨(R u93 Z1485 93),Z5192,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6116,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3384,(R Z6847 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4770 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5374 u84 84) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6270,Z2575,Z2575⟩,⟨Z3696,Z7165,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4046 u8 8),Z7559,(R u65 Z127 65)⟩,⟨Z1139,(R Z4870 u8 8),Z1139,Z1139⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6548,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z329,(R (R Z4284 u84 84) u103 103),Z7754,Z329⟩,⟨Z1357,Z5113,Z1357,Z1357⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨Z3158,Z6676,Z3158,Z3158⟩⟩,⟨⟨Z554,(R Z4560 u103 103),Z554,Z554⟩,⟨(R u29 Z1501 29),Z5242,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2478,Z6152,Z2478,Z2478⟩,⟨Z3488,Z6869,Z3488,Z3488⟩⟩,⟨⟨Z907,(R (R Z4788 u8 8) u84 84),Z907,Z907⟩,⟨Z1753,(R Z5401 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2613 113),Z6370,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3799,(R (R Z7277 u44 44) u64 64),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,Z7318,(R u1 Z8 1)⟩,⟨Z929,(R (R Z4793 u8 8) u84 84),Z929,Z929⟩,⟨Z1761,(R Z5417 u84 84),Z1761,Z1761⟩,⟨Z2626,Z6380,Z2626,Z2626⟩⟩,⟨⟨Z141,(R Z4126 u84 84),Z7583,Z141⟩,⟨(R Z1144 u88 88),(R (R Z4877 u8 8) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1951,Z5700,Z1951,Z1951⟩,⟨Z2893,Z6558,Z2893,Z2893⟩⟩,⟨⟨(R Z348 u103 103),(R Z4310 u84 84),(R Z7762 u64 64),(R Z348 u103 103)⟩,⟨Z1368,(R Z5119 u103 103),Z1368,Z1368⟩,⟨Z2217,Z6016,Z2217,Z2217⟩,⟨(R Z3208 u110 110),(R Z6686 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4592 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1506 29),Z5266,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z6162,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,Z6876,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,Z7493,(R u65 Z30 65)⟩,⟨(R Z983 u84 84),(R Z4813 u8 8),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1815,Z5474,Z1815,Z1815⟩,⟨Z2754,Z6416,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z4155,(R Z7622 u64 64),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5060,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨Z2979,Z6590,Z2979,Z2979⟩⟩,⟨⟨Z406,Z4362,(R Z7797 u44 44),Z406⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨(R u120 Z3298 120),Z6793,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u76 Z611 76),Z4668,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1555 29),(R Z5328 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z6206 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,(R Z6994 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3992 u8 8),Z7522,(R u65 Z63 65)⟩,⟨(R u24 Z1001 24),(R Z4831 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1848,Z5527,Z1848,Z1848⟩,⟨Z2787,(R Z6448 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z276,Z4188,(R Z7713 u44 44),Z276⟩,⟨(R u93 Z1287 93),(R Z5078 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2072 120),Z5845,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z3009 60),Z6622,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z498 76),Z4416,(R (R Z7822 u44 44) u64 64),(R u76 Z498 76)⟩,⟨(R u60 Z1428 60),(R Z5170 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z6832 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z759 80),(R Z4757 u8 8),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),(R Z5352 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z6242,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R Z7100 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4020 u8 8) u103 103),(R Z7547 u44 44),(R u1 Z100 1)⟩,⟨Z1091,(R Z4853 u8 8),Z1091,Z1091⟩,⟨Z1864,Z5601,Z1864,Z1864⟩,⟨(R u120 Z2867 120),Z6524,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z297,(R Z4258 u84 84),(R Z7741 u44 44),Z297⟩,⟨Z1344,Z5097,Z1344,Z1344⟩,⟨Z2170,Z5980,Z2170,Z2170⟩,⟨Z3051,Z6654,Z3051,Z3051⟩⟩,⟨⟨(R Z536 u12 12),Z4535,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5199 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z6130,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3417,(R Z6855 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4775 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5381 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6280,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3756,(R Z7220 u44 44),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R Z7363 u44 44),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R Z4799 u8 8),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1770,Z5426,Z1770,Z1770⟩,⟨(R u120 Z2660 120),Z6388,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z165 u12 12),Z4132,(R Z7590 u44 44),(R Z165 u12 12)⟩,⟨Z1148,(R Z4884 u8 8),Z1148,Z1148⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R u113 Z2927 113),(R Z6566 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4315,Z7774,(R Z352 u103 103)⟩,⟨Z1381,Z5126,Z1381,Z1381⟩,⟨Z2225,Z6024,Z2225,Z2225⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6694,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4602,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u93 Z1527 93),Z5293,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2495 49),Z6178,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3503,Z6907,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,(R Z3910 u84 84),Z7498,Z35⟩,⟨Z988,(R Z4817 u8 8),Z988,Z988⟩,⟨Z1821,Z5480,Z1821,Z1821⟩,⟨(R u120 Z2764 120),(R Z6424 u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4163,(R Z7690 u44 44),(R u65 Z227 65)⟩,⟨(R u24 Z1202 24),Z5064,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2030,(R Z5767 u103 103),Z2030,Z2030⟩,⟨Z2991,(R Z6598 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z459,Z4378,(R Z7801 u44 44),Z459⟩,⟨Z1410,Z5152,Z1410,Z1410⟩,⟨(R u76 Z2275 76),Z6064,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u120 Z3305 120),Z6800,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4691,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6214,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3596,(R Z7016 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3998 u8 8),(R Z7532 u44 44),(R u65 Z67 65)⟩,⟨Z1005,(R Z4838 u8 8),Z1005,Z1005⟩,⟨Z1852,Z5542,Z1852,Z1852⟩,⟨(R Z2809 u56 56),Z6500,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z283,Z4204,(R (R Z7717 u44 44) u64 64),Z283⟩,⟨Z1307,(R Z5082 u84 84),Z1307,Z1307⟩,⟨(R u120 Z2076 120),Z5868,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3037,(R Z6630 u44 44),Z3037,Z3037⟩⟩,⟨⟨Z502,Z4426,(R Z7830 u44 44),Z502⟩,⟨(R u76 Z1445 76),Z5176,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6096,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3353,(R Z6838 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z807 80),(R Z4761 u8 8),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1638 80),(R Z5357 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2553 113),Z6256,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3647,(R Z7130 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4027 u8 8),(R (R Z7551 u44 44) u64 64),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),(R Z4859 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1868,Z5620,Z1868,Z1868⟩,⟨(R u120 Z2872 120),Z6534,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z314,(R Z4273 u84 84),(R Z7747 u64 64),Z314⟩,⟨Z1350,Z5104,Z1350,Z1350⟩,⟨Z2178,Z5992,Z2178,Z2178⟩,⟨(R u60 Z3067 60),Z6662,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z543 76),Z4551,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6138,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3428,Z6861,Z3428,Z3428⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4779 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z5385 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3763,(R Z7258 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R Z7379 u44 44),(R u65 Z22 65)⟩,⟨Z957,(R Z4803 u8 8),Z957,Z957⟩,⟨Z1789,Z5436,Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z6396,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z174,Z4136,(R Z7612 u44 44),Z174⟩,⟨(R u24 Z1158 24),(R Z4892 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1971 u110 110),(R Z5725 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2946,(R Z6574 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z384 80),Z4326,(R Z7778 u44 44),(R u80 Z384 80)⟩,⟨Z1385,Z5133,Z1385,Z1385⟩,⟨Z2232,Z6032,Z2232,Z2232⟩,⟨Z3258,Z6702,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4619,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5313 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,Z6950,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3980 u8 8),Z7513,(R u1 Z39 1)⟩,⟨Z993,(R Z4821 u8 8),Z993,Z993⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨(R u120 Z2772 120),Z6432,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z244,Z4170,Z7702,Z244⟩,⟨(R (R u24 Z1223 24) u56 56),Z5068,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2041,Z5797,Z2041,Z2041⟩,⟨(R Z2995 u124 124),Z6606,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z482 u12 12),Z4387,Z7810,(R Z482 u12 12)⟩,⟨Z1414,Z5158,Z1414,Z1414⟩,⟨(R u76 Z2283 76),Z6072,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3318,Z6807,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z708 80),Z4730,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),(R Z5339 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6222,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,Z7028,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4006 u8 8),(R Z7539 u44 44),(R u65 Z71 65)⟩,⟨Z1009,(R Z4843 u8 8),Z1009,Z1009⟩,⟨Z1856,Z5554,Z1856,Z1856⟩,⟨(R u120 Z2815 120),(R Z6508 u44 44),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z288,Z4216,(R Z7729 u64 64),Z288⟩,⟨Z1323,Z5089,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z5960,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,(R Z6638 u44 44),Z3043,Z3043⟩⟩,⟨⟨Z510,Z4495,(R Z7841 u64 64),Z510⟩,⟨(R u29 Z1473 29),Z5182,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6106,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3373,Z6842,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z812 80),(R Z4767 u8 8),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u80 Z1651 80),(R Z5368 u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2557 113),Z6264,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3689,(R Z7153 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4042 u8 8),(R Z7556 u64 64),(R u65 Z118 65)⟩,⟨Z1127,(R Z4867 u8 8),Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2880 120),(R Z6542 u44 44),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4278 u84 84),(R Z7751 u44 44),(R Z323 u8 8)⟩,⟨Z1354,Z5108,Z1354,Z1354⟩,⟨(R Z2185 u110 110),Z6000,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6670 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),Z4556,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1498 93),Z5228,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2468 80),Z6146,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3464,(R Z6866 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z894,(R (R Z4785 u8 8) u84 84),Z894,Z894⟩,⟨Z1749,(R (R Z5392 u84 84) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6364,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3793,(R Z7273 u44 44),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7387 u64 64),(R u65 Z26 65)⟩,⟨Z962,(R Z4807 u8 8),Z962,Z962⟩,⟨Z1811,Z5459,Z1811,Z1811⟩,⟨(R u113 Z2719 113),Z6408,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4146,(R (R Z7617 u44 44) u64 64),(R u76 Z182 76)⟩,⟨Z1192,(R Z4903 u8 8),Z1192,Z1192⟩,⟨(R Z1976 u110 110),Z5736,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u60 Z2959 60),Z6582,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z392,(R Z4338 u103 103),Z7789,Z392⟩,⟨Z1395,Z5141,Z1395,Z1395⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨Z3263,(R Z6712 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z607 76),(R Z4644 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1535 93),(R Z5318 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3555,Z6955,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3986 u8 8) u84 84),Z7517,(R u1 Z43 1)⟩,⟨Z997,(R Z4827 u8 8),Z997,Z997⟩,⟨Z1837,Z5516,Z1837,Z1837⟩,⟨(R u120 Z2776 120),Z6440,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z267,Z4183,Z7709,Z267⟩,⟨(R u29 Z1255 29),(R Z5074 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,(R Z5818 u103 103),Z2067,Z2067⟩,⟨Z2999,Z6614,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z488 76),Z4396,(R Z7818 u44 44),(R u76 Z488 76)⟩,⟨(R u60 Z1420 60),Z5164,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),Z6080,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z6813,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4753 u8 8),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1591 93),(R Z5343 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6230 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,Z7082,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4015 u8 8),Z7543,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R Z4849 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5567,Z1860,Z1860⟩,⟨(R u120 Z2822 120),Z6516,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z293,Z4248,(R Z7734 u44 44),Z293⟩,⟨Z1333,Z5093,Z1333,Z1333⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R Z3047 u124 124),(R Z6646 u44 44),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z528,(R Z4524 u103 103),(R Z7848 u64 64),Z528⟩,⟨(R u93 Z1486 93),(R Z5193 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6118,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4771 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5375 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6272,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3716,(R Z7169 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4047 u8 8),(R Z7565 u64 64),(R u65 Z128 65)⟩,⟨Z1140,(R Z4871 u8 8),Z1140,Z1140⟩,⟨Z1936,(R Z5664 u103 103),Z1936,Z1936⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6550,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z331,(R Z4288 u84 84),Z7757,Z331⟩,⟨Z1358,Z5114,Z1358,Z1358⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨Z3195,Z6678,Z3195,Z3195⟩⟩,⟨⟨Z557,Z4564,Z557,Z557⟩,⟨(R u29 Z1502 29),Z5253,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2479 80),Z6154,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3489,Z6871,Z3489,Z3489⟩⟩,⟨⟨Z908,(R (R Z4789 u8 8) u84 84),Z908,Z908⟩,⟨Z1755,(R Z5402 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6372,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3800,Z7285,Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41794 ok41794)
