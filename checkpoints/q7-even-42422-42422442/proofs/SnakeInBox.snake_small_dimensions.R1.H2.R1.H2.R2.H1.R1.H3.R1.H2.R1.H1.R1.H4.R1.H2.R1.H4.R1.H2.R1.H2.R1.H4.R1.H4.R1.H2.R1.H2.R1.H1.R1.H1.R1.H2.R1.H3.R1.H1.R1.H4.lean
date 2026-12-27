import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 1153056753127964760) (lf 57349)) (node (lf 1384489) (lf 7527046288075924013086) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 116561923440716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 891820487486259268) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 1144021519413788718) (lf 13624254603) (lf 13624254603)) (node (lf 7583686701) (lf 864783494948585512) (lf 7583686701) (lf 7583686701)) (node (lf 16309215443) (lf 16845439064) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 134149814779992) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650343447) (lf 6346391613663047041048) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 819750794927980590) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 1130494776941264932) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 7305793440084505690132) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 711654510547943452) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 105565330604086) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 891803991590617126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 13087146019) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 7822284265248361283614) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 1144037459110920270) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 130851011412056) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046286980775231620) (lf 1135014321366990912) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 11275206696) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 107762542542916) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980596) (lf 828753600431194150) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879239) (lf 94568200896536) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511025036863824265240) (lf 109962840309806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 1130533259983028262) (lf 1810525) (lf 1810525)) (node (lf 70926889525345) (lf 828744800714293270) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 794653) (lf 7084324429206577840156) (lf 794653) (lf 794653)) (node (lf 12953575607) (lf 123157516910646) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 108861047504966) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 8560181064089500958776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 783715955963707422) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 1008893185466564638) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468997) (lf 14362214486) (lf 59929625468997) (lf 59929625468997)) (node (lf 1067481769849749676) (lf 81373391061012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 1335374) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 810742498443296812) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215052822) (lf 138001058480184) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 1062957273729302596) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1677910037) (lf 100065759117336) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495894168) (lf 1008901981559586862) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353237) (lf 107762542116932) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 9076870023447705403414) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 7379562406379015110684) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 12885540928) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 130851414278254) (lf 15906676901) (lf 15906676901)) (node (lf 3293529) (lf 1062957271447437380) (lf 3293529) (lf 3293529)))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 9371720700947792756776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 10403037320) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 891803995080278054) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339658901) (lf 139651063988336) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 963864885774172204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 1130531059751780372) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419772) (lf 1071986463216615532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101165338624136) (lf 1143997876692172824) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056371) (lf 918833287546896436) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130537660177088582) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 8560181053094384680996) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120685952419553314) (lf 954848890426392604) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 1144019866925006912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 882795696045457444) (lf 16040927463) (lf 16040927463)) (node (lf 3211625) (lf 9003056051943247773766) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548871) (lf 3391869) (lf 9445804952201567518828) (lf 548871)) (node (lf 3825541159) (lf 783713201815928862) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575462789314) (lf 123158993305676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108474212521) (lf 1071964472581406788) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925743) (lf 109962437656616) (lf 925743) (lf 925743)) (node (lf 64327403610181) (lf 138004548092012) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 1099008060846669932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84022336846697872777953286) (lf 711652309242986520) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 9076689878363098628116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 6420223628153316507676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091053) (lf 900819988549009462) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1099008061853302892) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 9002902911963730853926) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 9371810767442782191646) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012101) (lf 17046683726) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1099005861554978920) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206178758790) (lf 963880282359513160) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 139649252048936) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 16845471832) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135041811574325428) (lf 1044926382545371174) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782145171) (lf 7084333434206809341976) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974313) (lf 9298077843139431333934) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321693) (lf 1130511270958104632) (lf 6510321693) (lf 6510321693)) (node (lf 141304359002337) (lf 9445615753738217619478) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 794689) (lf 94568469331996) (lf 794689) (lf 794689)) (node (lf 12819292335) (lf 139650191573046) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 130851280060526) (lf 7047258149) (lf 7047258149)) (node (lf 3440975) (lf 9076689898154307928120) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764917767) (lf 878307491057238046) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 1144001175227334686) (lf 1417261) (lf 1417261)) (node (lf 1495254456089550916) (lf 15033303136) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 1957999) (lf 107761670127684) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 14228676692) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859493557) (lf 7084369473998944649260) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164759) (lf 138004279705704) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280234678) (lf 1044943974731415622) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3825410069) (lf 864774696573861912) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558540946620442) (lf 11677859886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 1062957274601717828) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 6789149506826970382372) (lf 3195157) (lf 3195157))) (node (node (lf 125905424130181) (lf 8265006121918684200988) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441922744) (lf 116561118134336) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074085041038983332) (lf 675621317093015572) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473755) (lf 9003056050843736145988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92919001325701) (lf 918841537910636588) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384971431) (lf 7895990182247599030312) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262753983479878) (lf 85222218596374) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 70926084202601) (lf 1044936278015803448) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136316053) (lf 5829873772398985314328) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 9298167914032467279916) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 1153059503249293332) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719085) (lf 1108016359747272814) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302683) (lf 1008889886931681304) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 98963563331636) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 138004279394392) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 1107975676206186532) (lf 3211559) (lf 3211559))) (node (node (lf 100617059377319) (lf 963856089681149980) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 112163608428616) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 1062939681140604964) (lf 16577847527) (lf 16577847527)) (node (lf 3244397) (lf 9445795924111591833670) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 95668115193886) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575395639430) (lf 139651667968076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541313192) (lf 108860778676294) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95118293049477) (lf 918841539252813888) (lf 95118293049477) (lf 95118293049477)) (node (lf 925741) (lf 11274928168) (lf 925741) (lf 925741)) (node (lf 102762974726248130400632852) (lf 135250333204598) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 747680011045355542) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84023517546408279848181766) (lf 9297870665461944008728) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1130538757407031332) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 9076861015148939018260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509813789) (lf 7527028272577902870556) (lf 6509813789) (lf 6509813789)) (node (lf 4362592311) (lf 9298077847537477845046) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515)) (node (lf 3342661) (lf 9445777892120896274470) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 878296495806578716) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 9298077834343338311710) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044945627757707400) (lf 123159530176596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016382146554406048989228) (lf 1099008060578234476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95668115988614) (lf 13423370312) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864357) (lf 8264925065921484406828) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 138004548124780) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162423) (lf 1153012773602459686) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782145159) (lf 95667712540696) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107875993) (lf 1135002771931119662) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369933) (lf 1062950677531951160) (lf 8389369933) (lf 8389369933)) (node (lf 141304291885280) (lf 9445624760937472376854) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1368227) (lf 7895990175650529263644) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 7822338327135587500096) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 90169484050468) (lf 7852564517) (lf 7852564517)) (node (lf 3424597) (lf 8707908139066776682552) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208302727) (lf 1008895937332641822) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 6420241649148895789096) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 139653010145376) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 135249460822134) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840614172431630340) (lf 14362894422) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 864785693971841068) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 130851414171758) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 1153030365788504134) (lf 1024123) (lf 1024123))) (node (node (lf 84122774184073) (lf 864774698855563288) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 9372080992216517935150) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 1153059506470518852) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 9445480653445977653284) (lf 3490077) (lf 3490077))) (node (node (lf 6641602578041397330052) (lf 109961632350236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1098959682066612244) (lf 7047274567) (lf 7047274567)) (node (lf 3375457) (lf 1044943972181147718) (lf 3375457) (lf 3375457)))) (node (node (node (lf 756688309476966532) (lf 107213927350316) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780147877691534) (lf 9371729708147047514152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1671368) (lf 91269868093478) (lf 1671368) (lf 1671368)) (node (lf 8657969261) (lf 107761535483972) (lf 8657969261) (lf 8657969261))) (node (node (lf 117110136283269) (lf 6641530511643681980440) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 138550008840236) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565960) (lf 1130512368188047382) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345131228) (lf 7305658332095684329492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020038606868) (lf 1143997876692451352) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 117659824472116) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450695256) (lf 138005084799064) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326247) (lf 7231952430489609371686) (lf 3326247) (lf 3326247))) (node (node (lf 127005875314855) (lf 1134992876326748188) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 116561655005256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1044926382142717990) (lf 16577781927) (lf 16577781927)) (node (lf 3195253) (lf 1062977062656868440) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 7084369466302363254814) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745223) (lf 117655261069390) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 1107994369112064070) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 1008913531800387648) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 925761) (lf 963862686750916648) (lf 925761) (lf 925761)) (node (lf 134705007206597) (lf 85222084411412) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 1107967981235650582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87421443301511) (lf 6641602569237720039448) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813353) (lf 9298023799943902789678) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1130512369261789222) (lf 1728667) (lf 1728667)) (node (lf 70927023841345) (lf 9076536757075279380502) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6510092319) (lf 756690506821730332) (lf 6510092319) (lf 6510092319)) (node (lf 4228309023) (lf 116560447045686) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 9530605704) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 8560172056890246201400) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 1144001175227056158) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 138552693194836) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 1153052355618406510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 112163273179212) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 7084360466799689891884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 138005219213430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 1153022669207109688) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026202252887867526) (lf 98966247473176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288604825) (lf 9298113871936450363438) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305037) (lf 1130538758749208632) (lf 15101305037) (lf 15101305037)) (node (lf 141304157438144) (lf 1153003976569585686) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 29140078370853) (lf 7084360458003596869660) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575993) (lf 9371864829330008408128) (lf 8657575993) (lf 8657575993)) (node (lf 15638241477) (lf 108861181722694) (lf 15638241477) (lf 15638241477)) (node (lf 3473751) (lf 8707755023276515573828) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 8264916056523206393896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611405) (lf 1144052852273938544) (lf 15906611405) (lf 15906611405)) (node (lf 139654017663206) (lf 90169349439524) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626131) (lf 917539) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 1130494775867523092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056435) (lf 135249460641880) (lf 2056435) (lf 2056435))) (node (node (lf 828746454143238280) (lf 112160387203096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130531063107223622) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 7305793448880598712356) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113556504708) (lf 85769423798300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9298167925027583557696) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1107967980832997398) (lf 7449927719) (lf 7449927719)) (node (lf 3162467) (lf 1107994367903858758) (lf 3162467) (lf 3162467)))) (node (node (node (lf 900812294652502150) (lf 1135014320024813612) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176664227982) (lf 819747498674798632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 138001863737412) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 108861047111750) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230218758660702340) (lf 8264843990133075312664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 8264952088618760306734) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210304249880) (lf 1130534358420930582) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 70927023792239) (lf 7231952420594004721684) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 990878240020267148) (lf 6198817663272125448220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 138550545711156) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1130533264412213352) (lf 843877) (lf 843877)) (node (lf 3178809) (lf 882796792335859750) (lf 3178809) (lf 3178809))) (node (node (lf 8486322024707362447522) (lf 6715371534432717832222) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 1144024264971518024) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 891813890416492600) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211639) (lf 1153049056546455640) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 9076861061328427384936) (lf 155653)) (node (lf 2751782949) (lf 774706004842872862) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 9298113888429124780108) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960348811304) (lf 107761267048516) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476787339) (lf 954862087988478004) (lf 11476787339) (lf 11476787339)) (node (lf 385065) (lf 105564391079976) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 127553751810152) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 135249326424152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836387863) (lf 6420178589958019465240) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 7896026214343152943150) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 1130511269615927332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 9076680871163843870740) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399830) (lf 86871887822876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 9298023804341949300790) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1153059508886437992) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 8560181054193896308774) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 878288798956634136) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 864777997390446622) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012103) (lf 917582) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 134149546344536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 1144021520621748288) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 1134999473396514856) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 108862054170694) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513849524) (lf 882796795959738406) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782161559) (lf 9297933715856727310360) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710617518104) (lf 9371846805035894243374) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510321749) (lf 1130537658029604902) (lf 6510321749) (lf 6510321749)) (node (lf 70926889525313) (lf 9076626829067826954262) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6510092317) (lf 7527046286976412385308) (lf 6510092317) (lf 6510092317)) (node (lf 12953575599) (lf 9371954895824997842998) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 9396355160) (lf 7315726437) (lf 7315726437)) (node (lf 3490125) (lf 8707755016679445807160) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7231862348606289805445) (lf 878297595452440606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 1495245658989871172) (lf 1144031961552912470) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1135037413930401964) (lf 82472902688790) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161436819) (lf 138551552344142) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 98967589650476) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 138001863786564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805189939383) (lf 1071964472984059972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945346069) (lf 9297978751853001097240) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845361676440) (lf 123156980039726) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832803997) (lf 138001863344196) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 9076897045045469675542) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 7527136358968959959068) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 1144019866924728384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 134149949161588) (lf 16443547845) (lf 16443547845)) (node (lf 3342681) (lf 1071964470836396100) (lf 3342681) (lf 3342681)))) (node (node (node (lf 92919001325703) (lf 864785697394393132) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 16845488264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 882806691430170680) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 117659287601196) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1062934734143586324) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 1099008060980887660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 237595) (lf 116558433779736) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 112162266251316) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1130538759688732742) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 9002902910864219226148) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 116558702215196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 138551351017536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 891802895300214820) (lf 16577798375) (lf 16577798375)) (node (lf 3260777) (lf 9076843028238220197958) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 9076897092324469669996) (lf 286739)) (node (lf 7046766631) (lf 7895990176750040891422) (lf 7046766631) (lf 7046766631)) (node (lf 963880284776317062) (lf 9298167931624653324364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541542600) (lf 1098986070345678916) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049483) (lf 107214598438966) (lf 95118293049483) (lf 95118293049483)) (node (lf 368681) (lf 7822338313941447966760) (lf 368681) (lf 368681)) (node (lf 48933972254741) (lf 130852286693486) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781667380) (lf 1108015260101427308) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84023517438318590189256710) (lf 7822131139562495524888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 9371765740242601426990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 1107966880113164308) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459918) (lf 6641584557038233780252) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091037) (lf 109963377180726) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1130537662727225452) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 9445624769733565399078) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 1144003925751349272) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 109961766567966) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490495625) (lf 1144052852273938510) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 1108013060809736296) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86871016292486) (lf 109958679560227) (lf 86871016292486) (lf 86871016292486)) (node (lf 8929043885775664726162) (lf 9372080988917983051816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 127553751842920) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1062940781054885926) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 783709903281045528) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 963865983540903982) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820749) (lf 1130512370469748792) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002305) (lf 891795195497594902) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 303139) (lf 9371720694350722990108) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 7896107289032050409536) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 134149814943860) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 9445624779629170049080) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 107212987547678) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 138549069316126) (lf 7315234853) (lf 7315234853)) (node (lf 13758980293) (lf 1135030259722092640) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574799) (lf 108861181755462) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 1008923977362178134) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 8264961094718503436332) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 129752775114860) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 1071965572495687750) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972893717) (lf 7822284261949826400280) (lf 5972893717) (lf 5972893717)) (node (lf 1564861) (lf 1135002771931398190) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7231871364596804927524) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 864776897878818844) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 9298113881832055013440) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 828743704423890964) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 9076843027138708570180) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110511187370117) (lf 1008900885470511148) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 8264925063722461151272) (lf 131403384971407) (lf 131403384971407)) (node (lf 1504262754990153802) (lf 137998776729622) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 7584211049) (lf 1062950676525318200) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339626117) (lf 6198808653873847435288) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 9371954890327439704108) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 1130494776001740822) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224719037) (lf 1153052356021059694) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 12080234548) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 129752774836312) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 8707908128071660404772) (lf 3227943) (lf 3227943))) (node (node (lf 96218610196615) (lf 117658213859356) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 109958679609416) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 828753600028540966) (lf 16040911047) (lf 16040911047)) (node (lf 3244399) (lf 9076870049835984470086) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 9371729702649489375262) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 128108407095464) (lf 1044943974328762438) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112710479093893) (lf 107215269249088) (lf 112710479093893) (lf 112710479093893)) (node (lf 532521) (lf 7896161319033439420456) (lf 532521) (lf 532521)) (node (lf 134704470319301) (lf 138005219180662) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 828744804338171926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421443301523) (lf 6641584554839210524696) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1153059504323035172) (lf 1826971) (lf 1826971)) (node (lf 2105473) (lf 9445840932620074926100) (lf 2105473) (lf 2105473))) (node (node (lf 253977) (lf 756690504540028956) (lf 253977) (lf 253977)) (node (lf 4362592303) (lf 1008906378532208694) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1153059509289091182) (lf 1990891) (lf 1990891)) (node (lf 3162439) (lf 9076861025044543668262) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 878307490923020316) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 963857187447881758) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 14227996756) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 1108015259832991852) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 1135017070347386952) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 783720900679024684) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 130852286726254) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 891813890819145784) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 9371729699350954491928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703145) (lf 1144009971320078382) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241755165) (lf 1130533261190987832) (lf 6241755165) (lf 6241755165)) (node (lf 141304291885248) (lf 1044917583902081046) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1400995) (lf 783712104586002460) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 8265060184905422045248) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 91268995678246) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 9076861034940148318264) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 89620801781790) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 6715389554328785485864) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 9372081019704308629600) (lf 130305886871693) (lf 130305886871693)) (node (lf 110620845065368920025317422) (lf 1098959682335047700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 123156241973344) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460757) (lf 105564659515436) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 138004682358894) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 127552879132760) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 108862053744710) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 7305739405685070168100) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113757855906) (lf 918820093407363100) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 9371909865326282195008) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1107966881321369620) (lf 7047274535) (lf 7047274535)) (node (lf 3408225) (lf 1062958370959065158) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900803497552822404) (lf 11544059948) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176664260774) (lf 7822230227550390878248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1835212) (lf 137999850471462) (lf 1835212) (lf 1835212)) (node (lf 8657969257) (lf 1044942875085570116) (lf 8657969257) (lf 8657969257))) (node (node (lf 6641530511650192507012) (lf 7084252369413516525592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 139649520484396) (lf 135802102669491) (lf 135802102669491)) (node (lf 103971162662587912732344344) (lf 137998776336406) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445872513900345000124) (lf 747678907909849108) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386137229) (lf 138548666662936) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 123157382692916) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 138005219033176) (lf 17248821471) (lf 17248821471)) (node (lf 3178801) (lf 7305739406784581795878) (lf 3178801) (lf 3178801))) (node (node (lf 100617059360903) (lf 1144000075715706908) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 117661166649416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 1062940780652232742) (lf 15503777959) (lf 15503777959)) (node (lf 3277173) (lf 1071984262045827160) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 100066161770526) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 1144031961552699470) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 1153030365385850950) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095354028164) (lf 107215269527616) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11216124835161132335144) (lf 117659019165736) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 121510330671253) (lf 90170356498468) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 828752500919566372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 7084324427007554584600) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 9371810776238875213870) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 137999850078246) (lf 2056395) (lf 2056395)) (node (lf 70927023743073) (lf 9445471638550141501462) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 237593) (lf 92369446043676) (lf 237593) (lf 237593)) (node (lf 8523341879) (lf 9298113876334496874550) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 82472768438294) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 9076680890955053170744) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 116558836432926) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 139652204838996) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1108019657879502964) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 1144026468625399884) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 140754333827200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805995245751) (lf 891820487888912452) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551489900678) (lf 7084369463003828371480) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 963865985285799982) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980386013) (lf 1153059505665212472) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 9076843001849941131286) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044227608610) (lf 98966515908636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1056833) (lf 954868679756595264) (lf 1056833) (lf 1056833)) (node (lf 15638241445) (lf 9530572888) (lf 15638241445) (lf 15638241445)) (node (lf 3178841) (lf 9002902928456405270596) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 1135014319085289502) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 774711502401011752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832738445) (lf 139654889193596) (lf 14832738445) (lf 14832738445)) (node (lf 131407344877742) (lf 1044925282899525668) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670547) (lf 1335408) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1130511268542185492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1062977064938602600) (lf 2056427) (lf 2056427))) (node (node (lf 84122707067016) (lf 83570400542744) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056383) (lf 9298023803242437673012) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 1062958374113345606) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 882795692824231972) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 10469621788) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9371954901322555981888) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 1153003977106784278) (lf 7986798663) (lf 7986798663)) (node (lf 3195235) (lf 1153030364848652358) (lf 3195235) (lf 3195235)))) (node (node (node (lf 900812294652502148) (lf 1008901984982138926) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8781505959233624260750) (lf 100066832859176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 108862054137926) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 1044943974597197894) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957683957892) (lf 702645112269930520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 98967723868206) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 1130537656955863062) (lf 761931) (lf 761931)) (node (lf 115457138711704186634747998) (lf 7305739396888977145876) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990895282651873428) (lf 7084261378811794538524) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 139650057355316) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 1130534363923857512) (lf 942181) (lf 942181)) (node (lf 3211577) (lf 8707745999584586399782) (lf 3211577) (lf 3211577))) (node (node (lf 8486285992611741450374) (lf 7084306415907579953182) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 138551887888456) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 101164197281848) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3252619) (lf 1108015258624950360) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 9445831971600308535400) (lf 286725)) (node (lf 31338833174565) (lf 94568603549726) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 9371900864724097204300) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960214593576) (lf 1044942874817134660) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624270987) (lf 107214464221236) (lf 13624270987) (lf 13624270987)) (node (lf 532527) (lf 7822320299542938452008) (lf 532527) (lf 532527)) (node (lf 8929188018558074372242) (lf 138004279656552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1062977064804384872) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 6641539518842936737816) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 8264961095818015064110) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1130512369127571492) (lf 1827037) (lf 1827037)) (node (lf 141304358887647) (lf 891794095985967124) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 855771350710796430) (lf 9297870667660967264284) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 9371810780636921724982) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1130534364192292972) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 8707755006783841157158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 105563719991326) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512009) (lf 138546787516494) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 135249057988696) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 918844288233209928) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 1144006672785473576) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 138001997987910) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1103514964915290292) (lf 891803995214495782) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 9371720692151699734552) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710483300376) (lf 7822338317239982850094) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510321741) (lf 1130538757541249062) (lf 6510321741) (lf 6510321741)) (node (lf 70926889394241) (lf 9445561710542689075222) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 532505) (lf 7822194192156302082076) (lf 532505) (lf 532505)) (node (lf 12953575583) (lf 12214730806) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 127552745177192) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 8781541992974418231352) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 878300893987373086) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 10604118046) (lf 15771984011) (lf 15771984011)) (node (lf 1495254455082893380) (lf 138552827412566) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 9298226494919463764140) (lf 91268995711014) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 963886874261880867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 9297969755648862617644) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 138001998004294) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280365782) (lf 1098986070748332100) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5972893719) (lf 7379562404179991855128) (lf 5972893719) (lf 5972893719)) (node (lf 516157) (lf 9298167915131978907694) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1044942876092203076) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 9445831926520331796502) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 864776895597117468) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 7896161332227578953792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 135249460789366) (lf 16443547813) (lf 16443547813)) (node (lf 3359067) (lf 1107993268392230980) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110511187370119) (lf 878307491996762156) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468967) (lf 7527055300772736909352) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556295) (lf 85222084378644) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084202605) (lf 891813890684928056) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 1008900882047959084) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1130533258775068692) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672121417788) (lf 1108015260235645036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 253979) (lf 9298113859841822457880) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 9298077846437966217268) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 1153059506604736582) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 9076689887159191650340) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120682653817520134) (lf 9298113862040845713436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 90169081004068) (lf 15638257863) (lf 15638257863)) (node (lf 3309929) (lf 9445777909713082318918) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 8264925058224903012382) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 13691125836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542568) (lf 1107993269600436292) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112710479093899) (lf 12215148598) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583670313) (lf 112161460944936) (lf 7583670313) (lf 7583670313)) (node (lf 64327403610133) (lf 138004682309742) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 1153051256375214188) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546408279848181778) (lf 711652311524687896) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076653869361651925142) (lf 7379562416274619760686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 9003056024455457079316) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 6715371533333206204444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 7822338321638029361206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990887) (lf 1108015261108060268) (lf 1990887) (lf 1990887)) (node (lf 3260741) (lf 1044926379995103270) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 878288799225069596) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 918821192918990878) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 117661971955796) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1153049057083523176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95667109314694) (lf 109964249923656) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 7084333445201925619756) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 138004279689320) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 1098969578073915430) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 8264925054926368129048) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719529) (lf 1008901980485697582) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369941) (lf 138001058037816) (lf 8389369941) (lf 8389369941)) (node (lf 141304358772929) (lf 8560181045397803286550) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 319523) (lf 7084333436405832597532) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 109964048269376) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 135249326571638) (lf 7315693605) (lf 7315693605)) (node (lf 3490127) (lf 1044936275599753272) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 954870333990141982) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 139648580960286) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480331) (lf 1144037459111051360) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574767) (lf 9530605656) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 117660831318102) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 7822284272944942678060) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 138004548141164) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050110474928310) (lf 1098987170259959878) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 48932092846101) (lf 7896071238244798824472) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 138550143057966) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1130537660042870852) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 9371900858127027437632) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 882786899952435220) (lf 7449944167) (lf 7449944167)) (node (lf 3539291) (lf 9445777908613570691140) (lf 3539291) (lf 3539291)))) (node (node (node (lf 110512261111941) (lf 1008913530458210348) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 783718701655769128) (lf 105015105872015) (lf 105015105872015)) (node (lf 1504262754990153798) (lf 90170356465700) (lf 1504262754990153798) (lf 1504262754990153798)) (node (lf 70926084186217) (lf 1098979473544347704) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108525670533) (lf 6346382606463792283672) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 11543642156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972287513) (lf 1130504671606538262) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224653533) (lf 9445408587055846572052) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269899) (lf 10201464856) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 1144013269854961716) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 138004547862616) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 9445777891021384646692) (lf 3260711) (lf 3260711))) (node (node (lf 127005338443943) (lf 123155772080156) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 13422411848) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 882796795557085222) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 9445804931310846591046) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 7084360459103108497438) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964805) (lf 14227767374) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 1062958372838277190) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 954870336271843392) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834153) (lf 954855487496159272) (lf 7583834153) (lf 7583834153)) (node (lf 117112149942421) (lf 140754333794432) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 891795199121473558) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834835) (lf 7822176175558769311768) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 864786793483468846) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1130504672680280102) (lf 1728715) (lf 1728715)) (node (lf 70927023841393) (lf 7305649325995941199894) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 532511) (lf 7822176177757792567324) (lf 532511) (lf 532511)) (node (lf 8523358271) (lf 12214452278) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1153059509691744372) (lf 1925315) (lf 1925315)) (node (lf 3211591) (lf 7305793459875714990136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 107212853329948) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962452104) (lf 86868935426078) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231115) (lf 1135023662652325972) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 1153051256106778732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 1144024269602144328) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 138004682342510) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 1044936278150021176) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7895918115861830975622) (lf 7084360455804573614104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 8265096203806836424750) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 1130534360702631992) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 1098960780235833366) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 101164600328248) (lf 15906709733) (lf 15906709733)) (node (lf 3408215) (lf 891820484265033796) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134610055) (lf 107212987826206) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 7527046293573482151976) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 16912449648) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485231) (lf 1153003977375219734) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 123158389456992) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 9371810775139363586092) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 138005219229814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 129751902421080) (lf 2072827) (lf 2072827))) (node (node (lf 101715094462601) (lf 9371810764144247308312) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 864790089736650804) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 138001997561926) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 8560118002699601379364) (lf 3359007) (lf 3359007))) (node (node (lf 8412490009117514285188) (lf 112160655638556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 1008911877164236864) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 882787999464062998) (lf 7986864231) (lf 7986864231)) (node (lf 3490145) (lf 1071965570348023878) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900812293645844612) (lf 13087637548) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 98967321215016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1835208) (lf 138001058431032) (lf 1835208) (lf 1835208)) (node (lf 7986913395) (lf 1098986070614114372) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822122132367603810436) (lf 702645109988229144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 9372080991117006307372) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691760790363645214744) (lf 1130531059885998102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513899808129212) (lf 8560036929110215540756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572181645) (lf 139648178307096) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 12080513076) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 140754333728856) (lf 17248821469) (lf 17248821469)) (node (lf 3424565) (lf 8560118003799113007142) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 138548935098396) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 123158724870216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 1098969577671262246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309941) (lf 1099005860212703320) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 7527136360068471586846) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512069) (lf 123152819290190) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 127552476479576) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 12886237248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 1008898683024703528) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 91269868126246) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 891802895702868004) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171548823) (lf 8264916047727113371672) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 900815588220796974) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 70927023743041) (lf 9445480645749396258838) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6509797401) (lf 9371702679952213475356) (lf 6509797401) (lf 6509797401)) (node (lf 8523341871) (lf 963870383332311094) (lf 8523341871) (lf 8523341871)) (node (lf 1597603) (lf 90169349832740) (lf 1597603) (lf 1597603)) (node (lf 3375437) (lf 9445615772429915291704) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 1135014318951071772) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 963857189192777758) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 9372081013107238862932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 1153055654153289844) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 123158389325902) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 7822230229749414133804) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 137998776778774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 107761669701700) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026205551422750854) (lf 7896026202248525037592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 117659421818926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 891820488761327684) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 9445777883324803252246) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 7822239228152575868956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744825) (lf 1008911876090347584) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 127552879394920) (lf 16443613413) (lf 16443613413)) (node (lf 3211609) (lf 9076689904751377694788) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 1144003926154002462) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 94569274638376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480269) (lf 10403020936) (lf 15906480269) (lf 15906480269)) (node (lf 139654017663150) (lf 1062939681409040420) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117110136283283) (lf 1597552) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 8265096202707324796972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 1130512368053829652) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 1071984264193359976) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640532) (lf 10201186328) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 9371810779537410097204) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 1130533262130511942) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 8560172045895129923620) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 1144000075715428380) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 12885819456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 747687707224096804) (lf 7986798631) (lf 7986798631)) (node (lf 3342691) (lf 8707908146763358076998) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597722763) (lf 107214061568046) (lf 9597722763) (lf 9597722763)) (node (lf 4362461229) (lf 7822284270745919422504) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 138001997955142) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 1107994369380499526) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309060) (lf 85772107743256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 7084369475098456277038) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 1130538756467507222) (lf 778323) (lf 778323)) (node (lf 115457138711704186634616894) (lf 828743701202665492) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282651873420) (lf 7526983236581629083676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 9372080995515052818484) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 1130537662458789992) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 9002893904764476096550) (lf 3277113) (lf 3277113))) (node (node (lf 8486322021408760414342) (lf 7895963155152276619294) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848834) (lf 139651399532616) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040680) (lf 1044936277747367992) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277175) (lf 1108016358136594520) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 9076870070726705397868) (lf 155655)) (node (lf 57727112241189) (lf 9297933719155262193694) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 1008918474234003532) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608430249) (lf 1062957273326649412) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 864791194952532022) (lf 13624500363) (lf 13624500363)) (node (lf 7583834159) (lf 900812291967615016) (lf 7583834159) (lf 7583834159)) (node (lf 1744981) (lf 129752775065708) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1099005861823414376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 7084261376612771282968) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 819750797209681966) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 137999715860516) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 8560181044298291658772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999886538786652302) (lf 9371657643955939688476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 7896107283534492270646) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1099008059235991579) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 8781541983078813581350) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 107212585173016) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 9298023791147809767454) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 16912449614) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 140746616209496) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 109964249645128) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 138549740404776) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 10403020888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 91268995285030) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532435) (lf 6715398552731947221016) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 112161863598126) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1153059504457252902) (lf 8389402717) (lf 8389402717)) (node (lf 70926084087873) (lf 9076680872263355498518) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 794649) (lf 774704905331245084) (lf 794649) (lf 794649)) (node (lf 17114341567) (lf 138550679928886) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 129751768432748) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 9002902921859335503928) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 864780749256523806) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 1134993975838375966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495254456089550922) (lf 139652339056726) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1135037413527748780) (lf 101164600361016) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220629) (lf 963886881576763476) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 16845488216) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280365750) (lf 108861181329478) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 48932092846103) (lf 7527136356769936703512) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 9371954891426951331886) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 1130531062973005892) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 9445840933719586553878) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 7822284264148849655836) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922748) (lf 954868681635692608) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 140747018928256) (lf 15369543845) (lf 15369543845)) (node (lf 3391835) (lf 1153029265337024580) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110512261111943) (lf 918828892922937388) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 783718699374067752) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879339946054) (lf 137998642511892) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211053) (lf 101164465717304) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235077) (lf 1144052856904466556) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 123156845821996) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106505241) (lf 1130537656821645332) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852565098911132447113276) (lf 1153051256509431916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286299) (lf 117657945423896) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 9371864822732938641460) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 127553751547992) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 1044925280483475492) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 9371900838335818137628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 9372081002112122585152) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1044925282631090212) (lf 15638257831) (lf 15638257831)) (node (lf 3342697) (lf 9076861042636729712710) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 783713204097630238) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 138552156323916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 1153029265874223172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 13087719478) (lf 112711552835723) (lf 112711552835723)) (node (lf 532525) (lf 9298077839840896450600) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 138005084962932) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101521842143284) (lf 1153055654421725300) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 84023517546404981246148614) (lf 86871619387416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 864786791201767470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1130537657895387172) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 9076843000750429503508) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253981) (lf 7084306414808068325404) (lf 253981) (lf 253981)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1130538762238869612) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 1107976775717814310) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 774708756574732316) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 112160789856286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012041) (lf 9371909876321398472788) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 1071986462813962348) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95668115988618) (lf 13423108168) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638464533) (lf 7895990184446622285868) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 129752775098476) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260727) (lf 1107976777328672806) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 783709905562746904) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 11677581358) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 1130531062167699512) (lf 6241820701) (lf 6241820701)) (node (lf 141304224555201) (lf 9002902903167637831702) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351843) (lf 783712102304301084) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 9371846814931498893376) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 140746884710528) (lf 7852564549) (lf 7852564549)) (node (lf 3539279) (lf 1107986671322464312) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134560903) (lf 963877533244899358) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 9372080983420424912926) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 138553498501216) (lf 13758980237) (lf 13758980237)) (node (lf 62129856700463) (lf 127552879427688) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801187861) (lf 14362632278) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 8265006130714777223212) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 130852286742638) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 1107994369514717254) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5973155865) (lf 8265006119719660945432) (lf 5973155865) (lf 5973155865)) (node (lf 1548459) (lf 139649654702126) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 1130538759554515012) (lf 6510338127) (lf 6510338127)) (node (lf 3326231) (lf 8560036937906308562980) (lf 3326231) (lf 3326231))) (node (node (lf 125906229436549) (lf 9298023790048298139676) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 117660629778496) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 81372987981844) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 9076861041537218084932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 94568939651116) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384938639) (lf 95668786282536) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101173961) (lf 137999716253732) (lf 15101173961) (lf 15101173961)) (node (lf 7584194665) (lf 891820487754694724) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136348821) (lf 6420169582758764707864) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 1135001672419770412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 1130511268676403222) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224653501) (lf 7231871355800711905300) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 1134990677303492632) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 116560312827956) (lf 8389140541) (lf 8389140541)) (node (lf 6510321753) (lf 138004682096728) (lf 6510321753) (lf 6510321753)) (node (lf 3309863) (lf 9076861023945032040484) (lf 3309863) (lf 3309863))) (node (node (lf 100616656707719) (lf 10469900316) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 1144024264971239496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 91268592631846) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 9076897071433748742214) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 98966650126366) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 1135023662652096590) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1098987169857306694) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 1008911880586788928) (lf 112711552966797) (lf 112711552966797)) (node (lf 925737) (lf 116559507521576) (lf 925737) (lf 925737)) (node (lf 134704470319253) (lf 10403037324) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 82472902262806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 105564793733166) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 70927023841377) (lf 738672808166719510) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 794655) (lf 7895963154052764991516) (lf 794655) (lf 794655)) (node (lf 4228309039) (lf 1135007169977630774) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1153059509825962102) (lf 1925283) (lf 1925283)) (node (lf 3260743) (lf 882806687940509752) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 107212853608476) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 10603839518) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 1144030862041284692) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1099009160089862254) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 112163272900684) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 9371729710346070769708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 134150821609588) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1107986672933322808) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026205551489900690) (lf 810731501045317656) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101716973658265) (lf 116559910174766) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305045) (lf 1130537659237564472) (lf 15101305045) (lf 15101305045)) (node (lf 141304291655872) (lf 1107967979624792086) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1351717) (lf 9371729701549977747484) (lf 1351717) (lf 1351717)) (node (lf 532537) (lf 9298077853035035983936) (lf 532537) (lf 532537)) (node (lf 16443580645) (lf 107761670094916) (lf 16443580645) (lf 16443580645)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 7895981175048344272936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758931085) (lf 17046683760) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 882795696313892900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235091) (lf 15033983072) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 109962706092076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 140754333843584) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 130851414065240) (lf 2089211) (lf 2089211))) (node (node (lf 101715094446217) (lf 109961363914776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1044943975603830854) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 8707691955289546227748) (lf 3490079) (lf 3490079))) (node (node (lf 8412526037914533249156) (lf 9298077833243826683932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 82472499609622) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 1098987168514900038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793297612932) (lf 1135001675037114412) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664260750) (lf 7896026211044618059816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 107762542510148) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1107993269868871748) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957885309074) (lf 7822122132363240767512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 810743595673223214) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 1062934734277804054) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9335178535360133824700) (lf 9002758786880050085908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 846763051944411276) (lf 9372080980121890029592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107741) (lf 1135006070466281524) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668572) (lf 1062977065811017832) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 7305793449980110340134) (lf 3424567) (lf 3424567))) (node (node (lf 6715398561535624495238) (lf 139648446742556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 13422690376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1153012773199806502) (lf 1908841) (lf 1908841)) (node (lf 3162487) (lf 1108013059601662040) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 864777995108745246) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 1135030259721961550) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 129751499767896) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707914) (lf 13087801408) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 137999850504230) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980628) (lf 1153011674090831908) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615582834823) (lf 774702706307989528) (lf 100615582834823) (lf 100615582834823)) (node (lf 11511056563710617616408) (lf 900815590502498350) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956932425629850) (lf 1062940781927301158) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023611969) (lf 7305739397988488773654) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 532509) (lf 6715389547731715719196) (lf 532509) (lf 532509)) (node (lf 8523341855) (lf 117659958689846) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 91268861460518) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 891813887195267128) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 878296495940796446) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 117658348077086) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 1153056753664917622) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 13087146062) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 8264952087519248678956) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511405016791359471638) (lf 137999850520614) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310323383) (lf 1044942875219787844) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1253401) (lf 819738702581776408) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 9371909855430677545006) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 9076861016248450646038) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 100066027552796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728441) (lf 105560633098304) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 129751902650476) (lf 15906676933) (lf 15906676933)) (node (lf 3277145) (lf 9445624786226239815748) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 1144021518340046878) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 9297933724652820332584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 16845471880) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017630382) (lf 1098968478428069924) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 86321931657349) (lf 138551552344176) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 116559775957036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 137998642118676) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926889558125) (lf 1099005861957632104) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101165338640520) (lf 1134990677303214104) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466523) (lf 109963242962996) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1130534361642156102) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 891802892078989348) (lf 3227941) (lf 3227941))) (node (node (lf 88858040197222780681601030) (lf 7896161312436369653788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1135012667536048192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 828752500516913188) (lf 6912794663) (lf 6912794663)) (node (lf 3178857) (lf 8781695123058330501190) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11476770955) (lf 13087653934) (lf 11476770955) (lf 11476770955)) (node (lf 385069) (lf 8265006128515753967656) (lf 385069) (lf 385069)) (node (lf 14295916691) (lf 10402988120) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 127552744915032) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 9371648634557661675544) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 7379517380278345973806) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 1153059503383511062) (lf 778315) (lf 778315)) (node (lf 115457138711704186097745982) (lf 8560117993903508357140) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8117414155484147122316) (lf 711654508266242076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 7527136373262611120182) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1108013062084804712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326265) (lf 9445615762534310641702) (lf 3326265) (lf 3326265))) (node (node (lf 8486322024707295297670) (lf 92369580261406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 954875276826361932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1062950676256882744) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342711) (lf 1108019656671527000) (lf 3342711) (lf 3342711)))))))
set_option maxRecDepth 524288 in
private def p28303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x445c0c98a42a23f150c808511d8d8e1b1418384d2a2370bec2695119a22e064c0d28a24a22f243c0cb896aa22b241c889c19b034a2732483c8fd033e254a0bec16702f923a648381a5032a067c4744907a22623cc0c78906a227064c0cd897a91f323e4888c1a9221f06844e6510d9392442e4f6819b12d5442603e809aa20f05b40b3809a8d0711f434147f1900a1fc2882c07d0155440e0d9823d0049440617381e4a1ff0e8c1e043ff8bbe0f3c1ff47f3879e012c20047618ec21fb43f950fd85420da287dc1b10bda167a87cc22304ad43de2ff90f583c643ce32e87de8ee7200c3b950f1815e0182877c019003a02aa876c23b04e143ae40687b190021ec2874c03507e9439e2cf86d90cfa147a872c5e10c190f7e1e683de87fb0f3c1fe50e390061e4a0dec1ab03794386138865a98d331a40a08c648dc31b441b986e0a1bf178430546798db219e286ec65b04760da233cc6790a3d436e15785a9005206fa86cc5a70836180286bc3210ece200c3bc50d58d361bca869c11d0ad20632051c56b07661c3a04fc09f001e028a457c3ab115d434634b86910b3d1bd61ba862f0dc906260b4818889f71b5c1d385630e5a1c342f4837f0a761bd430b80fc8893158c8684445888a13ec22450d18dae1cb4629c3a70e1d2f6647d8193130127260d381a1032e23a24a7c94f17b62f5438a8bd8929f253c62687191895253e38e872318a523e64e488f9033e253a4e4c19b034a27221e5c5450de903f636a86f30dea19dc2de859e81ef03dc00880fc879306bc01985c5059a088c0eb407b87960d2c1e4407980f6003403c50cf807e0fc2866c61d0879432e040844f0139104602e8410a157204c3e8400980120004855441187a6133c2f78410a1930ec438850c783620bdc10f81fca18b19ac2e68602893316a40de44938926126428f50c38106099c05450c18b6e183285fc67705f61b2a85ec2a906d11dee01f80f88df31d743bd46698df219a462b50bb90061f7a85cc0b902711c4636b87108efb1fb43be4cd387a206bc02080248feb11ec28f40d1800e0004068473d8e7a1fd2667ccd3199e147a85bc75d0fc142d62e3804107e51d263e7878e81a303443a484f48ebb20143ae50b38cee1b2a858c423215f179485250ad81760da23b2c0b9007a0b5407c473f8e7e1d92044c16d011142ae27a907107c142a63f187bf8fda1efa853c0850155102e1e9840aa14b0f4c20650a38bd642862f98272a13f0f4c84f47ab838600923a3c7470f55427e2f9840ca13b17c40fe509b836207fa3a8c53d0ea142661c3817a81db03b406d8024a12f035c0738024a12b164c3505093847609da0bdc54302f5424629f84a0a11f0f4c208508d8672414a845c3d30be6104283dc16720f542260d885f303fd421e1be83c6a10b0dfc1e3508392ea0ce4554507982ce41e23d2c8150f491fa63fd87e8a0df19dc34f4749a0de1d22840c6d50de941fe402878aa0fb17cc0fe47b3902a1eca3a1c7430f551ede40487d28e831d043db506982ce41a283dc54720f30df40be50778f1e1f3c3b1507586f64122839c4f520e31e2c837c8050f7940562a39014a0d31524834470b8dae1c2a836c78b100a1f82835c16902da02aa834c38b02f9419e30b863ea0cb1dd4400880ca0c717a432c5061847609ca82fc5e30c15184e2c086c68c2318442c08612a0bb16342c98658a0b716042c186588e8b1d1440850598bd21b1a82bc813100d4156369855b0c961bea829c37b0781414619c83c0a09f0cd41b6504d812605f2825c1b3036a0da2824c23b04b9411e21c851ea08b0d3c13950438daa0e2431d86f6a0431b448105041809a01d400780aaa07f117412c503d83820e0412b418b814e062a81dc0c1031140e61ea83d70a3d40de23c84bca06b0a84819c23b07020da2818c38301c24042817c17d02f20e0c07c502d8662057a810c5350dc52fb60748160915f05a408d81888fb316dc305465f8b860fd232ec8030ecd02c632e858b0cbd02be057801701611cee39d87d90afd1d1e3f7881a871f018c08f815e86d711bc2b9853917da2fdc1b588af0e8e0a645d6872f071e2fea3a3c72d07662eb40ca8a2a871f2fdc36e90291642193c368838f0e262ff4399855b0dfe0e943a38a2b0c56063c8108ad6a0530ec41d18732915f0dac5fb8bed0a721c4c4578a2b0aba063c0ca89d1175a4054396872f15ae2ff45fd862b204f1b4c325839f0e8e1bfa457cbf702d206240c588af0e5a0a645d648af80aa05a41b58bf7116222bc29c871317fa409c3978bfb2052255c0cd89d106fa05f4808808d012640ae05c8024a0532fb42ad864b0da6015445888af0236044c5c5839b0dfe1d1c312862b15ae0dec81480ad004a08ec04a825ca0530dec03e808304b9409e0b488b1115e2eb4399819f034a27444ab838b022605f40468093004940960b4818aa04711ec251480990162022810d01513a1407e02680aa8eab20543aa501d903a1d5e3eb875690272054409501b869a0c2a3a3c81310361d1c3a188070f561b9480cc4fb08d5405e199836d86f20f021b5c53906d62b5c80a89d106ee0db480b436b86ea0dac80bcbfb0e5e2eb280ac167012e1d461c3817c8e8b1d143a8417b82ce038c0bd50138b26162c0b48189023a046c365501182ce05ea807c06f02c1403631183630a3d) (q (ReplayFast.packedGroup 6 0x1e1e20d91da8eb31e1c3ac47538f0e1d4a3e5c7d70f951eb63eb87d48f471f5c3d647858fae1e8a3bfc7850efd1f063e787c08f331f3c3cc47a18fde1e823bac8010ee91f1e40587c68f3f202c3cf47c5902a1f123e6c7ed0ff9140e3e685028f931f2428147c58f8a140a3e5c7cb0a051f1e3e38502a35b059c8d651e18bd610228c0c04b23010b861e982e083ff06c40ff514b835e452a341c6d90d050ffe02583fea1a705a486950cd87aa43321e5c6d50795436e10990daa19f0f4486750538746414a629c6d718a5430e02b90c28ea3059c3a840c582d60312123c1b3048d1c2636b87088e1b1b5c386470f8dae1c3a0fdc1b103f507e60d881f8887b0f5421e417782ce05da0bcc16702f105fe0b3817e83b306bc0ec41d7835e075a0e9c1af03a507560d781d483ef06c40fb43f187a20fc21fbc3d107ed188e36d86228de71b5437946f18daa1bc2207c3d3081d0aae0da82aa890b0f5c24241d1835e07420c3c169030d06360b4818c830b05a40c246f78daa1bda810c37720410fce1e883f287df0f441f7509d80b642723edc5ef0fb5431e02d90c681471b5c051508980be422285ac3d12169410e2a29042a3bf115c1f951d188f613428e6c1130049098620d91d083cb174c0d691cd03c9096e12d834f04c1477633185faa2cb106c8b251db8056459287bc20b21ed476602991d78bd6429285dc6170c791d9e2e88767217645328c8c5bf232140d61d49034a3ab0ab407c47ff80a208743ff47718f0a1dc23eec2150fb9468610691a08f27141c2684767835a0f3c3b3879303ca10048e9c2e3095604e287ac20b035a431413290f4a37f17a48df50f7835a099433590f6a3a300ac86c906d22c9473e1069101239b43cc30051cb801e02b284ec1b1060e42728d7c1e92261043e8d7810ea39306c417c85f103f1191e2a386468fff06c43ff5165879a169c8b251c7895a2fca8dec3cf237942ce2f882f92165030633c851f01821212845c05f2115451e05e851e8937126c8a343e1879a0f828e2c5a50c01470e0d681e4a34306b42e991a0a3830e141b451bf8e061b12890c05b03620c1c89051878b7a461a8dec4af080145c60d69170a0fb06c417c907ca317016484748058b4e173433585fe8fff17c48c546198c32147a3fcd06d22991f7633785fe8f0302dc0a1810e8997055c3c044c5899613122bfc7710afe1e143ee47db87a60174267840e8e9f14fc251440d87a6014c20645d589d2258a005c5d50c2a1ad43fc87ff100a1e143ed874f0afe002c08747fb8b5e123c34647eb8ff61faa8ddc01d0165455617584b722aa46023c0c03100ed0d2640a8781069146e633b86c4a36f164c32d51b585ca46028ccc03100e5200e3c988030f7613d2084d199021146ce1e985e5084e1032254c1b120f9129625285070951467e025919ea3630dec12b51af8e9e1e143e143f587a20fd28d6c54302f146ae2c1865aa353178c30651a786ba09c23b9c7730ecd46961a78270a3470e84184834d07811d2e401874aa3430b940f2519187a200ec8c8519fa2fe45e4880c1ad22011e2e3c5848b100a1ef427c46318c2a18c28cec67f06d1466e25586c8a333060488251978b1e1644012519585e20da28c9c263015945e68bc8798a32311841f944c5898a147a8c7c12302bd0bfe17f830506d1463640287db0afd1e3e3278c5683fb06c40fe473d8e7a1e3a3fbc8030fed107e2f2841f0b72183a880c5dd2201462e17c81fca313185c32d50b982a642e28b7d16f0c79461e33b86e90d3d1336266851ea30b1c0c058518384860da28c0c1ad0bbe0792863c5e7218d45fe1e785db095a10028bec3b30ad606223f3c7e70ee145ee36486cb0bd211228bcc7cf0edd45de2d18600a2eb17a436785930cc145ce87187dea2e309940f1516f8b261a7a8b6c3cd0b5e12241f0516b8dde0da2874c6c70caa167a26cc3d3084243a226bc4d70a1a136284fc05f213d45a623d84d4a2cf19dc2e1859ea2cb122c1f0465f87a2197a8b1c2eb22ad1f9e3c287e70bf9042e1e7840102161d343cb43118bb612dc200430f861e0d541885161805e447a8afc5b70c1d436e0d590daa2af06b48ab515d874e413a8adc011001a04ca8acc00d0269455e2e9804703c910261e98408a2ab043c3b6874d8fda1d32170c05908190b76170834d05b941f602f907ca2a704742b484d4a2a3038c2a184a2827710a42dc860a826f04ec00c8136a29f06bc01c81d0a05f02e407946a98d0e278a351c6a90b0a1a8a323c01d011a40ba321c6470b06190a8a6c5d10c01452e2e381d8a2930c1c17d822ca28f125428f514580fa02628a1c6770d41450633b85c30d410bce17a82f306d107fe1d583af03fd44fe89f8951032a243289fc193034a288a89ec3a9061144ee522819312d944e63cf880b0f4d44de89b8193034e283289bc92d1207065c48151358cee449a899c0b901f144c603e80ac815301f4054511f80fa0272366c6d70daa1cd2364c6c90b1a1b3281dc1692076147a06dc0db223d29065208969032e2432520c193034e2902897c1b1224317c40ff5117a242069c88b4bd997b2066c47d818f1219424e1d19092a25b44ac47e818f121d44ae0c9819b130544a60d381a517ad1e0e1a487870f050bbe1778777903220043bb51278bd21c0c3635125834e448e0d088fca243) (ReplayFast.packedGroup 6 0x491c03841098ece400c7b78779055a3a2c09f815102aa3c447d98029076e04240df4f498efa0c9279fc48b07c13a2e027842f00e5363e3bc804f1b1e1da43ca8f191f9e00b474587910e7e06fc669807104423e4c02585df2302474c2004cd382a205546694f19885a3b962dc92369b1f1de4027907f0eba3a2c7e7842d1b1e01cc0df815100523c42745c02d07c2121c2458f1102a203e26c7c04f085a48cc039822902a2334e7d982af1e211d9e7b78779009e174420c85a90bae1d9c7d986010fc241fc3ae90db1e22054405c807323aa334a3b3c1550b52013c91d8073043a3e4c02584190ba21de4027842b0ece3f3c05c922c8f3712647f380b51ff61e6c80185d10066363c74582191f253a2e01984190ef2013c0258e8b1e22054405c80730ece10ac2d38fce9d1700cc2e8877904c23f3c2e3842b246d363e3bc804f00ea01c40a88f1104c2334e2158fce8f3700cc05a804f044e10bc03a4779809e363c6c682010ef23dbc019923b1f660854104924c8ef30844101820f20063e4c8638fb2893312642ebc02f1d15126605a804f1ff6126410080752476109c7d9821520051266212804f093242bc8014499809e01cc0aa81511e2201d424c8f931b1e36342fb85d3045a09847e785c7216a0fd429f844b23da133626384cc8933013c2f984252149042e15790db02131be419240b59dca3a2c0178f3f1ff6013405a807500e2104c09f81091f26011c2128fe7095e177c20087950f361e6483f87710fca12647d981571e2202dc08581810152098c0f1820324123dbc80183c9085a402c7aa8fce82130134745802f016a01d4927804d016a3c648038e8b005e01d4209807d1e7e3fec6c78d8d009212bc2eb84010f2a1e6483f87e50212400c216924b0bce3f3c7b781fb0b6600b41ef8267087e0274884838704b10426803804d0cd648248ed92411f9d02d67458f3f1ff6080405a8f6f0212104c3bc8f930442400c2d484251fce012425785d123fa10023bcc413249e011c100807d009a12bc2ef84010f361dc491541099ff63cfc74580b51ede01340178073027e04247d9821d04520ce40ab8f9320063c4402385d30b5202dc3bc8fe709ae10642578bab032a042a3bcc779102a48d23bcd0b11f9e1fb42c082e08213013401780731e7e02d47b7820100fa04243bc877d0cba1f8c7a48cd3200608847c980472326077a669c3151ede080402685f70b5208b48d790f519a6401a7a4c04d05c60b947c98f4921ea400c80385a919a719ac2e685fc8213080419182e302120b9480182211f25042618a813f1ede0804026802f0bee16a411690f5200e19ac2e685fd0fc21d7486d8f11076e0c94158900b23de3f3c858922e816b080403e804d044608641138fb31f26400c0a380470ba64684172876d0cba1d343ef90d91f9e334c05a810886470edc19150b1883610548589002a413013410a820b04223ecc7c98f6f1e320f24803900b0cd64822927c4251fcd49368018f932497179c2dd903583fa07ec0eb903503a949262e381d6a48f08a47d9524586f60f04921c35704b9490601a842b00e948fe2e381d4a47b46f42578802a477013c0aa8070a47300cc0e852378fda3a2a91ad1d7200d46ce02991b2a16342c47f35233806a10b403a4a77862a0c3c1728a76a46303841c18547202148be01685a90bfe1f8483f875d07be06f421f824922c148b61308f10a3ab00b41f081bf090e4752915d19303c543d613785ed21353c6613790f49e2f3c5c2578f188647051c19151bd809246f290ec32f0781186e1b4825184a2186c90e522985420b5a913c5f103f54896121859ea447031401252218dd61a8a24ec49d07ed487e2c5863ca43b01fc12346038c063c5290dd06d0bf512661048498a4330e941e351678bd2459a90bc49f01f1485682d90e4a427178490752118a8e47d20a1c48b028613d2907c5b50c1948361d68368a4171efc3cb46f18a761bc2904c5a50bf50bc61788138a40f011c8d0478b8f161e1a902c5eb211d480e29b84a0927b051c17484b1127948061d9856b204947fe2d38600a3fb438c3ef914ca3f716bc1f051f9a38645e420051f78bc6183a8fac37d20213d961d281849eab00ac8b64f19896e3da278bcf17095a3c627a7c2a301893d26110805100e918167a78f5504163d22301c4af09623d922bcc6050af2180a8f9c565030d47c63ef85faa3df127432f51ed80a6102a8f5c05321d147a636586c50756479e2b5818ca3cb10e404451e394360c6450b51dfa3b6169c01587e120fe0f828edc5a70bfd473e8bc9180a36b16943025167a0ba1b128aad05b21bd44762b29024a1ef14f40bc4f4f842a08247a750f58bda07ea207c5f3081d43a62f2840e818340e406050d58bd243a2826c5f12239403602690a48217012408548158ba643da3eec5a30fb9202e2e990f49003174c8e747fd809645523f7c6db20191fb61e891de8faf0f448b34311879e0c4224cc04b236906ae0d584988deb1b4437a47d58daa435227dc4fb08911f3e2a3904c8dcf1b4437341bb835606ea0dfc1ab037d05c60b1817087bb0f341ee43e3879a0f8a0c1c1650305079e0d681e683bf06b40ef4401879e10020f1c1ad03c507860d681e083170ebc0c547018da61c0237ec6d30df91bee36986fa8dc71b4437146e58da21b9237fc6d30dfd))) (q (q (ReplayFast.packedGroup 6 0x99443e482f89320d441b1825d02d60d640b685ad0a3a09cc0d88875004916b69a28cae8a3b325c0b6816901651266657835106c6097424c816b02da14741258c9b035e009483585950b1e0d8c1ac90e08a3b0d441b1825d195e16b4285851d08c6219c0b5835102ce142c0b6882f004a163c2ca883110e21964314887921021cac3948865034621b2417c35102ce142c2c88597105e21bc32c862910ee4204395872910c6068c435486782d605b443388690049328e636820318e116b60b6816b07a200942cb859106b241ac99e865a893305ac0b681b1004a32bc1e883d3268e092c2d68ca1194600b49a48cab0cde174420b8211093206aa9a4c58721ca088462e53478b0e326c0ea821918b94d161258c9a8fab15041c287d4900712b4401917e92f706a44bd534387ae0f4c26953418b7e16f424f533f8db6187428f533d836606c4138533ba0d200dc988412d824e04b4012532185aa4c8299cc24104ed1a4e34986990b3d4cde1d58569025e062299ac58d0b021a92999c3ab02360612998c569023a061a3dcc7430f714cbe2b4811d03114cb61d5812b03094cae2e1919307ea4ca6049817ea64f145428784d492f706840cb897aa1d70e941d9873683df07bc18744918a5a1a1c37390eb09214c961c586f2892311e42708490a5b3152496c53118a924c42991c0e105b94c862e281d8a627152498942798ace1c3213ac27906ae09d28d6c0e323594bbe1c192ee8deb149494f86f4a5eb1b0497a531f89122fc298ec0e309414c6e090815ea63316ec0ec53178e6615da98ac53d20614c4e070931187164042987c38b20d211741e552f9874e1cb497c52e98a764ba2950d2a117ed4c361d18272a6171c4c03d5309874e0f02983c3a320a14c161be921ca60700c403a50278e2a157c813530186fe1cbc93552a1a5420a4456b52ff86fe420297ec37f0e5e0f1a971c55f073e1acc97152fb8e5a4bca97cc379066a0f1297bc05703ed1ec63d8880ca5eb048c18646ff873e157c37f52f38ac615da978c3a70e560f12955c3a725554bbe0708176a5db0e8c82752eb8e5e1bcc84092518b7a494432052e98e5e4202973c5310dc94b9633e8484a5c7041c380901d03054b8602d81f6a5bf14dc94252dd83d209ca96dc5c50b821bda96cc38b21014b5e29886f4a5ab0e2c0bd52d38d0e4af2968c435088d1ec63d88490a59f07cc89e52b78ab64ada90ec3a124394b361b986870dc54a869508a2aa5970cb41e052c983820b5a963c5e70c154b1632686fea58716fc1fa52bf8a7a4afa960c5630e5215da95fc751202200dc04580d300494af61b982b90dc54aee29e9010a57311fc06252b78c961bfa95ac257256717040eb52b186f646da957c33900c6057a956c3a706f64aae39583c6a54f0dec94742ed88f6134a0eec1dd05d94a8695092a688d710d423552a981d20b6a953c18f13a14a9602b8024a547018c11a52a1a02a11c294fc8110f5a15c23d7c565115d1d662f78408896b1574369865108d61e9c3d787430f8e1d6440d8183096a1c0294ec55b253710d43a352998ca21bfa832c6b318810ae683282b88e8f1bfc3a3846aa52f0d7412c529587824a4e1ab8258a36f0e9c39683c6a2f745ec2f491b6a52303bc80849f18c5e27c23e5c7cb10394a3e1d183c6a51b0e8c13b528b8a7a47d2944c6b30df94a1e14f8348a50b15842bb5283819e05c2940c5370aed49fe19c807aa10f1cb41d39086a4fb17bc20647858f0a20420e9c5c503a549ee21e851ea4f3095c11f863ca4ef16f435085930c790db61d0832706d949d601e81d0a4e70cb430852718a7a41e2937c53d02f949b602e840aa4d70e8419783c4a4d3122c27c87bf00561e3479f5267829a122c015907307c147ae01981d4884f109c8f546f99fce0ac437c4175806e03ec0b381750a3d499602b925ea057015481552638bbe078a8e0c6a50d3e0a848e0526181760aaa87ac05721e946ee02a91bb0279497e13780aca4bb00dc04e525b8ac61c3292cc05923ad47ee24791faa3f312ac17191f8a4af1d0c3e45255855a06fa929c5d321b149462c986a4a49f0df41e0524d92da25cc38a8974a49716348db5247807207528d7c5c7235d401e01e9006a3ab16cc8ea52378ad2409291ac21b03ad19ee33d82aaa46700f42e282d503ad48be2b68472a45b00ec1f8522b87ca11d2904c5c700820fda8fec3a1209d47be04090cca3a7187c12351cb8b26160c35251af80820fd2719c41d0fd902d605a8e32a34316e421487eca32700fc8f747ed80761fb28b8c44721631e843e450af8956423a805c5d922e1401e11285bb20070b2c0eb4fe785623f9a7fdc05d215d3e4e2f28f929fcf16c40df4fcf85420c3237cc6f906413ece10086109f27108c1704f6f8bce18327aad1cb00e53c661ef906d0bfd3c461728a7a9dcb00ac15781be9d17011c17291c29b1f17140eb4109805a105c08481be99a7141426a479b8b0207523c8c38120911de607490228ecf045c0624077809e055403b473f8b7607522ebc3a3202d12663ae87e10bfd04263ae87e1229902d62eb8ffb016a12647f3879b0ece400c0848413082a3b947e741099ff602d424c8fe70f361d9c8018f6f021216842d98fcf085a48da084c76720063dbc3bc804f02123c646c78fcf017200b47888f3f0f221cfc0df8cd3055e) (ReplayFast.packedGroup 6 0x17c49af53bd876215ac81c859f2712195c13d53bb8d364d9a9dcc50709a54a662ad9298a76f013402a815aa76b048420284d6888b0f6c22253b38a0e1454231535981d20a8c9d641b5836a4d629d8c6db047e0da28e6c11923994ebe0268074a75b044c95c53ab838208b29d4c16102ba013c03a53a782d60a8c8195389814e4e229d2c73923a94e4696b878527214ca60759328a7474e7c97753a18152003488f539fa04a01f49bb539d8ad622ba9cdcc3f09c230c29ccc08326ed4e5e34f82daa72b03640758024a7271e8496853918a6218bc968538f804202aa9c6c61704b14e2e21c9376a35716048d5522586ba0d3c1b19224a7130294012538788aa10c239ec73d23f5235601e81d491a7234c46a859e95b318ac56c53598546009235fc6bf26b14a462a3838325221f3c808818b0c8e4e1606c8024a70709cc9c08276a4bb404492e817ca44b412c9128368a703015c0fe537f82fa404401b911ea6fb0a941b4537b8b0a16043655351a6a20b7a9bcc369209608fc2cf536587024d929bbc189204a0154056537580760fda9b9c01d02714dc633e859ea6df1174239536d809a43829b5c05103ed4da614c828f15c94d9e1f284a4a6cb09649b1c2bb06d14d863918c48a6bf15ac1d98710a6bb195c2cf535b8576097a9acc6b90b3d4a962a192a4a6af0e1c04b825ca6ab0eac1b4535387064a42077c38101de025c0bf52e78c524b9a9a8c35d04bd4d3e070838302fd4d361c19010a69708ec12c5343a67a4d0a6c4c5df1b1104262d981088f17106c3c54647801e191a8f3c5c323cd4b161ce92c49dcb17347724d578b62355a97ac3ad25e912461b98490a4a708349294f3f80563cfa178c0bf05e14a261cd9288a4c7012c9315349809a41aa966c52d25994bc61bf92f0a3f700ac8fd52918a864a42960c53b258148d62dd9234862301241885347874a44723e7c1670f9d062e0b4818aa1430df40bd445f8b82117a162c2c5214112762e1849ca47f010491f52e986fe4ba2992c5492649103e02f840ea29701048a553458daa059c1c586f70c6e18cc28f84810b3d4d0e2b580a323aa22bc2f486caa67b0e94997532b8762195c0f69060a64315942bb52bf82fa4cec04e52a5a02205f403e80eca27b07a489e52898aae4a228f3c3ef0a8e4caa8eec387257d329e6548ca70a3d47562b583b30e19465e08d83ab061145e681292a0a2df09cc13b807d25493a5e2568e96a2cb18ec1e550e18766479a22fc03904aa0762228c45108be147a0ffc1ff0311428605d867aa12b41fc3ae91d4893b00fc24e4ee58b4647726c6c04f0172054409c4d89a37a45e47454d779b66082c6de4d6b9b66080c6d841038206041450d4d0b82d605b46854d678bd619626adc5bd22dd355e15a81be9a93115431e4ce38b4e106c40a47f999c6318464b87f905a9338e64b849919c5351601685b3037934c622e84709a3f16cc7724d0b835e00e401247f98ff233de006906a99c71fe416a4831883a20c2665c41d190f115485a4c6d8072321a3fdcc6d19051cf639e87fa98db31c41038c6c996f048c0ae4caf82a201c2643c5c104aa0752416c16702d2231c424819f1059231e0c78195106521ae0b3816912f51fe622e91068a1700bc0384499801a00bc650435f8bd2196a16ac49905aa342c643842f1aee084424c8c87084a356c2178d77195e352416a8d0b0b66104c3fc8499190e10946ad842f1aee35ac6578d4905aa342c2d9802d082605ac0b383e11e7e121c671803101f60ab408442d585aa003401c835e85ab126416a8d77085e321a16ac1af195e352424c816b0a26142c28c816d190e10946b58d5b05aa362424f8489196e21ac0328151004a33dc9a188c6996f12646438d6b05aa36246578d4909121464285849f084a356c2e885a7035e104c0b5816d19c600ac79f878921c646f467b804f1192009216ac499190e10946ad85d11ad632bc6a485a708260f2469882d519c609849338201041a12b42578d1f1b1a427467b42d582d6059c91982d500de03ca657cd45195d126624c8ccb009a321a24cc35f093200bc6434499996e356c24c82e1199532de65b8d7702d2355c9504d45807635126abc417190e35240178d4588ae441a6a0c36306a2059c0b6809b013e00e412c4cb7990e32dc1af8ccf805e01d265bc36306a2059c0b6822719420964017809899670b2c2514cab8a6a0ddc3724b0784ca2c1a43ac8751905325e6508c5d009a325a64eccab193a105c20d8d52995734f46a284191a81327664e8d568a3b16fc01a842b0a3932868358c96918f12bc4634c9d882a359a248c0cd0921326e0b5816d07a200d40124c998c96333a63dc35106b20f0255ed0950c7d21f601e932090f3178432c48779076064442c487598f6105c63b40b386c60d640b6816901664284170486f80962052435c16b02ce00f407a4867807a03ea431c61721f520c62df851c905f162c32045ad8b9e180228ec45507e512660b5816d232d0d7e24c835106c6097428e802718ba00d40198031194216b464d8c99106232ac1af85e1085e1f621afcc99193632841a8850b06be146465b82df094e20ba418c21103561d8c3a49165194d20be24782b5157914761b183590a3a41ac13b449986a20d8c12e816b06b205b424c882f035e06dc0128caf268e32cc64e82730cce)) (q (ReplayFast.packedGroup 6 0x1b5c150920c9bcf379ca6e8ddf040e502aa6ecde7041a502a6f3cde71bfa0814a0554db8ada23e2a6cd4c912ce13744b154cba9962f3a275c4eb09de2fc2a6bd20905bd535602a805727e9534e293852514612ede2938525176d4eae19b93aaa9a316342c0869ea99f082c93141dd872e0772a66c5270a4a148c60154cb89ba2f22a0fc56d22314e5ea0f9396a99313942758c2ca98f13945e75373802e4dcaa62c5990b1e1b2aa61c019001a03eaa60c559020e060aa5fc5990b0e1a921e5c3b30795415e82b86e4a97b047c0f9830ea783059c9e054bb82f61a929e0c549278152e632b86caa96f171435054b594b22f5aa59c32d06660aaa09ac05502693b8676e866d1dc14ff61d981670dae0e2c82593fca507024406f817686030c0494154b1805e4422a10c00f284152be0aa8188a95b003c00680aaa95700cc0385371a0724dc428f549d85560da2a4dc43108e94a6e116822b00de182a1e5c1690dae412c1e55283817e19fe33f82aa82230e6c35981110eee0772297c3710a5d44e689c846a94ff4c44069949b266506e60dc8a7e8a5f14bc941513d93da063c5214a59832a290a506ca59141a067c60589ec941b28345eb510b8a8e037ca4e4bd5822a44f2535c55b0c964a6a52ccbd5141b01ec52c92a71892442c506833914d528361448a0ca21751fc52cd10b00f60ce452c54a9865e01ea885d10b222d529e08382ee941b28340c9892ca2172ba488554a5824201340af54a3863a2f5aa3dd47b055552861cd8110a93f15a48b4549d812605e2a4dd33b271115fe0d6857f03c10ae615c86e6a1cf17bc873538b8a1e4e2a373c3730dcd08e611c8ae6989720249734c0ba02a11ca603d05b21752ba61be921895b32b646058ae90c5a312a56ccc070c522b62603cc0715c945961c49164a9330e241b4522b8a7e48ac23154978b8218f2a4ac01d003202b2a49c47d0d954a1e1cb9286a9231b048b4548f806e03caa46c68109060aaaa45c3890c76515c821548985520c2aa43c1e907524182a42c01d0022026aa41c01d01354af6343852d019a4af2965c731254d1c061d092ca8223155c380410d8c9a4b8a003c111000e0432610c37325cd2cb65968c21168d30760e1809504b52cb660e8b410c962cb260ec64d183941461d29050a9030414177430d854e0c32a3fc3a528fb0dec1e3547ba0ba09eaa3cc3a3259551de33b86c6a7970eb49e54c4d8bca167a610cc21189951d61a6830ca8270eaca0954738cee4cd4363513d854e44f2a38c47f08fa0aaa8e9c26b23a50bbe1cd86b305de4a2255ec5bd15794e4e9c9880ea8df08ec8248259007251b62dd81d6a8d716dc306858d0d4151a62dd825aa8cf14d406792d2a8cb00c407954638b021a82a30c39b256d517e0209248a8bb16dc3504349846e0d22a2dc3a307855166008801900e1515e12e825927ef00e46c753e7884a134a535d3e727ee29aaa2ac01f0026026aa29c039006e0b5a347cba118a21acc61f468b8d1e15ec3455451872a4ada9aec65526b94f5ea2593d70139513e2f68658a89b09dc13980572209512e00b800d0139512601080150131511e7b78272a88b0e1434d85410ded510e1d783c681e30fb40789090a7df0ebc9f780a7009e0612a20d43100660b5a358c6b112d543fe1bc90fe980f18bc603543f848202348f2543d8b7616dc16e536988ba190a5ead369159e0a445ea501f84e609d4120901ea877164c2c586caa8730f9484854378b7a18faa1ac05b04e950ce0d981b104e550c616b941f03a950be0269104a85b18fc231542b8b8218fa380c6b30e01460e36d9182a85311ec29f83e5093d503ea078274a84f04ac0928024a6fb509402d8270953b1b649be4a59a84e29641488a9ca84f0a2c14b8ae4a84b09dc13894238bda07f29b0d36117ad1fd629f87f4a84300340565403a8064c928e9c08323a54ff62a4816725b24ff430b80a2879715141e5863327f94ca62a3838326514e169a9838302ce151c91887cf0c8e4e149a65247a83e491c16b541f85ae171416d535585424d52a0ec22d046a014484d541b806203d2a0cc5e72135505e2b4818ca80b50145eb5415874a4092a09c569025e0632a08c5ef0d8d503e2f886c6a81b0e94827540b9bd637741098df0a813141425054078a2e14242505405a79231429f1c5e127c5500e1679310a7a7142c01793d2a803152498882cf0ded1d1e2ad8746a7ff01340288270a59f047c96753fd8daa4754051856b0bd24f029f9c38105764fca9fdc3f7241200ec12b53f9874a0f129fbc283052e2d02750c50f01160222748cea105d23a42716cdf7041638b29fac2a106114db6027936ca7e7093c1b453f18312015481240eb870203ac0488176a7df01c4285803102ed4fb640393eb90264a22898d13103094fa663a821519094f9e144828315394f96872860d27c7178c38853e1805e01ca077c54301dd36d66d88db5042636f29efc5e30d8d4f760269130983b194460e4c218c9e3082160c2c106d14f6e6e186df1b7d4f660278138a7af004409c522780a2489a9eac05103f94f4e00b809aa7a3104c30053cf8aae4b1281bc4e1206d1ac65fa84ed18611abe35786b123e31cec8f85361a6c2313a9e6c7610d194f2e3608710a7931c7462453c7823a05729e2c32b196d4f0e0709311189d4f0681c80fca77f) (ReplayFast.packedGroup 6 0x8042bf865d2016438c288835b220233546c88aff1ac61fcc25591bb273e32e226cc765043215fc87184d91a32100425589451a661dba4a2c3650a220d6c1398cbf175e02ba3b7cd2522fe346a26cc2190446345410080b50fc61efc3f0907f00660d6c1b0876f0616071c2c0894519b22eac68b842109b2121c93684ab1a36053427a4bab84c2346a4a2c04f1b1a05442018072838f08641e980330db61b642848517035e1f742cf8d170b8a071c69191fb19b2054405c92168ecb251420889450002080410c8223016a1f8483f86db0dae362c025876517560994862c9271abd2eae02590c506a60d6c1e083b71756053c6aa476586ca0d6c13985e90fba34fc2d383e11aaa121c3c3916d19ba35840a887649b1708644a286db06ca0d6c36b8d8b20c609ca6c5ccbf015e14441ad8bafa73e327a5d5cb0d00de24a24a2c2190446362c862836106b60c2c1a986d707820edc8738d25170246d44a2806f12a525169508baf128a1acc08e8baaa36b053c68d50e78096358c1738b80a18b34ac0258d149b170d6c10c803306ca362c857caff04e6013c21280af00e64cbc9364d8b8a220d6c212917895ff109492c47998bd619823b7c4250fb515fe3ef8789044608641138201016a34bc68e857f1ab21dbc8cf8d688edf089c10c820104461f7c05a8d1d0f1215fc6ac85df0096360457f81e30ede1e643f984ab1b1634ce2f48d329b170d941ad827319920134056807d195934ce36c86d70d8934862c086c495ff089c6c082191a3a1b6c36b826304ca35ec493c5e90cc11f7636d86d9035e0f442e3859e8aff089c10c82230db6146c1b385110a1206bc1e987dd1a8e15fc6c090e70b4217140e28d691afa12241ee843f195a4584664457f844e086411187dd1a8e0f341e98d1d1a5e080436d86d906b61b5c1b081af0d561774173830b124e167c2d085c10b8a35e46be86750afe35ec57f8b0384c6198257fcd1d05ce1774029820103c21db43e690af0d6915fe13286150afd249e68e82e706ca0d6c2f582731af6099457f840300de2c0c4938d690962053467a8d8d19c11f761e98d1d1a5e1b6c1b2851b0db20d9c288835b0a120d840d785c70842439c2cf8d81061617ac17382731af6099457f40b580661b6c28d86d906ce144428481af016a0f4c69085c721ce167c2e585eb2a2e1f7486288311b09348636d86d71a4234a44028d671a6934861e986db0db206bc690859f0b9617ac8ff90c51a9534862e085c51a66174c6908d230cde46d2699c7dd238a362a05ad51b016a547c1318d332a3a476c69f92531aa9476ea67876f0f321fcc25591db0db61b5c32c85e91a9e467c6a151db80961b5c2d392531002459c6b94d33aa421b6c36a86d71a52476c339866f20b634ec69995238e620dac31e55218ba2174c68c551f8dae02c2a8ecd192a1a345a05ac6db0db206bc1e885c70b3e172c2f480b51a2a1f7428e8d20816b5474a8b87dd016a467c28e8d5c816b147405a55179a7216b42d19516aa3b34b43ee9514aa37546c8628d5eaa3717448628d350fba3614a8695198a3a352aa8bc51d1a65545628e8d6caa27169c2d28d4caa2346bc2379208a6a30dfc9a8535b8a6e4d6aa87c0510066086403a550d8b4e105c8a6550b86fa05da2f6c5e10bda08ba346c4890b5e1a32a84c4ad0bb61ad2a83c2b30e7954160c492a0a7ef15941d28188a1af0b349fb4d89840a36222bed23d095e15f427a868d0fe21ef2819c38120664ec432d4773a1ae460214dc04b04ca402c3b9829aaa07013403947f38bbe1fca7cecfab082a3e72345c02d09120ac43458fe68ec31d840df55018a7215da6ffc56105d937a66f48dff040a37caa7fc53f093d41de0168fe720ee0f8aa7ec37905b20f1252fc62d14bd1a2e3b0868aa6b7127c2868576a6a31cbc37950238a6e408a9a0c38103824d42810c38106ba4d6a3dbc5350ae21edc8104619a68218f436d8618a9030a7ca4052a985420cac95454fb86f64872a60c3af0ad648040c4811327111ec696686870f61060e1cf8182a77703a49dd531d8a864c729e4c71f279102ce92c80b28c8f059c3234399873253025eac33117a94eb606b93aca5330e7494c53458a6e4c826abc0291aad4bae1b187f90c4a0d4412e516f8a924d1276bc53b25d52c2ea19916e896b0e7c25a4a7781fe29da1c9c39b15f90e461ca839307222c2a2eac4ef0ba93a9e75382651dad286650c928914511d9e06a8766a9f301fc1b45375802e003404c4bd18be6167a5e5cbcb09ba2f42230c46126e953de84e84d0848b091431154e99c0653a470e54f5870a1bda56ac27f15a92ade142828f156d0b661aa834b05b153b60d794eca8a7152437b529781060da20e5c09b03964a5ca2954f388fe04f2341c2a50d054d560b49354a9e30f5c2cc858f0d8e1342a77d395202153b60d98258a9d7380ca74c4171c211d9e2418766a57f1524834807d257d50061c29400a9cf1acc5e754e59476137451f4c47988e137461d4dfd870a1a4c37b4df19be2082c10a8dea9be337c41048dfca9c737bc1018de4a9c30cdc074900e8ecf0a8c3b346838d2a1a0a4e0c1a903422702a44c1a90342263a9bcc38126f10fbe2df83eea6eb16fc9ba46b9875a1ae4a44522382ae055491154df80a600cc03a54dda11208baa05c033275d4d8e1639362a41b)))) (q (q (q (ReplayFast.packedGroup 6 0xf6464685cd06450f6636d86d70cb10c8e10086490c2a463433a8c9307b2426c89082e3064631aa1ecc36506b6447c13b41f1835a085c10d80b504021b6c36c83530a220d6c36b851707f2321463a85d10fce320459087df21c607c463c83d10b8e1f7487d81ed0be2323464984d1095a0ff41e083b7162507c60d680b519021f9c10d83f90a12145c1ec843103e21714647849f263d07c605a81ad043632141fc83d90862169c59187e7079e1b6c36c86d7035e2f4c64488ad17f222ac87d859f191a07c42f8861517121abc6494bd38db61b54a15825518bd2c8e05a81ad0436321436d86d70cd6513c6464b21a29a54342bc85a1197231e2589cbd30ca22c4a313c627000a46323f3c1ad043602d464285fd8832320213ec6d90dae17c418386ce835b06b405a8c72835b080405a87e70ba609f42fe87df0cba32f417190e30fc2313464785a51902335463e81ad0826106c63c8c87164506b664782e319b2324c33a83d3190241fc0d686db0db2142436a8517035e2c843ee859f18f2127c2e083cd091232248c68c390c4e0f72590c2e319b2324c1b2835b0bd609cc6468cbf04ca100c5904cd98db21b5ca084cd58dae012c20c917f0fe6466c6494cc1882e47ea65fc36506b61b5c1398c8d04ca2d3c3598b3c997b07848c0826304ca31f43cc8c8c99731b6c36a866f197917f605a8cb918f2171c3f385d304021b6c36a85fd22ee32f66a48c888bfb02d465c8c7904fa1f9c2e98201082632f42fe85a5189a323a65ec66f190e322265cc0b50fce174c10085a72a1a18042fe8c7d082619ac5838c8c9647171c1b283530a12145c8d787ed0946097459147998db61b5c3cc4c4d8db21b5416694b696470b2c8a54b078db60d941ad86d70bd6198692c82710cc11f9e13e8225016a32122efc6d90dae1b1436384ab05c6473c3f9427d960e2c8c05a81af190a16ec2ef87dd04f9177e639836506b60d842f185e10616324c13987e7191909f65d78c7d18e61b6c36c859f189a324c13e85df0096080436c86d70d8a47e43634c4d98e60d6c1b086ab05ce0c2c4474baf8db61b641e98c4c975717a46464b23816a31d258fcb230c962c7a583c0b50bee08ca581c6db0dae359a57fc4b7173d2bf61a9894586b61b5436b83c10e6509f66408c79082a31f20e3c6d90dae4f7a05ac219044602d4209827d038e49f41b0835b0612144436b8517127b134c364476f9a5a106469541c784fa071c05a82230432080449e85110a2e136ca90836106b60c243b2876f1aaa34ac68c8cf11ac60b942588b9e927b09f405a84130a22145c2bfc4d523d913d60ca818f139909f605a84130afe1f6c02781c70446086413e8413127a106c8eb84f4927b0d841ad830b0826346c6968d7305ce2e9433591d91add13d61b2835b04e60d841858d4f1a2e34a46a582e70cd62c1a13ec36504320d6c2bf87dd0bd609cc05a84130b8e088c0e383530a3a1fb41e0825d0daa1b5c39984f515da2d2413e8bdc8fcf0b9c1328b088aff086411180b5038e08042bf952108261d942e3876f0fda32923b7c4191a3634b46b99515009644042d1866f0fcd15fe3b2857f0fb91d963b284170832350a3b2cd55083634fa2bfc36506b616042f482730afe104c20b84191a861fb4654457f9a32357c3358265169113d6339866b1b25071e05a8227038e356427a8581082635a420a8d470fda32b227ac7dd1a8e136620a8d68838f089c10c8d1d016a104c11181c709b209946bd92591991136668e8d2f19ea0b941b0835b0612104c1b284f524b209cc26c44f59a3a34bc67a82e506c20d6c18483650afd071e11382191a3a088c69780b508260d941ad83610fb6360418582e7038e13d42bfc27109b334bc1a9835b09b113d60e38227043234741118d2f016a104c3ed8d8105ce0d841ad830b06ca0d4c57f827309b30f041db8afc838f089c10c8d1d04ca35ec57f8cc8816b089c05a81c709b235620e3c0b5044e08042bf865d044634bc10c8d1d038e33d487186d70096498c8c087f32016098c171876f095645d46bd44d9816a089c66482270432088c05a82010afe19746978d1d038e33d4019836506b642ba0e3c6db0dae011c74582e52016172c0ef8b031af502d62bf865d0446086410086db06b61b5c1b081c7061202d42e984d90db2144436b851719da32f402684f519fa1d9467884d300961b3c80585e919f11d962f7842505c113d667985110a2e1aac173919f09aa07846788265240a33e226cc0471d16458c0f1900b1a6a34e41318926816b08641b0835b0446071c184857f21c60d9436c85110dae33ac05a95211a32012418884011a4a12ac36785e904e632fc0c480ae816b071c10c8ceb044634541b0835b061208042bf80b50fc61efc3fb85110a2e13642f78d251a36135425882e9127a01bc5c344d989ea0f4c36d86d9035e1f742cf8d170b8a348c26c8d2505d219d435a84b11a35136636c86d70d9e12ac26c44f58db21b5c2e585cf0d8e349226ccd1b0912051c27a41c78402086411180b50fc241fc26c85cb0ba6071ca9044d9840215fc32e86d90dae1d9426c81e32386098c171876f128a17bc26786ce928b438c100865d2016470c17181e304c61b5c36486db0dae12ac20090c48edf0b8c100857f0cba402c87182230ede34e46608d3515fe34ac8bf8d2c8edf) (ReplayFast.packedGroup 6 0x168c69f8ca500720f343318615000a144428486d70a2e08541058d2b1a3231f43ff83c9247601446b18d6119e2136c6aa849f0a1619d42588489027e30bc00488c50d5e002a0e4c143039235740028c6d1949072600280b5039235e46368cac83931b6c36b8d6703910ace84f8b0683cf45b483690d8839306bc0f382b30392170484f842519110ace002820b18e6086e21294de83cf00140f38d8518da32d20f3c1ad000a19ac543842517a632220e5c6db0daa525a0a1c311028617440f381cb07b20fe40d695130566353430087df21c646f4677821b091a336c2be8c788437353428b8509093e06b4002835306c22a14218857d19b60c7410d8d28863b05540a589148567050c0f381cb0ba206b415984890916323c673857d21b233ec3ef90e323790ace28b8509093e079c0028a968287079c0e583d907f206b400285110a12145c6a38311093e35f42448a850862050c159857d09a633d42578a92856734bc6be835306c2338410dc2db056629ca0f3c1e718f20f640f380050db21b549f4821b0b8a48cc16694070d4d086e0e585170a12127c1ec81e707f210c40d6931f191d079e18881e681a3053425680d11005079e01981cb07b206b400286d906a6142436b83610a2e127c0f38d471afa16bc0a18d2f063a33d42be82db19c2086c0eb8f3f029a499c15985810f1a49a425586cf0efa0b8c0d4831e8afb013c002815129550c7669784890b5e0fe41a9851106b6145c07f84af028e134c2be831d07822f120a1c5af035a0ba46708f3f0f1a1efc3348cf5095e050a0f3c1cb0a2e142424f8033035a00142e8951303ce353434491bd19f648ec0f386268d1306b43ca907f1e7e339c1748627842a34da174c0050c4d079e0e585170a12127c1fc851105d21ab407f84af09a61a240e581ad0ba2082c68a8d170912079a356c2e90d5a082c10a8d148e7733ac1068cec8d5b19a41058cea8cd300cc002923a87bf12b469242e98396174428b8509093e06b400283df0cd246f43cb87cd0d5a12242468d4f19b619d4a8482e305d24f546948581079d1ab6257851107f2145c2688c2c8cd314441fc81cb0a2e142424f83df09a200cc0028669247633f425686898daa31146168687091212345b882cb19b519a60e585170a12127c1ef82150a220fe428b84d11a721dbc69443df83961ffc2e881ad0cd21a2424483de8d1308546944669800a42743ff821519d90f7e0a2923c83cf051c91e41cb835a072c0f383df0fce350c69682151a5a35cc2d285d107f21b6428886d70a2e47143f087df20fe19748718cc119be3204334804b240e07943f98cf305c612ac6c6446595522a9c38a8aa087ff11943e242f98db21b5c2f882f90d8d079e0e583d907f206b400286d90a22142436b85171ad2350c6b985d1189a127c6b881e719be0f3c2c086c522361b1a0f3c3f90db2145c36b8511209a346c02591fb091e1e2432e90e307fe1fcc25591670d9235bc17181e70ca2193c61b4669a09a346a313c0330596055ca2c80f887bb169c33a85fb0fc241fc3f883e107ba1a243138c8889b314441ad950487bf35c4188c5c509b1072e0e581ad000a14441ad9179281632020e5c1cb07b20fe40d680050dae35a46a18d6f086200cc18883c91ae219d482d83cf03ae337c156873c8623169c0d686db0dae34b4188944f1a350c46025880083971f9c0e58310879f00f480143118dae19a46ba41cb8fce1aac32483d907f21ab42fa85810bb606b428885171a8613442d381cb079e35b433185fb0fc21f7c83f90e3062233cc02d82f72172337c8fd8c4d1ae10f3e0d686db0daa1b5ca9141cb800a146c28885090a2e1dcc3f38d430b4e176c1e781ad1ada198c30a8ee50fbe072c6b8867511b21cea0e5c1ad0fce35b47728cc70fc241fc6a185a70d5a160400286d906a6142436a83612466337ca03802b0d4e0f7c21f8ca9248e01f480881ca8fcf0f646b446ad8bb61aac1ec83f9079e06b428885171ad2350c26885a70d5a17042e28d6d1ae2198c30a86750bf61f8446c918c8d5b169c0d680050db6146c36c85110a121b5c28b81af0b3e1ab46b6877398da329a356c6630c2a208447088cd0d5a47c22fec5fd0c9e19445fc45fd97de19345f543d98bfa10bc1ec45fd8b760fe400285110a12145c63c85fd191e18342f1849f19021344649876f891212b461645fd8b76136600286d90daa48cca03869e835b06b420983d883e31b5436b8730835b06b40f88c84835b06b40f883fd8bfa31f20f8c1ad000a00cc1fe946d28be07c43b28d5883e300141fe945f006651b40f8804d1986105c26c43fd8826001403c81f1009a06b466281f1027e0ab4027805107fa10643b78d1b19e60b9410687728edf06b420985090a2e1d943b791af079232ca1fec1f1009a104c66483d9800a18420f8c0330826001403a41ad882607c40d68c790826001491f85c706ca0d4c66583238fda09720d6c1ad0826106c64081f1800a537a0d6c005016a321420994de816b06bc2dd8bae800b06b40028413213e07c405a8c7c843735f46a38d8119c219d4a8341c98db61b641e98bd0800b07c40d68217043602d436d86d9035e321463e83d30be61f742cf85a10b8217140e281c91912080463a8c8f0cde15e43f1877d0fc241fc63c83cd00be17cc640848922da0f74002843f18be)) (q (ReplayFast.packedGroup 6 0xf4c1148d2b0d4d183e00286150c1e194a30ac0050bf61854114865387760f443294615800a0eec1db86148ca7194c20a84191f99194e1e983d11f7e106c7f2461587a60f447ce459d8aca116629e85768647001427188d6862f00141e983d111ae234427483231191078e1e881e3082a10647cc41e387a60f447d0841b1f2900162be80048357092c6a2400583560f4400281e3082e3af20f1ced3035706ac1e883d3193a104c00d802103c60c5c7f9925f0b390c5e1e881e308b23fc40d583d3193a104c18b86650d4e3fe218bc01b004202ac00a8413003617ec03983171136001499e8668862f104c0d583d107a632741ea83d7062e11c423a85390aca147a18bc19510a9078e00d8021015a001420b81ab07a20f4c64e841303c63f0c137859c83c7098c22c83d1000a105c7e085d1002a104c00d85fb00e61a3410080210cc6185418b8f790096078c3b587eb0ca60fec05588cd0d5b0ebc997431787a23f0410e821903d23e5c7ad888b049621c49a5837b0702226c18b888488b3104c69884588c631414808445987aa18c422c83d70c4a1fe4357851f08261ab423a46af8b2a161c36a835306ca000412b863e8d5b008400d856501563932318c41308e106ae1e983d10eca35a2002c5fb0d1a08041e986af1f0208747cf82191ebe08847e883d11f6a00143af87e90b66104c35681ab1fa6092c438825b08e20f4c6aa8d530b2a163c1ea83d7087e116c318851f1faa03bc32c41ab88260f4c238845d1cf100161e983d11f6a16cc0168015004206ac0028e7904921b92357c6af0d1a17ec209801b002a1b34039873b03b6163c2c3929a8e770f4c6aa8d530b2a163c2c385990672226c1dd81a91fb617dc46946e5813a11747e946cd87a61b342be8fd08b3b16742ca858f0b0e008c00d80150b32008423a8471015a02ac32c853904d64ef2366c4130d591abe1e9868d0bf6089c7e882231f3e35546a98413076e1ab444d86a700f51ab61e98d551aa619cc7ed86a78bee11d2346c015003617ec20980748c1f104c2c785870c1d1a2620a84191c0919a646683fb117d189e1fd88bc8bf70f441e984130b1e161c2fd94eb0c1638722fdc5870b1e104c1e98627082a17ea313c5870b1e104c1e88e0307a6380420c860b1c09180620d8e128bf7106c3058e128bef0f541eb85730b8b15d428f457d882615e62c785870c1513e61d7818889970de41e343e58dae158c81c43dd8b0220ba1ecc2e704ca07821e6c5b1005a1d8434640c9819a03244ca40cb94e6262c065891286d70144265432388f65024176432182aa4f6218fc37d251d0c7634d92a886230dd431585270dc9086e22e8fdc8397053419041ad93fe17e4522414380f60f041bf873081df158c23a40d1805a0f82005c53b26a10016125820f03790006000814300161074002400b800211540e54005863e0c74188821b01de0014000945f00160b3491987dd035a1b641a986d506c24e5c2e582ad0daa1b5c24380d1153e2aa4553871718ce322464a814d22ee1b343f183b51e9103461068c6718fa31cc06885f119250c7e18e80050002517c00582cd008206b4288835b06c210aca05950f29be01d48d7804f15120bb4184873b031a2fcc5c5810714550c7600280010b8e48fc1b28353063a10ac28e8322863b00040a1842919090c46002800128be002c1668c7501de0014000945f00160b343ee85cb008206b4215807929be01d48d7813f1a56013c243923d19d9086e07780050002517c00582cd24661f740d69511043642d42158429083a072c63a84870ada0ab46428c6718fa32240a680d109f2324c3e085e90fca3b94646421b8a2214240e4c36b0aed03be0028001035a03bc0e4846f08aa0dac6b686111aea35a43368bf68393086c00040ef80160014000945f03921a1491f81ad01de086e85a842b190103be07786d50dae0f944e88bf517fa2fec2a887170f6d0726002800128be002c16692330db20d4c36a8361272d002e0028001247e07242e383cf0a12145c251920908ae115400541c98002050c214842b190a00040a1842b0fba07242f885e9083a06b463e8c8d18e6012c40541c98002050c20e842908560014288851709a24fa454d8c93190212b463e4143800a00041a985c7247e0d946438322816b10848f6400b86ca0d4c12e400984c61e62000c1430002002c6ac80091909002e05a8c7d085e086a000c1430002002c69f8b031a95002e00081c90cde002a174c04f195d002e0a181ad000a142428b800b05d234ac6aa82150af21f8483f878719ba48cc6b0849f09122a52174c6db0dae0ba2005c6db0dae002c174c0091ace3232005c1c90b46050c0d68c7d001641fc3f085fb0b9e54843ff8d62843700cc00293af19890026002821a80030014004821b18f200242e681c90cc6168c31281ad000a0ba462f90d7191e486c1e685cd035a0014640848922da0f740008c93102a41f463942e985d206b42fb93e90b9a072433180050a12145c8ef8c672466127c54a42e9835a17dc9f488050fc241fc0028c810f0e12246339233191d00260a181ad1a7e002440287e120fe31f40a18d3f000a002c6aa82e90f0e48cc66e42e99aaa34ac69f835306b6142428b8d61093e0f0424483b714f9002e0a18d3f035a142428b83c91ac247ec66e849f05d100260a181c9035a) (ReplayFast.packedGroup 6 0x235c22d819111ae1b5c2b5873d0d1a1d7e0d0883a8e7b0644239473b874e1cac84246e5909e213442284dd08f21ec2357c2a1286115e645785788d4f0ecc2b5802126ed1a7e2b394c48d1b059c2a390388cd314fc2534665864e0f12329c5870b321a849a9869e8bef0e2c0bf45798b1e166436586c709df0ecc99744e98e6e283225ac4b71e690f5e25286a107a20f5c2a084a087ab0a8419383a1061105c6247817086b31bf4191d0ab0ae106460c88359085e23741ea86d506b211bc25a853b002a008496085770aca13bc04e809b07124c94191857909d240c484c94be8af3064c0d2884889d3208c0ca882486470f54992853b0aee15942b085130daa161c011801b0b320f1c19183a1280604f435290a109d113be010801b015616542c786590a761b542c390691b5213bc2bc864b0c824ba435744ef8d1a20d225ac0150bee441c62e43e5886a12d21eac6e507aa16542c3863d09de00541f2802101360644238842f1b4d13be0c88471085e00541ea83e50042026c27786d718ba17dc00a8021013619c46d744ef87aa0f9441b8599033e066c334889b104e1cb49a143e582ce14f41f243d591ba0f5427786a711cd13be1ea871511c50f562ca858f0cb2064400283d51166230c473842f0c9638e46458c8d0bed0f562ca85870dca18f40c8800507aa229c45b842f0c520b5439d85f71c690f562ca85870dca18f42c786590322001400d80210e7a0f5405584ef117618a416a8ee7199a17da277c005032216542c786590dca161c31e873d07aa4a84217864b1c7215cc27786530cca0b5481c473d8aea1cf432590090c5222942178e388e7b15d445a88bb085e18a471a43d58aca05a42ca85870dca18f42c78659032200141ea83d70aee147c2778665116a22ec217873b8c523222332c00106ca192c6c282590cc91b962c781910b0e11bc30546cda02a18fa346c18f109515e6325864f0d5e424c44043598af2064218bc56109a106460c883170b2a161c00a802108de0d6431e88dd0d1a0a6444888a10c520b5436686d707ca17dc29e809b1d191b3616a88930b2a163c32c88a30c9640246c285f68d1b1c4c18b846f06b223742ca85870c7a163c00d80210d9a059c29e83e50aee1964288856501561abc38a868c8d9b16542c3863d002a008404d86cd1122228431486731d091b36391819f10790d6646e92c10a761b5418b83590d5e1c7444f4359a58214ec36a831706b21abe45183d507ae20b40ca851f0aca217a1acc3170d5e192c1ac46af8a761b541ea83d7112620b40ca851f0aca212a1acc5950b1e4b0432c853b0daa0c5c00d83d507ae0084416851f0bee15940558eea862f0c5c1ac807a8d4f1c54472468d91ce237c461864b1dc119a642a818f106d199633288b90c5e21c2332c6290c5621a2329c021003602ac1ea83d70ca622dc64c88ba8ca718a446188e710b6189e21a85fb8c960e7c3a34359862e13bc1e0835906b617da277c35106a617da18bc3d30046006c00a83d1032210c418b8071065a13a419081330ac253c43968ae91052066c41d44e9a7ee20a40c98858862f0ce4430829711b9078e2b084d2832322c4002c01b002a104c2fd80730826163c2c3860b03220f441e98c9d000a078c20a84191a8e0c5c2fd84130036005403a83390645064600284e909c6064446844e98322232c31381e2832300140c888d709de20a20c8c317000a4cf446b84e9119221648508191107515f646b845b832e216210dc3a5246d078e2be81e3113e086c1e983d108b60054209801b0bf6001464e807300ea34fc19c8323045a194c46b84e907a20f4c00a8021032e39bc04c837d21424144426445b87a20f4c10d80150036104c2fd8005193a01d40398223062e0f4c1e88d3f0646235c27481a11192428441d43238bee01ea18bc1e3113d086e2fd84130036005403983d3000a106c6ac83d1193a163c2c3801b002a0c8c7d0821b0402083c1048f61206a3e0a10dc3d3000a106c10d8f61000a106c2fd84130b0e0f4c00a950f062e076422d9231289239ea22dc3d3002a008404e8e7a862f0f4c002841b1f06005400d84130bf601d418b837b20a2116c764460f874643b222dc01b271d0c5e1e98005083639ec0f183d3000a106c1918fa10bf60f441eb8317012e116c78390910916225222dc83307a6054479688c703420b9442488990f5e222218bc1e3002a0f441eb80211122026c1ed931d1129086e1e98005083635641e88c9d03c6005401085b3005a0c5c73d821b049235143b1874908b6224404d83db2132225222dc43f012e116c1f188c7207213a442485651131086e1e980150042086c432431787a6001420d83231f420c5c7c1801507a23274010860f0cca092410dc24b04360272332c015005a16cc1e9841b1ab200846a287630e9201ec2fb865310da0274274843f07c5194e2c7801b20a61856a7d909a8c1f0f4c73d43238bf6104c00d801500ea078c19c889e862f076c0db85fb0826006c00a8315045a01d20f1c0050c2a1064191860f07a60f442be8c9d1a8e17dc18b83b703c518561e8832307a6183c69e8d3f0bee0edc7ca83178bf6104c00d801500e605540ab831686470ed441683b7002a104c00d85fb00e6001420d84150c1e0f4c30a81e31ab205540ab85f7062f0c8c18b4615802a006c20985fb00ea))) (q (q (ReplayFast.packedGroup 6 0x6c62fe8b1f163904ee308822918f901de31e845d04ad01262888517038d00260008d13039635940f08d83055e0dac67480091aa216cc6ba84151e7e1e2487181b11a4e012c3f9917f095609f46cb4009800a072c6b281e11b060abc10080090b7247dc6cb85db06d633a436d86d90a22145c6ba84d1095a04ec02488a90f2e167c3a685e71a4e012c64a803500ee33fc1758780827735d415781cb1aca0004689813b0406349a157c1e11b06072c00485110a2e0abc0e3c1c7223609f2157c1cb0a22145c26882af153607846c1800904523252157c1e11b06072c6b284ab04fa365c2568d7484fb1b6436b82618bc61b12024c7f30802349c02490c719fd0346016907f0eba034434381be83c3072c6b285110a2e35d420c826100120be469381cb1aca07846c98d750832000468985a910dd07860e58d651aea1b6428886d70a2e0784693904d039635946ba84190a22145c130cd9709a2471a0f0c4190002344c2d48207009607846cb85ad22e645fa0f0c0011a26081c20c85948397000468981e104c2360c10381ca84c307841b58ce90402000468983530a120d8428b85e522be365416f82b504c23544253848f16dd09860028ce90002344c6ca82b506c20d4c16f86db0db2142428b85b90b3e35d4251848d110507866ba827d1b2e14441ad83610a2e07846a8826119fe1354258840f1a4e0c4c1758b870836360c2138c9484c3078413e8d9704c23fec6c142618002344c6a880090b9e106c13090d919d21f8405c8153212a00dc65d41e184fa07842f982af1b2e349c288835b06c2145c67f84d5062612c41758b9e855f325402e8009006a0554039427d8bde07862068c948397427c6934009992a00240268cd68013002469381b1a13e1b6428886d70a2e06c482684d0836335d46b2813b09b209f48e38d96827700140d886db0db2106420a8d831aa2179c2dc859e801335d40008d131a76002467f813b1aca07846c4413b86b60d840ed830919b233fc0ed8d750002344c69d820f0a22145c6cb84d5096243a41168a768013076c0008d131a76083c1a9835b07860d84004876d0f9a04ec3ed8d970616177417381cb045a29ea0e5c0050db61b6487485e509561ad433a8d950b6e167c1db8886827734ec6ba80090eda1df40ed80011a26083c1a9835b07860d946b281cb0276364c139826503c20edc58641e1883210546c18d51234232ea0e5c1db1aea34ec0008d130a220d6c1b085171b2e0c2c26882e71b1a33a415781ca82770004689820f0bd2177c2f48419082a360c09d8d5080130004689820f0db61b5c0048d650096498c805910104c6364c4938d9680130004689820f0fb6365c2ee82e707b207840048d928b3300c4027815100e516562f485de86d70004689836b041e34ea1b5c2010002344c1018c9506d6349a2c7c47b093d0976002825d04b201f43d5458786ba0d3c16b40cb808248fc3c8924881930324065457d800a342c65045798022456225cc0e1259106461d5811b06563f3a002c19111ae06a400243ff8aae1b4c23c85230ae21f4440987b30dfa1bec25c834707fd116e2b18708800b001444f43d78c9e11aa1e9c56b0041006e2829376800b1e5422d800500360f4446e828910fd006e002837b08b6163c00d83a304764c1c3e29382803700142c7801b0c290f461d1906080470dec98340218e56314a002c0050f290056302820f0422080c7ba40058e16163c2cc802100464cf400286c50af10016011933d0042163c2cc80050d8a15f2002c02100464cf400a85870e1607540c888d7000a0f44850875e87a3235c2ca87e90b1e16643678faf1ed23e3c1028860800b0084011933d0fd2163c2cc86cf002a161c38581d508b60f4c19a83d107ae52fc0028ffd1ed23e3c7ec8fff0b62012c30688151fed0f5e19a83d702ae38921e8c335267a064446b858f0b0e0f4c1e8859507ae183423a815708610f5e2c3859907a20f5a2cac8c909ba23422bec32f02360c3a2bcc3a50b1e006c0fe8247865e046c4104023832215f2010c0150b0e1c2c0ea880b0322235c123857910ee0df4850865300424c8c46b887708e6151c34690110ace031c3b786e48043091c011858f0e16116c00d8021065e07f405582748af34bc4395832f0d3d091e22d935f0ad615e2011c19111ae0e9c40585950042091c353887702ce0df401183688e17202c0c888d70e1620941be90a1104e20a441686a708e648c42a3868d2022159c06386e58f1a149c0cb86e4905b2094414837d0e160ce40c888d70e624fe44168197107e0a04421482d832e2152414d0a106fa005401090690a924c4c04e845d297e1bda413c339261520960c8875f11ad1c2e1d183390322235c927875e8d3f116c1d3870f0d3e0e9c3854823a53e0c423cac1910f2a235a410d4752439202e0c8835306b61b5436b88038e620f1a400c435073a19443a347f18a220d6c8bc476b86ca1daa3f5c3a125f91b36366863c8fd3223c47286b311a11f9e2968479019a1ec23eec4dd0ae11f1619790528f7f3db41058f508f6f0dec949947c8f330dec82847738b4e00b41088f188dff415c37f476f8ede1dcc46f40238046166490e904f05551e560d388288f1b065c42d47738e4223723b7c72111c51dae00082588ec30d14973473d80020d941a9825888b716542c786590322) (ReplayFast.packedGroup 6 0x4f5a353c3830d4d20ae00093f2904300049b145dd86ca1772385c56706fe0e9c010c72b0e16008240ac47f09411dbe394876e8b371b54a4c459787620da22c8c29f05dd162614f94a68137080c1088f90803f377c1018dea8027004c44e801f104a004c40a884703520ebc142887a8027205404d8013104a16241d1819710820a2442945898746165c2c885890b3621ec14488d2902b205414c88da902b2054397889c902b007c992882507161b542c4859b113a2ba440a807b074e20bca0186a525be20ac410888d10ae4b8c467482b90ba064c415482f8b12166c98a94ba905b158c3874013802606cc0d7837f04ae20ca00fc01f10ae063c41c401f803e026e0b486d51059007e41f889c8027004c00f8099105e026a423c849108e06a44284849832e065444b484582aa1352421c717251120fe0cf8838907b0a7c95e483b8ac213522fbc5490bed20de32892e2906b3bdc1058f0c9067236c1488872905f18ec1c494ec905b0e941bf904a829305240a5814f1b9505266fd81491b9d05064168dcf0282375a416c14b028a3722413c5970b1240541c3863d29d915760b2855d104d180e78b86031ebd20a629583e4904f10d48b8482582ce1b541c5904a902b059c40a48219182192c46d481587420df4825480b80d2070c11547798d361de2402c5e523151ff63448e008fe709dca1985de8fe3005c006809a8fd30e9497e47db81d2408a3e6c63b26ad1ece1d7911c8f6315541fd846c8f570ebc3c0470b8e161c321f2c16507c91e461be853d24de1e448084797a04a4fc42d647958d7a1adc1594791a7ee1d7c9a3478d8ac61cb41d3870c8f1315940c547818aca447400281888edf158c29d870d0e161c3a129c53d25e5093e127825306d11db62b180b08ecb01ac03280248ebf01f401b80048e9b14ec2b2838b202249bc99d911d031201f4002470b8bd2420430b80fc8e13016420546fd8dae0ecc81d46e58ac24742367c6cb241a1b12230c03b08c20fdc2e186f6800b001481546bf800a5302353c00529dd1a7e00293788d2700146fe41b5800a06d2346c0052729198600294268ca700148e64645800a29fa30ac00526b9181600293848bfb001494845df800a4e222eec0052449176e00286be8b5b0014952459f800a2c2a2cac00510c515fe00291dc89f700148b7412d800a04b226cc005212d109e002869281db001407643fd800a43521efc00522050f6600290fa878700148684329800a13ea07ec00501f90ace002859e804b001401242afa14a162c21e41e58e6228320f0c4790a5a1ec20e5c5110dae145c66c893c83631a8c8a084a0809301240d88abb0c522b020d8c62f0c562d82024cb65158a18b45bb40098012012457e40d18db61b542da863c816f179c11093d48093012406881b11ab232140008d090a220d6c36b8517199201340e5813f02aa055ca578cf509a635a467092a1016e10546a383d92482347418483310ffa1b246c041cb809a4f8465641b181a201246428cc90a22145c17085ef23da13540aa81cb03c903460d8804901a20acc157836506b609cc0f084d902aa07943f842af86ca0d6c139827d000231cc1178c8d0cd6099453641e185660344288851724fa078415781550afd0abe1b2835b056609cc02983530a220d6c28493e102fa07948128bd883cb014c7aa41e18cd619bc6b78d85083654620d8c1b103c20ff40f282af0eca1474576866f1ab90abe0008d050daa092c6ae93691949079620c81e50002341c12582ae83cb07940f0c1e10ec90abea8a876483cb10643b295150cde2bb20d8c0d104fa0124288835b03620abc19481e5084d0ca6288835b07bd079635580d104fa1b6436a86d700962a245fe85950d6607945c585a107860ca435045958a22145c2688bf2855f00041178a88836309f400081b118e631bc6498c7d0b52177c4378baa836309f400082af0b2a06c42d485a70b46340c28e8d0c8b2b14441ad8427aa0a013c0aa93e1193d06c6288835b03620f7ea82804f02aa4f8465241b18a220d6c2ef886f0b2217a4a829179009e06c465a42af80021b6c1b2851b06a614441ad85090daa1b5c6928d111ac6012c2d49505102a013c0aa8d9127c201cc82d8257006a50b4238427d800208441058d0081a30abc84f83fd0a220d6ca82917905ee43d4646866b18be09f4068919118f109f6000836506a6096413e8ad686d700041088c6e855f0874157815500f10abe1ec821d00f20abc1b543d9843a014492042af855e1d921e1c0010b521694687436b86b614440aa9504861308441018d1c855f144428b87ff09aa103a13ec00118de092c64441e180020d941a9825723221daa0e5c36506b6496413985f3201906c6002802f06c2145c03e922300e50346646800118de08442d386db0daa173440287730fc210fc3ae8d45049219142de8c8f01a22fea024c049043e1842024c0010db60d941a9835b0dae01242f281b11f261844305827b045216d412c81c7800231cc6378c8d19120994333824b156506c62f286608277080c63940498db61b5c43c8009009204ec30882290dae1b542888365191a0d6c139851709a20c5439981b1039649cc1998339038d072e0e581e11676192c59f41e18ca2193c62141cb98362cac3268c18838f1b5c1fd81c704ca0f7c68d41c7966624ac580948115ed)) (q (ReplayFast.packedGroup 6 0x4982505ca3f032e30fa4fec8db147e064c4b348db91be249c3c888db13fa232c23949fd94e6249c3c88c0a91b7249c3c888da8e9b0ebc3a648c9919209c24d8c0910049265e31c86350565237e62288df15c60a4462048df94fe237c493837b256248744d8930714162a4c54a8997031e28f414b89fc952b0e8c1bd930720a64bb411d92b1243a1b242b2934727ee52bc05281531b5a194c04a803b152a129446c8e3a95272b8414b8a9a94170e8c82992ed04760dec90e92b102ce4284938928b129e236435180d302ae167c6478a9293d3417415549b194fe237c4938a690f32282c54c818f13d20a244d84ae1988641945ce4a9994d20ce498a90a10afe236435180631b86223c0af4927924e2f3a52bcae114ae0a4454c4ae1852e0a2c5704ac5834227aa4cbc9e9052e265a534cac514d20a5c59d4ac585120a0c54c4a0b94160a2451e4abb875e08ec1c38a850c6222ac2ef86531d424092318c11301a618c2557c5390ae611bc44c4a9d809e04f254ad27728ad2a4e82e949c95130fb4252453586ee14d4314939325cd2a1e1a5939e94ff30fc0d089eb032e29fc51f48d991b22dc253fc8df150e29fc5198472950f30fc0d48bce950b0e1c9414a7f987e06844f58c0b14e529f6049907a94ef196c1554a73967a09fc57148b1811622c246cc6871859154e2a988d89467151c83d910b23ea023406986531155262e1d2924e8cb716342c9865b26bd253e06f80912a15237e46f8966927b1b6485e4101973e040451f4927853231023d5c53d0f552396810903291bf06944b388df11c9239e1d1837b0476465482948e5833627aa471c629088d1b9e29686870dcd0d16325855b086a11ac3a387a7068a312a46fc8df11c3064c51f479d8852127a3b0c6290a621c54968879d0f42204c4078761256d22862da88a091bf236c3c88bce91bb177ca1f41dd853e077246dc8db187d16b605385ac8d9f2a7436748db834e259a2a7c54f183523662a78a3290070e8c40148d791ae2abc1458a6891af09fc1418a5687a70ecc36a816906fe0f4c395934323a646748ea48d3875e1ecc0c481130bbd2346988875f20d1233e07592ef00fa194a466c3a1065a493a3b7c3890edd232605f88c891974c440699069267622ac04686529193016c09c41d383a2074c43147cd84761f32463c72f254d231623e945c918717bc84784111183016487046618482198245ac32721fd22b639c8a0c84370e942b488b504350636885808d0126194c456412d8ad204b40c6449d88ae127245fc12120d2024e0468093004922f62db85b510ad22ee0bd834b265d22e603e815b276e00bc01248b7a0f61d7c8fa48b58ebe062237ac54f0de922ce241812701b23d3a458c653115122b69db818491570ebc2ef8184802715ac00945bf86fa0e943cb449d8716152423085f7007e12741fb85bf10ad22a61d2820923e9229e8be906926221d7c90048a58e5e4592451c53b0e5e15da450d3e30c15227e394930e839314e40e4489d8ac245a244dc4d9004a0fb425048998012147a261c7b90985225e998811d22d211ec44ac4d3112717bc17047ab870e1d44045901101221eaa448c03500a601ca157c2af001e0fca447c53d070e1d443af9010911b0a8419592f48e8f192c3a34443a162110a445c2e51f0122263148caa910f1cb42bb48858ad20bb2441c37921f922064a788810e3f1c9438f8c5a9103253c43dc87b17c521fea0991e8849b0934410487b8e2e2f92319c633056521e65b98c310d0e313a07ac037290603d21f7c45507dd21de1c592be80270e9c1bf8545002521ce25884ad1e3d21c6296831910df0a7c96948419e3e3c8c2568f20856b00bc02691090afe4f82010c2b5279a06fa009c01300411c2e009870a8ebf004c3af476580261d923cac0130f291eae00987aa8f03004c3c0476f80261dba3cbc0130f2d1e46009879084bb004c12e40058026001235fc0130d7d1a9e00986a68d27004c349483f80264dc2346c0130d1920ce00988408cc3004c33046538026194a322c0130c89185600986148c0b004c30245fd802617f22efc0130bbd176e00985da8b5b004c2d644fb802613ea3ebc013193504b6009812c89b3004c26c44278026109a076c01301d915fe009857e87fb004c1fe44a780261f5a1e1c01307850ca6009832881fb004c07e42b380260aca012c0130049093e12781d4841314140c441b38412083c6ee41af8a1a129a009c1af002620ca0d7c83f113a20cc1bd81af03660964437845d28a921be0d981af236220ca436c527253e4b32434c381241920b61d8882c8b370ebc2cd4865838a4d2a431d23f007a1292430c4a929ed1e6e2a286f6860708cc019822c85fb0c0c17e836883f706bc012824107be1e6c0fd46318c62062242fc6e91ab521762c98640879f085c1e7405f80be475a42dc5c7079d140e29884350a052166040844f2199215e1c5945290ab0cbc3644853859a363a413c011001a04e2412c5671049004e0098826849f000412746fd8ad61bf2428c31b29012096091949085d300c4174474d904a1d32427c37b28b5163e29b858e909b1c74a28431d870a0c722afc5b72285060e2af81828bbb0d5c2ee40b380b202ca425c42523b121260008c6e908f000468443118e420c42420c6d5278117f691885fc90730dfc76b482fa6e6) (ReplayFast.packedGroup 6 0x8fc36649158ec20a2449547eb8d6625022cac7e9225a1cbc3f4832905521fac95392fd074216544ba47eb85521fa4397832906fe4a3c48d87eb0b2b165448a491b92e2421c492828112651bfe31485310dfe192c4ae4915921a256c4978837127d16562ca896712824b8c48748f38e2a25ca471d289203a0e623c2c6d312e614c44b68967121e25744b1891508f21572316c5312725111e22389588ab710d42aa9170888f254c4b584470ab625b46758c9f12ea067c47e87ab19c1156e4b5844719d648048be888f120d0dbe1b788e30f0a4b9a223c96b19d625b44a98959088e1c8c1b792e7101e1e84314853125a22572223c96d12b225cc14c891b0c5a4b044aa844704fe24a2223c74d129223cc21a855b0c9614cc89c844699d7254c0ca890e99d313a445388ac894714dc2514ce7869e090492e4cdd99ba1022388d093289a52b462045db8bb61c42670c9311002257266fc4d309ae1204893940e8c730e2431c85b70ded33763848cda8ffb1ff4a744cdb8bd6427c13a4c9f92a61c744ba48f5a10e25d22cac64d193d0d161a288f4879f08eca26905b20ba16541e78258995b25cc4a9872312d9306e60d835d195933660b383870b2d00862d880208ccb0de43324c4d989a27da390c9ef0e4227d20bfc68d02fd335e389947c99ab0a4456947c78ad60ecc9cc92008cc30c9c91445f79be24f8c2fb4217842e4aca259c24119810b6e1ae834f05b5119e3309354868f1b4c21a864b20aa4adc23384b3068e1f1a669d4e71701333635983fe99974cec899931099934a2450d454f8a9a153a663c39b0e8d0fa60d4891a80db0fa40368609086133162b692ca940f0dfc395928e8e371c6c52647178e2e281a523ca030c5e291a661c1e9046133061d490fc997f2de496b8ac2997b26044c2c62913091de62b6877927921c9c62b4cbb834e24c265cc56d14811c6e38d8a44989b1c6c4f748f1834223c237dc55106461bea4f8c62d13e1281e62b872118b51c5e38d871718a91c2e2a4870a9247475c26846218c4210f248ac6290c5a248a489c6290c5a281a475c8eb122a033c4894a13989a1342310c62106d128264ec89b30ca227ca2eaca090c96284a275c4eb0baa255a652c68509452abe3898aae91c714c447142b5856a4582281c6d10a05093e2e0824e85a332e455642c185a20b0225cc33709712a260738a88917f045c45f48838742220a3f3c4e10fcd1c96392936091231084448450b809a142a220d05304760e8c975837b19490ffe26e83fe82e311040b84b838e7a4d923f9c3af0fe5032609f80c88df3084c37c41e78836079a085c213021520ce1c588328bfb059c2fe4ac997064b5c5644ad186464a62556cad1162a0a445564ad1851209fc5684ad58c9a2efa21dcad51635091621d824499730a64142828f156517dea1e860c8073076401e80390bed32a63fc8ca925d532d62f284d0960719fc5814b9f86f61c02387c8bd0c151c363868b9f0e1d32ce6118b490ca2315a657cec304ca3a8a643cc8709ad239664a860c878b02c436b83a502d20dec1e2939f11c932b62de82de847f08fc9c6435f82aa054c0218b0a84f302c41af8278975f08ec1bd8bae8ddb1bb431a927a995318946a041f383e6183a653c4d902c132964108256993f192c4954c9b852e0a0c5a44c998b6a51a264ac4030bc6135a646c5070a0a134a645c5672795184e2c28612990f12043634c7d88f631bc62e8072847b08f40444c6f806a00c42504c5d809e014c1764c4da242134a625d09f24fa0c3a622c1b1094504ce8ad87f102652ebe83a8baf04b121ee1b4887b0cfe1352099d4830265310e1618368988308ec1bd92b520e930de2c0921e985f146443d4c2d82d642b260dd27904b53066844912f09ad0dae1b58c8497f336941058d9e93d30e8c1bd90930c1e27a482e905b23060f624f4c3a304765094849801913d12fbe004836890f7145ca4683688e4b2fbc393872518a91c7e38f887a97df2f743908be28ef32f9438d8bdc8a8315043bc4b338d3a2cca5f5c47b09a201748b44bd385320a141498a6c97a3179426b46938a8a1a4a5e7c6c1061d2f1629189e2961b2c3452549cf8a4e14a44e74895823a15a444a91528b3708ec2cd4baf807244225d5c3e70861165e36b823b0b2d2e7e35b86d7173a0aac9d88794973b16042c28583055643725c4c6352396215a5c3c299050a283a5bbc299050a2d22094c131025200925b8cb5917c61a1c5e44b65855616340fe4b3f8a0e334a59ec5810bc60fdc2184b3b85420c4a1cad46d28be10c2160c00105810e4e1ca839d07251dee3bd803108612cce1f594fe9657022c585c121161526c604589b096470484269805302b52c862b483af204a062409385de963f009458ec121255d27f60cb81a113fa29fc4c14b138ada445a549c0d315252c3651d8687142d2c2e08b8024960f292c3908a4496070f7c1b44b01804a1d9498d4afd83522bde0cb8a2495c3200450f4a998d0e258a41ec31b10792a5602c802493fb27f453fc56d181512e61c384b893fb444499e912491b7237c493872f14fd0aa646f88db264a249c2a492ff13fa428481882a914d34c3c92842a9924e27f446d927f254e29a2130c2a904c1282e92e807f10bb0da4162926110ae161442e48db91be249c39788db14152a4e2cf8a3da0ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c493856d0e6e1f5457b83270316249c56a8570864f0f2c459418b855a19944bb87ad06f20c9c2b5920122fa062c0529125125617f4346817706da20ba193c7dd0f5a19941bc892b05520ab44bb93530ada119c3988327034e1faa233d35306f224aca6c82a9055a25dc2eb93ef0daa4c4499d80d91156119c408c6c9034e090c71247dd8cca44923d6cb130ccb503457143118dba237c3328311116606844f0891f17490c4636e88df0622201c40888130f5a1f7426e81a113ce4a244de47dd8a9a15c2332c54d0cca20743d687dd03422692571c197055a4bb44b0827f14090f2e0d089f713b626fc32583ca91ff06844fb89db199a26fa34cc197135519960d088fe864f0e8c19386990cc9218e1ce89ea8d4f2b8c26e8ade8d3343fc39a454589521a9c0fe42a585424b3c15280d489670154a1a42a582da12ca0dac385014a4db41d7826f288206d415280330d320b72060c43108e615149c3879b08960302166c2cd10c524be05280a7125d2b563e8881325122b5257bc9272996067c1ce435d86ba428a56ac1a1137d259e121896692cb149c29189648ffb07d459d45538a9a154a3dfc4a927aa1a9e2f884d68a6316042c185308c7f4dec31f4135a1de04d2344c29705162bb2323c5470c8e1a9a04dc09b0f7d1806a7487fd0d1218022a7c5510a9d2b26851918a95830ebc9be81848fd712ac364824329b24002121c7eb12e907ae121827680e30144038406783d6019c0304a778c0e182415946cf875e05a436780a29427422c50982748d9f475413586570d9d2926413917c854b0d74152861504e528e60f68607046523261ae88c884df09bc9df9380946b321c2694a1384e2417482d85eb0bb927ce02e860481e311ec07848b3834227ca096c3af11664ca42ef943f025927662a68323279d2406140890092ef25dc21f922e92ef065c0ce8977145e48c44d5c1a1130525c64b886510c9e29224b8c9711471267e3af815e92ef067458949718c9a28d24b7d089142506664b78a4503322f724b7c72715ed25860ce8197142125665088199162d24be06a81608be70cac09186c3061e17cc26b419d835206744978afb281a2c5a497c19d197516362c694629233202465f8b62833b067449781a912321c4ca3f8b58923324bc48c819d035225645ac895f86f6256e9ce917d02260ecc2b593f124021b5c0b487c728420da45818a7692b3067449f819d16f624bc0ce901505122d844008b688d031a04155492f833a24ba4a1c581213524fe0d089ba9233067448c8a7f110524660ce81a704fe246249bc375158524d60d38934925f0a2413f8ac091f75084a8148f1a7ba3d9200ac015247237c2441c1a711e11816461920526bd06760ce860511060ecc82748ed93de0a044d4488383520674302856b07664e8c88747a391da0a0447d46058c0a067489283790ad60ecc36b8169240224ac8be93f10f8e525444181388c0b06742b583b329b64fc4302922e89cb13944a943598ca22b520cec19d03520684a0683588e3f1eb43d190190ae10e7626e89e286b315b41ac8881262627321acc9cd17ca03849a68505115e4c4c9188bb7070605ec2a8839d0e3e27f4a658cd306b11c7e070934d0a0a22bc9899231070605ec9778551176e24249988927299615c43e887d3102620249448ac916fd1bee35989be87971acc37d419d833a24bc1e5871315d231321e5c19d125e1c7c1c283ca8e3f067438f892e9267193c5e1492f834e25d447e892f12ba20044ac492fa02a0d12495c21b245d24961d2832729aa4cb210dc54723ea086c0be43cb879648ba0cec16f033a448a48fcccd13b11e3e3c78c28923730ac3278c58922b1cdc3ea4911805e45121e5c71307961de2486c52917892426a10911e91ff26ac944899e913714fc44d48f5a3121604833430d822a0c32443c34d01891f2e008800d027917ee2fd8c3e8f0b0034079474582be0b3c0ad470d8b02416c9c146ff80b6057a35ec61d07b11ade66d90a48d270a9c06b92b887a70f4c900462d8486418a2fdc4e717e909361268b7284d30da413483128a6318dc349452fa34e0c4a01cc38b0a924b6c01c44478da611e43e594a0878b070c07d4279866e403a126d4a3153d035606a80e5004908fe2a4903125aa4b649289324824f25ac2238959047e14c4093859504f2093438a896c849b08fc29881270b2a1e4413c824d12d909e699b895f12de250c21a839b11e61d1a093c7910b2a17ec99b93f712ea11243c681270d6e133ca218b210c2a0de403d862d08e1049e2b093f7024e11243c686bd0a5e0e9413c8617266e05a41e2462d80da0cfa1e2c37b078a1c322fdc7130e5a23fc4b889610a6a25da2cac561114514c6896853112b1156e314862d184114c6938823f11ea14c4389872f12ba10d4400855b27221d84486891f125e0e7c11d83a3253a1924a26455b92de17ec48845318ac21162297c931068b09fc490423f92b225b411f85950a5e14c44b98715049b09341a245318b2a08fc297897326a61e443b0871512121bfc1b989368a5f23d489689750aca14dc44343cf8e8a14ba11fc96d0b2a08fc46f89730da214c4314896311fa257423c81630ab5093629a895c847f49c49458037210e1e441be81670b2a25d44b68973122a0e8c3c2905304760f3ca26860f20b643bc07c824d1706) (ReplayFast.packedGroup 6 0x48020e7d1ad070a4e7a08dc2d10182046c0c280130ada4e94461838d076615ac36b917d02d20464089830103c2460c1b485150482136432983ed094a157ca1b922b035f00bca4d411b830a45f40c281af1186004c060856d02360c04a1d937b059a14fc1d9856b0dae05a49c59377107e17a40e780a2859b044c08c83b30ad61b5c0b4856d0d7e039c1f681e1094a145423e83c30c2a4f8c05186e9245600bc5d58474835f061400980c10ada06ba0f0c53f0a3e10e444d41afa3aa4d7c1d9856b22fa4e7408981af26ee492c15581ce835f4d7c35f86570caa039c1e18326830b004c0c281af21424cf456241af8026061449388bb034206a43568310831b06bc0c6847b0ad20474269889500b202b4a14843900fa2af491541af88f615a408e84d3075e434c44a8059014a06ba0c6c47b0ad2047426991690bde05a436a87f5086e0f0ca1494ff112a1144a0b834b0f3506169178013030a05ec8d680e3069a0d2c9d6818c830b068416683a5030a15b40f089be830b06840c241cf88721b540b49025273e020c8b5922a830b004c2b682cd074a073c0c28f650312029c052850d08ea06be26c9438830b061416683a5039e0c8c2b68013022606bc2ef90250a1a0e74a1c815302850e762b68474835f044c08c80c1157a0e942b680130956039c1f681af204a424423e93b30d42517401784750b02462c21841af801e06ba191c2cd0ada004c191839d1ec90c8e16683a50ada004c08983230bbe4094286814302a61d3a191ca8900250616171801302d203042b686d5030a0b341d2837f08ce4e2c1e386e924564dd48988113064619eca7c865286470e94007832326ed119e0c282cd06fe0e94009856d08ce3d940c480a7014a1434287889b0022026491586e92431119e06082cd13760a7c1d2856d01fe050c18a82ef13ed0c8e0898119035f143444d4185802614fc0608185059a0e941bf81890dee14341914185830a1b54171853f02d20b341d2837f0dee06bc32984670a1a51c494b902488cf14fc191c455093d06be29f800f01ce0fb40d79376830b15b41d78323030a0e7605380a509b20c9e9b3847486470ebc36a82e302d2046408982cd06fe4c1c54485df0ca609041b48b6528f5073e47689b482230c6408840138026073c2b6847322fa044c1d9856b27e213bc45386d702d2151c1c2938b0126147c83c92e52749073e0e78c15073a154419181cf064e4cf4233432783520c9a233cb372532194413f881d0d4e1c7a1cec1cf18750c9e588827f15990c8e0e78013070a0c8c56f8c0127223052191c1cf0026030461c8247870a0e720e7c013064e091c19181cf09c60aa20e7c19d09ba1544291886d039e2d32191c01308ce21dc99882a92666091c19384dd0aa2148c2b887d110264a241918b08848f119c19380130d5a0aa42728529035213742a885230ae221b43e8881325122f8c12383ff184d091e1d786ab048e2e9a294c4dd0aa2148c060857112321f4a272c01308ce03041ce44e3a67a06a4556446780260c9c23382a9267a0e141684467870a13742a8852307962b441448c2287972d241488ab4870b442c1c2811311ba194a1c2c3af1156062406986310a1a221a193c1a9064e4cf4356843a864f004c19381a905520e1426e854d01820e741e5886d17ce2bd41be930705162aaa1e5c0c1158e2db45b386f516f90e761d781690daa4c442a4864507164974120885c864f06a4193933d17c90c9e0d480130a9e311c0608327070b2bcc13f8b4e864f28cc4658b5d10da2f9a191cad117290c464d0827f1359004e009922e83231bec4fb4013921a068418884ef0026277c0c8854d07a627941ce89a510462782009c31109de218c277801311be153406089bb10da27d2009c01305990c464f182cd267a27ac16688ff074a15b40f042dd835226e2166c1a9139907861978142839f0c8c0c5d299258a3092096c4dd03c1031626e886c8183031429180c1245e04b40c59353034e065c485418b818248bc4e4812d818204b49a99124825b0304062856f0a42062c1c19011039e191c156897701b24ca44558925025a4f6415485fd0ad620420c5c5230a52069c47b40c1818a14a429082ad2062065c0608961033a0a244c040c1859a4bb40628521206206a4060856d03150b360628521206224320c5c915139d03160c580c5245e073ea6d9353055a25dca0f85fd0c8e04b42b580a7265a249c0d481a712aa252449d8ccd129506d6a6384e5129906460d081a9138d0356072806b02c1031615689770316065c2b680c5076203041c193130e72035499786cf240103061d8856d12f64cbc90086bf273a0644a44826f01821ce49d280a326f643947168033013503064bd9201273a15b40c8826f29121afc072917d07624cbc4f989270ad61b5c4358385036a52bc0e794e309c6270423993bb0a624f9406041cf870a25ec8be89f30ad61b5c435856d059a48fc0e793e5018218044e041b584de15ac1d881b50bed07d633b94b88323480435f8069066e24ba062c56d018a48c423940d583522892062c18b12f60ebc9978311115e0a84999819106564b3c08d850d014a459c8cb80d503ea099c062815923721fcc01982dc8623062c18894890526443a188c18b12f60ebc997856d064e0c44a70847486230c440d089f4864f062c4bd83af265e)) (q (ReplayFast.packedGroup 6 0x3ac0608110825b016c30740c18dba0df4060856d100504460d3801312a503ae0098344818b0c642c440138316066400980c502221a641d28799025a4bb4829823b0f8a0c5456080a5014e03ac4dd81990dba004c4fe88df01820644293837313b60ffc4df89e310860a7c17784d9102e03fc40481890dc614342828ca4825b03140cc80130316044434c879906f61b744fe88df033a03ac90e80c1136a26fc0968777108504b60c889bf03ba266a088c0c50332062c36e801313fa237c0609099150a40540cb83470f3206740d180c7025a4c140d68b25151630145c68bff0ca204420d6c1990182305461d8801166d068e458950a832f03140c581970332004c84c8a3b032e066429386dd002627f446f854d09ba15c43e8881301824c1418840c5831627340cc86dd002627f446f854d0a4e030484c80c515760b3426e8197035903160cc8013202a426436e89fd11be06d40f0819d034603145dd8801176107860cc86dd002627f446f9099202a06d40cb8a1d15c225620dac197018228a45e680c5033906b6062857106421f444098a1883170bc40da89f50316069c4b9418b8aa206640099099202a27f4a6682a903c206b41ce84dd0ae21f4416e881303162d2a16ec1990aa215c44ec8b3105ba2ca21cec0c1033215a460b41e18332004c4fe82a9202a4264a668bdf03c22f2c1a389d9163106d60d381b5073a448c0cc856d00261a643cc852504764bb4a4584728a4b27bc14489b4873b069c1ce896d14fe069c228c29112410d1653f81a71262069c1a243e980b201747b241b585e227340d3933b073a507c4a881b505522c841448928836b069c1ce8951036a0a441f441b58956507c1c5933b262241a436a81a7202a251c29281b512520ebc11d850f185a26c42ef88ab265a23220dac4ab033206d44ec439d833215b46058012868f066455d801285e303044fb81a7018248bc178897483e71cf40f942a793de192c4ed41f382d20ea411d837b20ea0da404a808f054e177c0f9802486471acc50d4321957608ec1c38167260a2854070832b2452000466042dd8fa21f4c40987a5068d06b60cc8013018233120d1cb19018a2c42075c9f701830b740cc80c10dae0c841d981a3033a4e9c0d692010bbe03ac8884321835a2bf216ec1a90332068c0d682dd14fe004c49a42dd83420b72062c54d03320312186c28f0532280a180c34f23c90bc60cc90150025068e19081a3035a229c57e426987621b5c3608269191507be198830d1362047c0f741a3834e0bc41808a7f035a068a180c30106e60bc415681ad064206a41c3817b033227f4493854d0a4e532c5b88322864306b48884301835a06a45f142f1835206b40cc801312a506b622883a70dae0c044fe83210ad606b445a92ed274e505452485de835b0c044fe81ad08a20c841bd81690b2e15ac1d3917d27e2414c1788abb127d0c861808451064215b49768c0b13910c860d6839c86030c040cc8013018206b42b688830a4611ca180c1ad034e066400980c1032e24120d6c451074e1b5c15681ad02d215ac39d917d24024fc4298837b13fa414c2cb88e713e60c0405f82f126be177c5ce83210f322aec32a93e50aa618f45d745538ada025483a938708e914c60d381ad0a62148c91745318332004c89141ad88a2281c0cc85311626004c4fe8553032e534c4d5909929ca15c43e98809035a28ea298c531202a1a62298c1990ada004c88b4523a402151c45b917c88cf08ec38844518e76069c2288a7f2246119c0ce82ad12be1142233c4671262119c1448cb888cf114434c90a1074e06644fe88df0a9a119c0cb94e5147621b48278a1688a3066400985230ad606742ea85310b7e0aa44b294d90a9a18fc1b984508c7f066400989728bab066400981a10ba9148e0cc801312060664009856d1482065c48041998ada066431f8522861f179c187463f8c7e1c4c1bf8199078e0e940cb871a8c7f066438b45fd832227aa2fbc28905220a5c52841998e2615b42fb872503324ff40d085fc833317dc0cc45fd93de1c9c4e645f78e2617dc574873b03421c822fbc73b032e2c1a0eec31903b905e68a7927502f117a636986d118b517563d188ee8a9f153c5f241878ca6061a0d1c1a311f9114654c83228347068c4a9439792e21144507435986b224ca1c9c39316360e5c5c2459b823a056a2b7c70309a915a661e8c0310022ce2088c29f022106360c6889a854b0cac1524015840200521b7c72306dd157e296886e8a9f12ac669443b956e10ea29fc569112d09be13792f68a630df44954529a9924e6a275c4eb0d61148e3bc940484370df410d450f82d2166a272c96115f1030e061868089c71b5437643d38ef603e2014c5ef1679008601480208027065c00983d31409119e0cb8a4a88a325c42ea43d380260a440cb8a44873b065c50b438da4ea48e40b04327933e0582191d29f0dc50c465268cc9147d0b360cb8a2083c3065c51341cf824640b20d7c331198506b69668a4a822b0454349418d82da07820c2c1ad1455046e07d816b228d010e22a8042802748bc0c2811b22fa044c2b583b327e248049ce83d3267a004c0e786d702d203042b689f303c214540c686bf228a48ac47a935f202618fa0c6c47d01ce0fb4252945d157a06bc9d9411b802606142b583b3039e03042b6811b031a) (ReplayFast.packedGroup 6 0x6bc84c826199aa2f72128c0eb235a42640718197018212ac1c287b30f121afc23891610c0a00ec5d584a5118a4c720d7c0c1035e06540f78abb022b0a6408a41ef853229120d7c0eb021a065c0d780c117924b3440381ef144a2aec1c28ad3176a4e445e041ef8eaa0e645c041af97c606b614c8c54821b03ac06087af021a06bc0d681ef032a29145268a3b259a201c409884d146d06be1d487af0a7a4b54071817b235a1ccc1a785770a1a12848a885c30d424174a2641ad83de043407587af018212ac1288a45149641a40d68039035e09820d6c7af148a06b4130c29513fd09460ca81ef821a03ac5ee8be519aa1ebc5129015176a189c5e041af818212ac5ea833103de024c03192cf297a09840d741ef81822f541c586d5075214f4255816719ce497411f893d010212142b9851e835b0ea4a43916703dd04561478aec821b043407587af022a06460ca8a44822b0a64086c0eb018212ac5ee810d01c6045484c817b235a094c569834d069e06b41468a82821b03ac3d78a2517ba043466a901503222ec42ad8bba821b03ac0cb87af021a03ac0cb8be2835b0ea40f48331071e1ae4185900f02c2024c8df82b504f503ae00980eb16e5061e343852d030d03ae07580c1035a0df4983823905160c420dbc1f10e62094498840eb80260bbc06081ad06fa4c1c1d190a102ce08ec80a894f1576414c9538c4103e20c543898369053a030c18c92ad01d6119c43c83730caa1c148f7851f0a421b8c4068775056e06dc12c86cd173a00648779424863308ec3988a93262103ae95680ea8623004c54f42efa60a06b211cc01315cd06b600981ad04710b166f193af1d39091e39c818a8473004c06081f91576091c62741138026290a060c0c102264c5457d8113262a03041448b7483c3065450b4187a7da1b8a089c0131686030408981e1074a061a0f0c23903c21b744408285058908e6089920122fa08e491892ef119e242211cc01301822dca0f0c01301820bba089c0c1047207e408981e100260cd403d87131486004c5d088e318a10bbe9e1811284734c140fcc01329690786060819d03320e9c0c3d04f0227004c5b940c18226061c11c80c105de038c59b411383f2061c11c80c10f5e12ac08981e1259a201c5a793eb16110bc6391871918ad061e06082390f22061c16842ef8a7a159487b8a872021061e25580c103f208e408987910f5e159436e82ad0afe426454280170232061c02c828509561b243518b710a9e3d0c7f784af1ffd08e6009823916850b7600982dd17450b1600982c517b508e600981f90dba079400981f906e61b7436880c1055a4e7450682cd0e26148c1be90a10d4621e4177895b15b2190c3708d87100e08e494342ef85122e920fcc0c103f21e441778b77162d0bbe14281f901821e441448bdc822745f408983b324021b5c29e856502ce4e7c9bb91ad010a147c972865b09090b765c98801171d0b16162827f159d0b16009901505890b360098ce8858b2ecc4008bbc83f3004c06082ad0956283487581f103f2079439b838b262218c459680b118164c1436481a704a229f408c83e91e823fac2578ffc84a341a41c5854902ce282a0fcc013114e313a0f0c7130b3907761488a04818307745c380c083bb065406041ad8dba22b20d4c0131685069e009868e818306a450881a9034e06b45a481dd0182421c5a78373156a18ac8138b2e83bb03045a49015210e2d3c5938761165d06b658b81a983520a2452241a9834e06a406081ad036b0a2413f8aec835b428480a82891866421c2968c0d18ae0f9461141a98352426416841a981820b445e48bdd032314b423c90150da22ed43148190833b004c52c410d832a292a060c0c1021a065450841978e52065a086c0c1032a0a1c52240c1821a0444060819d202a31541488af0821b030480a801318920a4457340c1822203040d381a9169a030408881a70352292c0608111034e06a4850837d035a49ac08681b525c62e444148b96836b19343288c24821b30d40868b9a835b030408881a703521c4c6078801184d06a6945927121420ab439792e900164c0422f80af266a49fc03d81f902ae06a46b58a6e835306a414189fe835335ac548883714f5069e0098b4300260a2462441a3802630c20d0c52b0ab906660098bd6832315745e0411197ba0a2458b40c1822206440cc8c5b01820676397930e83330df4955819c83232f8c0888191202a10ea0c8c013113e2f5a088c1910222067462d411182221c4c0c882ad015e4b64834825106fa1b540b3931124d64c941628369074e117c850927f266a01ec0fc81571ad62aa20c8cbe303220444389818b055a2f0c0cbd06925aa4c9496c85bd0a92059c2b1933523961a94419867910b2116a0c5c0131419044608881970332062a0ced08701d5062e85080af0aaa06745278b511826316461e80b102ca246c0c5419da10e11ca0ccc0af08e61cbc988807b02ae371a0cbcbe303234b54057855508e64b045148b1b179a2ee45f080b102ca0d640c5c4790a5610d41eb8cd124ad0446088818b055a064461580130c8642848438ad90d4621e474493a11dc5064685082ad032220e406041918e5608fa0c5c2d10223004c088818b183e421c615418ba55a30a2088cb0f05122efa075c013189d030662880138352068400991250316))) (q (q (ReplayFast.packedGroup 6 0x15ac28883a506fa059c1e082bd059e0e2c0f24467874a0df41e0879128020792002c3a5282a00140c44461a9c60c4200dc08b074a006c8fa445b874a0df40b3845b282a062405f800506d214248fa445b874a0df42828511185a47d2229d015221910ee0cf8190885b01240708cb705511016216803507e90ffe0a6839c843b087403843fd883641cc3c3438b90ae0e2c30d906887ef0eb430a92dc87d30ea436187fc87cb1e441264013802617ea1eec0131659049e009812683cb004c0f243cf802621e21d8c01309d10e76009878a8733004c48e438f80262ac21c2c01312590dd60098b4486df004c6044359802613ca1a3c01309ed0d1600984f08643004c582431f80262cd218cc013157d0c3600989688617004c4b5430180262b2a179c01315c90bc60098adc85df004c5a042dd8026312215bc013168d0ad60098aea8557184c82f42a3a9a21f62128c25104b50a7627a8987033e28a2146c9f50e4627ba130c013034a049a129c60908e1094685d85b5045d093629e9031020d091e447917c847f1b6436d82b283e30ec492d41e18696490a0dcc3cf0dcd06be00989ed033e2f5a0d6c55508f2137c1fd84ba8343004c16e8b04833b05643cc8197802644f20c8c01313d905660308049066e12e407082a905464bbc542808b13622c2c031815882f71c0c1228794822b292c5178a3727222812083c06101fb045413040c58316031407e873900920aa49888151117a041c0bd40fd83161ce406292d501fa065c0c89324832f03f498880d3018a22f4834806100920aa486f819710ae1cdc387905f09de159c2f285e707ba432445f90f10125065e96a80c5032203f698880d325aa0184834838b0a9201241548197264a4cd48e580fd276a024c11f41978e6e0124154931101a64b5406288bd20d215242b38197033a054c64a847310ae114c27d419d80920aa40af88bf08e5065e2b3816723961a943ca8679276a0204049843c81d7151c0498025060205f2062c24708ea0124154931101a64b540309069018a055c0cb8405012621dc99881f8818b41a498880d32676018401c804905522c0403e9331034201bc062819d01d63a6a0d0d06926764c440698b0101024b542a486d502ce057c2668197893a10c20c8d3350e1d060e22b922c82f71c3c82f8bd0820f01bc47240eb80262b3c0dc8b56818b004c126406780262fd2030c067129e0124154933d070e018411d83a3260e4c149538c4101162c2c23383a3185e03ac82d905d018a0ff441d40c582ce07c439880c506d103ae2b3856e818b1c2c51e931080c3019c4a7901500920aa499e8c0b0afe0484957847100920aa40908019002e4ed42028065160202bc03040c1950a0e1c808817716562cfa030d1c900c1019e1c380490552059c06085610a7a15fc0bd9015150a404409081070476019c02c804d294a135c269851709020bcc9308cd9146a00a42384067820e08ec06080490552158429e85770e2615fc5429015070e0314033800900920aa4090801902ce1ccc81480eb10f5019e0908019002e15842bb93b5080a2c0439986c100ce0cea086c1951619041e1c380c102f6031429e8049055215842bb857f202a1ccc4ad8471015e01945bb86a316e2370a075c6c1276a11c2062c049055203042bf83870a7a2a1480a817b0ea215842308b890daa005c02482a902ce11c421e93b5080a01940148431117a20fa060c01309d2004c02482a909de52d2024c04901824bb40628049262a0b32062c01300924c54a5a4049818a012480a8ac305222dd2024c0c101d6041c0c190870f2203140868a1700922de45bd8ac306ea2dac8138b74821b0304075810706fa0e8c94580d301be421c9389307214212ac0b3823b260a414c95381570e26167c4f48ac920ba416c90a82ab07ee10c45f74107821a03041c28106821b0314075853d021a06440d087332642065a0d0c0eb01820434062874d032f0a745ac4191818a03ac086819704a61c4c0c88b5b16a62d549c88ab883232de45b18b7516d610d41b7410d81d603043d58107818a07845ac40c78aca234a062c0c1018a1c4c18f80c501d6043406387130b3a061c08381ad0e3a0642083d2d90c4a4b542ce8b810a9e28945f28bc9020e1564369847903422eb426f84bd0f6a1e7c222930f1769068696a8bc925b218942378bc103422ed2063c0eb018a1c4c08680c1018e061a0d6c1951499061e0c382f117ba1c545f2418798aa316c38e8be2821b0314389825301d5031e1d4853d02ce0e2c96a932525b216f4352893d04764c3c67340c581d60304086879106fa4284983928b210e031c0c181af018a09440c381ad23c6286c2af8a3a835b043485080c106fa03ac98381af0f22421c0c180c52516031c1288187073e0a3414581ac830f0dcc53d8187152d0a36060837d260e414c18a8589174a0a5c53d4251975230ec4388aa8818b292c5538ba7018a316a0d7d305021906b65768adf259a201c40992b715b5060e850872f25d2002c9538a68821b03ac0d781830dba1ccc086859d03dd04360d781830dba1ccc08680eb17022f949448817103a20243ab92cd17924d141cc8a24830703ac0c181ad01821d340f7c19503dd060e0d7810d01d603045f18b8117ca1d349448a25103a041c3ab8182835f06bc84c8251051a0a760ca830c851b) (ReplayFast.packedGroup 6 0x67c4ab824d13a105060a0812687e7392c72184af1c990086246802083d710f430e81ea87af197c2e184a7092610dc1f943cf833a08e21bbc37b28de484c2da845c833b0674188829705b90d8ea06819686031c0c341861482e30de43304125833627d2086c10d02e22c34092818f137504960868171161a2dd45bc83cf210e2dec092806115860d8c315902716d504960868171161a064c49c410d96e204340928301127105c60928939000a04b60cd89ba824b0f3c2b28b6f16f204b41d786ad03122dac46c80ff07ca155423c89bb02e22d8c092849882e30ddc0b1852d0da210d4281917108861d4c0b8412588de2dd45af81250c92192c2248b7a825b0f3c5b78b7915f6127499e93f711b203fc1eb8b6308de2dd45af812d16d50f5e24e80051376058c5bc933d11b22dac5b7847916f214b436884350aaa1f243a183d708e5127624c8107137512660cf8b7088e72dd462a868718650a1614281988037006c0d4446785d63a4a142c28503510e2698981ae810f021c1b4425d964626c2061c389047619ec061833b2086138c12e442d865610b2230c24126720224138905b20ba1af222ecf6f07a1116e5648a1287fb315c8328ba487e308d4963822a87bb43d482d90df03b208b21c2c385154d036e4f880da8733293438a8a4a872b1aa44fa438f8b0a34821c5c2710c5a09d21c2ca970d0e29d21b1c373126d0d461a8836314be2a3a1b1c62b0c5229521a8cc0d14b618bc55143218642083c10a8f6a86433ec41088f5686370ea42974319a5de041a15ac6d505690c360cd89d4860306945b842fd8f2615da179c5cd0ba2174c7c340eb81d6066c18542f189160ff2062c0c5035d0bbe31b8632857b0e0412d8c1b04ad0ae63918c0e856f36f46d982071b610ad636b81870011099e4398fa884870eb42ed421d895a12bc79d421b8a7618e2105cb2f0c962d3a104ca450e46292a0fed2c307e2197c3cd41e585fa4b820e6c3df10d106b606387b300d224ba0d3c47b090603e20d0c425081905de326878e825b193c092412b889245ec3c64125835a1ee43d84105a7aa1bfc0fe40f3934e063c50140eb822600140c840db934618ac4eb40d9922628043158a308193291c51640b3934e27c44e940a7992e0d8c0b6816b0166029c67b8025009a01543fc862506a2059c9ba8259038203cc63480b3014e33dc0b5816702da00949ba805700b201543fc862506c60d4412c83a304e6414c38082250ff218941a881670a2614640b4910d25d246dc5ec905d20b2136c46f82430cde35fa053c35107460f043fc862501660d8c0b583510746036c65492eb04b2025428590d70afa167c02a80570192073416590e5014e31a448b40c9a5d602543fc862506c60d4412c816b02ce1464a2f80f301b219a463280c911d5036e0b681690156059c9ba8c9681b3328c06c800d0af902ce0b480db254202cc0758339020902ce075833901b61844197816b02da02cc02b84a9004a328424c803b10e902ce0758339066a036c30880b3193a4d24a2f8ca2820b059c0b4899b031e27fa075c3a306a20f0206dc35107460f043fc862502d605b41b1835102ce33dc012805901b609648a28c9681b70ce419a816b02da1d941ca40d9994651b4053cc83041631c2048c36100020b5a01cc31b053e1a1c15c401b85120bca002c00504360822002c3a506fa0f1c00d83a5000a0aa4024812526e64ddc3c8856b034e03aa00dc01b000a1e448be8039056e09fc15a40398f220aa4024800500362ba43898091024a00e4190827f060102461c2827f073100e601c82a9020a0e940c4854b00361e443598851251220643a0903701224d4c13f8318812309fc1784039855204141d281890a9645f40028791056e1acc428928909ca20649a98741206e0c7a00dc3a506fa0f041548049202a049c0028125074a1e441be8039003645f4478947d034e1b2438981a1020a376200dc37d074a049401c800501221d7c00d4091824a00143c8920115d2069c15e4005824a0e941be800520a608ec01c80910116116c45589b10bbe04b2002c125055201241d2879106fa262c01c81e5000a00dc9f78d8d043a08a41118f6522fa22ac05285ad014e447c0d386c908b64f8421f842b23a6104c06c8529061503667c78ffd1ed23fdc7e285d90cd61dca01cc17d02ee14149f84005824a0aa402481e5006e00e49a980d911564dcc0024039855201244c58125067e079401b87910256036c39d8ccb007203e40d386c91eca007422d8267045e20147128dd9095e38620f2c125055201248fa88a90a8e20ba095c125055201243c8803701b644cc8be81a70d9204aa06dc125055201241d2837d01b61e5c45581e5027104ae1e786a31c7504963c88209202a049409582ef05e709fc179412b8f22082480a812505220a241c74125841240540928f65074a0624282907900fa22a401b82a900921e441be85ad0bbe51e49f7845b01b2099c8a784610a520c341488398824b04ac0928a7d04131e44239417782ee05f485c8208857b1e44075c73101620f7498888d1267611cc05c80eb265a1b2477441e59b1a141483c875f074a0df41e0805b0c1e15ac1d28791067e12cc138861f03ca196401c85ec800b00142b5850520f21d7c05c802500b6194c89982bd0c1e119c22e944a857b194c8998791000a)) (q (ReplayFast.packedGroup 6 0x42fc17d9493093d0c662e8834724161002133c0af015a01549fb41a383460f6c1b74261876a099c126826084cf06544be41b1908206c47cf84b71f5d06c6257826682cb38940b1c1451bb1002e0d8800a82af0014095c1930225038629e8049250a0aa2067c2b10219026e0ab815501c209749fb928b06320e24070825d032e0194035833502ae4a2c197839f08de08dc21780cf08920ca43c6812b28461a8ca1d937b254e18f40eb809f02c63a3c04d838482c719cc3388e84819f10bc2128157046e11bc19a928b02aa4fdc197831510aa033c0b18165031e27ac4f189bf13ee27544ed852b086a111a0b1c983149a28fc5178a3b146e058c3698557043a14cc23c84350cda45c2067c237053e0ef44c18a4d143628fc51d86b3019e3c4a1dec18f13d626fc2c489f6873f0e2412e833501c205549fb832f027e1c4c39688db052e0c548418a7513fe162453d438981c209740cb8157251605549fb859508de13a41b8c71306930c6414b8a9113362a9c29a8a8c863313dc5224237a50210ac286920283630e2425a8ffe832f0974070861109ea13ec27e80670b2a0cd40ab815503621a8c27f928b27ee0a7c18c823713ee065c61d80cf1e190a7e4dd818f142d08de0aa84ff0b2a17a419a815703621a8c94593f7065e0c641b98715046e260c4f189bf0d5205941cf92cd053e40142508807077a0efc1a48c2e8633292c0c789f4836314dc811847b0362227211bc595066a0cbc0aa81570e2a002418c86a3046e2e6406786871e1908de0ab81550e2a002418c837102c613fc2ca85e9066a0cbc18a839b053e519c2508507250a0ef41df8c2f046e1e0c40f9461182912860aa856109be134a18cc5610a6e0c6462e847b0fae128227ec4fb02aa038412e84f509fe16542b0833502ae4a2c1978315027e420c53a899b14f62a9c38a829f09fa519c93e9169152d13fe22492fb1096141c0f144fd8ac20bb40f184fd152d13ee12e80e109ea16542b08611066a055c945832f02aa0c545ba89ef174a315414f84fb24fa0bb40f18c3309fb141ca338713250913ee94589ef15420cd45ba85950ac20cbc8b484d70d4611cc61984a9019e20d227ac25d02ae0384945815527ee061412e80e108e214e497d885523da18440aa821d01c209740ab928b02aa4fdc51f818f13d506160c284f509ef063c4f744f5830a019c0c7899a89e72cfc942416b82da05ac3b244f1a50a13b62838b3f24fa078a274c5610aee10949dc44e589ca25e2223c64b088d139e0cf837489cb06544c7439389ea0e4a271cf671ec20c7c7ae43d79f923fd418f8fe0863315841eb82ec84bb0c6427a825d06320e4a21dca1f033e25fa1c9c983033e28921c4c4af095a3d0a18cc24d01c10976070824d02aa03842b28189075e47cc8be825d275e11bc18c83bb033e0a4c4c8899d131220044c9431982aa03842b28189075e0c4618884090512298a188c409150109760aa80e10aca06241d7942123e50316195832f0189038612e80e103310976188819d071103860ab843b076a0c641c98049206248c449385070a0a03843b3825c89bf49f44224413882617fa1acc41306b10d1e209834687c3104c1f0434588260d12200c4130801019e2fc80668837106c033441989ce019a20bc41900cd105620b8066863f1054033421d843a0c7a24ed0a3093906b619b81ac89bb0014166445da69e11721c9c3b5020d0e461c8839281230d4c04844058b72101226dc4a729e9111e2ab8446899b08fc34f44c1847e20fa236c0190f090f5e29b8561113a11ec81185ef0942429400683d688d311b427f8468897f40540934467897e119c74c82e51d6d119e1738466897f3a4475744bd89da019a25cc8db124e4bfc46f445188f62fac8b48117031911164e5818f14450dd650e818f13850da60cf8195197a25f210ec21d1e6612dc7fb400b9fde3f5c79784d70962249c00588de86c708ec1bd83a306d10c7e7968fd109623f8a17ec04d296211bc9f042818c42147a13cc56105f903664b68127202a1142064c0d90191045608a818f13520a444f742399c8a394417389bf031e286a070c23906de12e419a836301d6038413c90ff06e909e614082dc81c30cd4985862f066a4bbc1c180e126a609fc96b880f209e43fc3d08355063e1114923827900cd12e61b181f901d6012446f92ef26621ab4484436386c606ba12ac2550c8110261498408896729bc1448aa088130a5c1418b14829305840a48126852b19344ee420b80ce182c20486008283056c0a04177996605dc1054287852a0a1c5328a6714d629c2253c53b01d508f628a8483047a009224ed08b231609c21fdc3fb00cd0e261458238832f30ec3438b7a8197032c12d401380260c2a0c0c60100cd03ae0cb849d07120604075449d832e445a1c4c2cd11f1065e0cb940d0711065e989819687b70f6c0334499898213f425f448d810a2a5222ed079020d05fe1c1817e888704bca0988851126527a0e4d485291d06e623d8618826304c4491406780ce110c5d6406797ee019c0dc8bfb0fd24a820dcc1b917fa019c38a92a10aca00144e8819b12ae22bc99e8b8b17e64a2440b8809111207245f441b980ce110c5d6908713a20ca45fd872d2542117456b8bf70c56066c4ab934525f22fc40dc8b5e88bb019c22192b11759110e03383b5034a) (ReplayFast.packedGroup 6 0x2bc238805f248a115405e405f80760264011833900f61cb4008805f00ee05649d580af0162117c06b8ea91db63b741328667072e063c4d940d780ee02649d5805f08be004419c823300de008c05781c50fda035c76a8ebd0cde1054763884b1d4e2d2206bc41708363aec760884b0cde32bc5a440bd9c92393420d8e4e815302a473f8e7b063e39ca054c0a91ce2105473c40a9882e106c7374099867201dc119806f060600ec03d872d01320e8c2eb9307069e09cc1ee8270813300ec0088099251603ca04cc01101e6017c19c8077046605440318303007601ec396837d0a7a4c540698a7d26fe0764309808988ce0a145d2407780be0ce401d821902be058402d803d00ee0df498a8061260e250c0ec4077867200ec02f821902be016c0088161017204f401e800100ee008c0e0912f050603ea03bc3390076017c10c815f00b600440b080b9027a00f4012800100f61cb463d80f307460904128804280bf00ec19c807b0e5e1cb43898011046a08b4034806f001201dc1d180230bae4c1c0f6924f069e0224364861328ee06341fa82c100be02a47408e87083639d202fd28d00be09fa044c03b00ee4c1c1a783390746493c2eb8023046a01bc03492a3045a01ec39783b5002204fc06b829f051602f40ae82c105ba244404c808106de022216ece531d0e39b40858e5e811302240c1827e85832c34239818f052226a213fcecd1dbe105476240bd82a203ec05e883b11be103c13f428b867201ec389806f00121cbc0c688df081e08bc0a8827f8016180c15881b0845f08bc0ae418d80460ce403d872d18f6094481140d78bae0ce403d806f0e5e1a8c06b909f0dc9035e19c807b0e5e175c351853700de063435085c301ae057440a813c81af1c4c004849701ad063619c807b0e5e175c351871300de002423e827f01af035c2388573031909fe983834f067201ec396815d027a43bc82e928c80ef0ce4a0e85810b1609fc0248339007601ec397801101e642341bd835700ed09fe19c941d0b161604116803b00f608d4037806925461cbc0088c19022e166494580f306f60f7c03bc07704b103ce14280f304fe2d22142c29105122ad2141c5610dca1144844823300de11c2130cc9b0965094607385370746158458e847b0a3e1364865808508c108be81194f30945082e1c2829708e5012602482a8815300bc0268911275e008c05441f5888a06541e741f1810210020e1c1f103ea20b20dac4e704c20dd20cec43b032a06720d6c241047602620cec18f138906660cc8417063e3f2a0cccff7082a3f12088c3370135010e16080fa8023004402180c396ee0442052c56502d24cbc08e9331284252541a5835706b6029419b80c301f6056c45c90f8818714dc23d82ed091a147a052d32f06b60d5c998811d0aca52949e3815f004a0ef40378085207a13b429f811a81472f4c18840438022010c04ac1b5079501b62fb806d15660a2c536406d84fe0a0c52d404380864fdc07f87e9267a237c1d2940d0f5e00443cc837b25620f041e383150e2601b42598297169101b6141828916ea29e42c88aa480870044021819d0509010e00d8011802200ee16e829105320662008c377008606b41d7932f014608ec24e80c700da15942378799124e070c03487b3014a06243d7816900224cac3b780952876450c21e863d0982096c29b875f00760ff42ba8e231c1637447188e3d09160eec3388bc6812b0ebc3b786d700da070c2b2816903e24d7c87a825123de18542ba851f0cf211f41fe8e231c2e12b471d4011818e00443d980a5075e4cbc3c487af0aca05a43648327012a14ec28780c30aed025639981871c3638fc2568e2680870ebc997837701461e64493823b093a031c2b281890f661ebc10586c9038601a4193847102a602540218c1c84170ebc99780a3018e0ddc0e180690aca06243d7932b045e4dec36583f10cfa19dc0a984a3041611c41f78c1c845f028c1d780c706ee070c03485650f661ebc9af90f5045e228460e847087fb11cc14c8b7086ef0ddc23c428f8d122974148828f15010dde1d7932f018e1ebc97e88df014608ec82992b108b6026c364837708e2025426f4377a0a6026c827846f06ed0f963869215288d0dde11d837b25620ddc22d870d08622eac9fd40a381fa1ab41f28789014611bc2058539018e1ebc27a92fb0d9213dc01a8ccf096a0ff4148829714c21acc52944f78d5a028c29c87af018e1e24237840b07ca13d497d86c909be1b2401d84f707fa13ee70c8e25063e383227bc291052e297227ac0c70d5a1ecc3d78069067249fc39686c9064f0c9c26fcda31b4212b46d640a38d5a028c1f2c92711b649fc52b40a3818e0f9404f80110f6602942b284710eca028c23c88a30c86369c0a4c68906a1028e3d980a5018e00442388765014600f426f814881470f9404f84710146137e19c80fc81471ecc05280c700221d9462f8da30f1212ac3d7856502d2403c51c822b09b2462c9328da1095a36b4364943b25ca028c21e85c4896b39dc73e831f1d0511e625a829908f2093416e44b597ba128614b8a8288f30a641498447833e26621e7c19f130106661e781988803113c21e43db8ee21f0a087c10f068d0efe237830a877b01f48828b2101590e7e0a78126871315843fa436f80a601cc84f815504590ca6037809a85f7)))) (q (q (q (ReplayFast.packedGroup 6 0x37540a280d88097012c931900b04c646ac7044021843e087410185b50b7208a410585bb1bc216dc705820106720cdc19880210c2607141fe40219c06383433a84ad11b6135c0a980211b99087e114820b0b72080c2db82110b1e129410f833102a64dec6ea8e0d05d62bfa10fc5b70b72087410185750b1e082c1148e030b6a381c2c28581043e38348df86cb05f61b14704832d22fa199c89f421f895a236a10ec18b041608a42dd85b90b6a16dc10cc6f11bc2382c7078e0704960862108c21f045237b2105c2290b7616d42db85a10402082c6f18e171c2a00b40d587630e92384424481ed07c5082e10f82290c120c7c108820b1bdd086633886df042f0eec57787b717bd08463ad82290b7616d410082110356387a108c2291bc9082e100860900960c7c32e92632016098c11491ab1c41080e304847483ef13143ac41f381e621920f6c43f04a5076638985751131074670a831f1c3d071639486f081b7160406d8017214906de936818083531584254886103c5021e043851e81434dcc41380a081b7160c1f5843c816702cc06d89a883472254a094131822604c499b836d11d1044e0898123065613b40af4113826206440c7811281a7141428380d28263151c2a1853d094e0db421684eb054206a409881a3036d04c628285070d82322c09884d4836f1cd44408fc683530e0c8f390cf29ad044e99b811281a7446c26840b7816e03ac0839118816f06a405b885725b2445c1d1872b01d642849828049262251cc0db80d314fa4ed423a40b781d6018489b80eb00c21f3405b41ad8922237a0c6c9f311821812009c30b00264fdc0c640138616004c06c88df0fd244b2009c01312b904ee09d88488027049c1df8012826b04dc9b983a50aca4dda009c555024e0fec09a8013031a05660c585392641004e0c6871312da049c00280130fd21cb44b988fd12ea0a44325892108d21e9c3a18809103632ac82a92c50c4a259c0f98930826b0fec9368159026a00144b6871308ea1fa439689750c963f5423491550f4e3f44404897311fa19bc6554135826a0fec9368ec682b30fec93680ff02b204d4763418d81b244b20acc18b0aaa25b43f4815912ea192c23487a90e8212ec23b818d11e63fb20c6c975024e14e42b287e912da05a4058905b20ba4cfc9539067056617844798fe90cde3f920acc4490f1a192435584690f72126208ac3a304760dec84983d1289a029ca56904904ae208410b40f38696469205bc12b024d026604c80b7096212dc76340b79d2e3a5204ccecf1db212bc74c408981122a841498bdc81130a6425040779c56106c7064045808a3af476384151da501160228ebb08363b22022c31f082e3afa005c011004601dc0058045013202dc04480d7813600bc9d440b78c2206147274099808a002c03b80230076026405b8d991c9a390404d842f2482391c72783ff1c9102de01d8077008a02640058023002202dc0b08c61066a11bc04f92b113d207dc0588db31b820e5c132818f13660a5c4c440b7807611bc011809b00ee035c04f40458076002c9db80770046004405794ad220a0e8c82792fd1882074402280b7013601ec2378713022902de0b080f302b6367421490c728d6367c6d584a504060e12022c00b276e00448828077004641040ac400b80ee008c0088045016e4414005930302b318440c28da48017004401d8077008a02dc011800b015e02ac87794ad0746020c82780fb0a6e4bec1f2400b802200ec03b8045016e441464b802301e6026c03d872d05d200c405790ef214e0e8c82990ff01f60f041c683530a6e10942b98dff0a3e1b2446d8497001503ce01d80111b4a11bc05794ad07464bf48278c410c8607446d38d9d04220d4205bc04500ee008c01d80b701e631846cc846f013e4ac406b833513d20982079c03b004601dc02280b701360ba403d872d0e5e11bc21285750ae6035c04f864300da0fcc66f84b881af008c05ed05304c102de0089303011318440c28dbc808b01dc0118019001a011404480fb066a43fc13040998032005c3b28d9908de1fc2044c0770046022425480531b324dd43078260811300ec29b92fb00ee008c00880990d92022405b804f1b7636e42568dc4816f0fcc3f8846f0c22061410e4099824237fa044c03b11be12e446d92fd00f60e8c04d88d71b3218ec3f84045808a01dc011803b002204fc026805700aa01640af8335298614dc97d80891b46367c6cd8da1095e02648038d9d040637fc54d40999b42369418c84168113015c00691450fe20dec05783d1035a416c0eb903e80ef008c01d801102ce42841be928b24e2038429e93150092034c030872f0416158403686a307460f0404d8153191e388c6e1887b26fe430c1358a7d08de115c6fa8e37008a18447058ce31c51008e01d802301324a2c938804901a6037c03e8b1e801706c4005860305620a7a02fd04f06f20d5416c82d701d20a8a011c05f00760ce403d872d18f6004403b80890442057c0b08c6300b602e401b9419027a0e8c01185d7249e094407d408980be00ec19c807b0e5a02641be928b262a037c0309307263208ac03781510556022204cc099031e27bc14882891352008c4da4099802229141488289140a008c50840778e5a0ce49388d991c8e01bc05b82ab0471017e19c801100ee08cc03780990046) (ReplayFast.packedGroup 6 0x2ca064cd6d0296339200ec03b024e1444284800106ca0d9c1ad86d50a2e072407b94650062186400e825f0f02064c0648cb083471b540598643191104361ca810c8323021c28f418b8076076c25f418180760e1c95d4179886206020b3d0f327a1055e1d0901b2439007e0d9801e82a730dc907413184fa0c24423403b826200ec185408d86fa42840464143a16e4f42098c19b0322055c894412b87322912089c0b10c8603241cb8d8481f332040a78c7481d705449f3408780b2429a03fc22b046600f498c40298d46432c0b3925d0c8611c403f8c2f0a3e0d84000802909a2108c201841d0b9208fa014c613005208fc363867d010d02ee89980f9034e02ec26a81cb010d02de5468aa90c4e2a4200dc01b0316006c070800506fa0f1c1d180af074201eca01873b016e1524379931110fa41a44518561261e0aa409b944b0d9201842058098816f006c96c8005031618ec31a9271210e076c4638153011601ec97e94030742099c45184710ac20aa409b8061867e1b2404c84250846537200dc0050e5e006c13180b700c20014397911680c31cbc2a4936f08b9006e39780eb000a04ac00d8061024e0184229408da0f648443e7808d017244cc012812100910396123920081a7120c0f140c5865e1cca049c09303a203140fc83a1028648741a692f48127034c389800901ca048c2b085750346073c6258cb705da078c01881310a2a120c08d81ed00c211740c184710226024c03194a502f206bc13f838500ce11ca0d7c4e31d6a033c1eb41a38246057c195832f020e1ebc1c941138c220cc401081f081a7034c23d81a325be52a40fc40d3824607cc0d780e1250a13cc0ad815f01a6044c36194c3214907ce09184f1035f52a40d741f183420c3c30541cf8662026a0d0c6110042417a072c475039e4c040d080e4839f07c40e780e5104a1cca072c47503e21c4c004812301ca1a8a0e7c475049a07c409186e90dd611c410181cf03fa07cc1059335081a078a0fec03503f9082e24181f3276600bc07d8cb70662035a0e7c12302b6073c3a286112326530c99a90a50301080e23a81f10ac214ec23886e90e52048c23d889d05da1a4434b86c3112649f484f82b302be10dc3f782f5071602c20f9c47503e21c4c004812301cb1d1407293c483e3062c96f81f3065607c435141f3a31e048c278413182624a14091832b1896135c35d85f3111a11c40f991fd0e6507ce17784da81cb048c2b0832b1896134c28c851509ae13c407285f3111a1d9c1699187054a0cac05881f3060a0bfc02883df07820b420f9d3f507aa0d5c3998623084d07c629d928483431584091832f1bfe45a40af85ef034103be02780ee838b0edc0e241bb8b5206ea0f6c72f0499076e98a806083a313740ed81d111f1076e0e8939d07610746002819103364cdc009832f273a0eac0a141af835e0b340fc41c587763eaa0e0c3a70995021e0438280836b0de4199901703820b646ad9294835714f41ad83530f024042044c0050111054e2e0825481e701a406340ef8a6e01cc63e88268187178404bc6110042182a03ec0b3031e032202bc369036a07d43148be2809703240c781930166038c0934027a02e1cca010c5bb0b6a16dc02b8021009616dc010805701de08847568eb10c1216dc2da80ef004211d4378822100ae3aac36f867118a9008602b80ef0c1211c421f80210b7616e42db85a1004e36cc100909f1b7606ac6db405781de182423a84710a7216ec2dc85b50b020b8403e80f3038a025c0a981d11bde499402b80ad018637940ed8e2082a7009c04bc6090b7216d40a9860908ea16d42db86f101de00842dd80971bee37d46f58df303e2377204bc60908ea16d42dc84710a72015c04b41c58c1203bc23a80210b7616e42da85b7038a07cc11081ec83e71bc47b88f7b1efa3d2c7bf81f18dbe0ac45bc83b929fa2f8a0f6c21908e9071607985b9004e380a079c6090b6e16e40e285b50b7603bc079802708e211d429c807d1c0e37b46f0926500ae382405680c303b7199c1258aec81e711c423a853901e608620e2c5810c120b840778471087e00842dd85b90b6a16dc2d08201063e06ac11080271f163dcc7a68f891f0a1b7c34541ab838a06aa013c221004d071618f84891bc641dc6fc4195872606540d2824d121d06ae0d58e22837b14e4133807d810a01f423141ab9c160c7c70b40ef83b6182401085bb0b7216d42db8581004e06ac30480ef08ea009ca808470835711d437881db04561034100915500f6061c0a98ed11dce3a7c7758eb90496199c1db829a82a711d4238853901e7013404bd321220a429c23140278c1211d401085bb045611c429c8027009a025c06180fd07464bec1e091552089030e304847508e214e401085b50b063264829821b183a023c0f891050e661bf4012409791f602bc06187990129009e01380c3268e025464c809706f644b4380800a804f00842da827503e603cc82d8707078203f2010c02700423e4c11485bb0b6a16dc2d082011b8636c46df802d03561d8c3a481ed07c612246dd404b9b7e36c4125818b1b8e1bc433893db042d009e0108f93045216e46db4021804216e410582291c0100862db85b50b7216ec1058211045216841008de11c16381c1258e03043e008402587690eba355c0de81bb1b9a009c15680f72266)) (q (ReplayFast.packedGroup 6 0x172437786430f8a1cca0ffc2d3244107b62c0827f0e2603d4028842501d6026c09f821303da0ac40d58bcf00b507b613f8713084a135c0a280f50f7e07fc36082a483bf198c20941bf8b02168403a842501a6026c0ae80f500a210bc0758fb71f423cb40f6820f1f06011c17281bf1d16077c2ec826323563f7a0dfc02d0ed21d746a281bf1fce09241568fe101f61a8c43b8ec8841f109413f871309ae051407a87bf03fe1b0402d41ed884a026c217820f1f41001e13f8713084a078c24084d7028a03d4028842f01d6026c00381ed1f6e3e8479685b3005a0a047c187bf0be207fc360820f00b50a06102804705ca0a0474581df0bb2098c8c28fde85031da43ae81bf1fce0ab43528fe083db09fc21284d700a203ac04d813f05460aac1588f951f3e3dcc01682070ba6079c7d3918720de44d47d181ed03963e9433182808563078c24084d70956449c10985a905e603147da8fd5056200b453c86f90cc63f5c8c38fd28563222c79542ab84fe1c4c21281e3090203d402880eb01360b8c0d58bcf054a16a47ca8f9f1e3e3dcc01682070ba6455c0f387691f4e1d7492a86a4854709fc389842501a61d940f184810a2e135c0a280f500a205ac075809b0f7e489c2f8830503fe1b0412091c1054a3e547cf8fa709120a8c51d42a58426016a003c27f0e261094069876503c6120428b84d701ea0144217816b01d6026c255813f1eb23d7c7b08f531e2a0a7c1a38f4d0f761efc91383050e960b8c36082412382001c7b18489054730546008c330c4e30ea075c145026611ec62e8c6f04f203ac03a4051828a014462e924080a307e414d803500a210ac162405180a210ac14d809b006a4ebc7594051880a0a6c01a805108564ebc7644051806a026c1518213053600d40a8842b2482060c04993af00a23a547888e60854710ac9d440c5818a0d1a14fd20707b60d1a14dc03500a6108403a4017801e005c03a42999f2e105c7ca4293823a0e4a145c06102da411a0dcc14503710a260a28097034232d2142c47b04f10a0e04b81a117a106e609981b88503111c54040e5841e0854271403b81ca00ea069c0d3007507b60f6803a837b06f401d405780ae00ea0edc1db007507660ec803a81e703cc01d40ef81de00ea0cac1950075070e0e1803a84ff13a401d4237846e00ea070c0e1007509f66ff803a83c7078c01d4279a40600ea13bc389007504d609a803a84d74bec01d40a5814a00ea117c22f0075099e452803a84cb09e401d42618fd200ea12fc59500750966940803a84ab4a1401d40c7818e00ea126c24d0075094e843803a84a31eac01d424b955e00ea123c459007508e6451803a845b227401d42218fb600ea10fd321007508763c6803a84371b9401d42198eda00ea10bc59d007508462c7803a8417408c01d4203a51600ea0fed3f7007507e6a88803a83e74d6c01d41f1a68e00ea0e8d3450075073e98a803a83974ba401d41c9a4de00ea0e3d271007506ee88e803a83674b7c01d41afa58200ea0d5c7af007506a68f9803a834743dc01d417d889200ea0a2c561007504ce29b803a8263158c01d41158aca00ea089c72f007503e6396803a81eb11bc01d40d18aee00ea064c575007502ee2b9803a816f14f401d408b8a7600ea030c5390075009e18b803a803b00ec28b86d70daa14241ad851106ce146c2bb8aaf003a009c9bf911d00c2044c0458193024d022e05b803a80c30d6c36d83650db21b5c138827720b60f62013c03b004e142400e901102fa00dc28883670a36145c2bb8aaf0daa1b5c04581ab00c202ec39e8c07022902ee01d86d70daa1444284931680c300ec28485110aee1b5436b87330076142428883670a36145c2bb81d9003a40440be8037011606ac05786d703b6009c557800106ca0d6c36a825901a218640648333119a44cc05d806111b5032601d85110a1215dc38980c90dae016a064c03b03b60dac0388130818b42a49e8401d8076007405bc5110a1215dc36a86d7004e03140058732812351743ce405b93fe02dc55040278076144428489450aed007601d851106ce146c28b85090aee2abc00e805b019200ec09380910a2214242bb835b0daa1b5c0134091812214441ad82e9031244aa064c03b0a220d9c28d85170a1215dc0ec805b08560074557812700021b5436b836101ea516407c82df280e217c064876b016503e6167849f283503d6199873280b700ec00e82ad0a360d9c28b85110a1215dc557812703b2000436d83650db21b5436b813318ce320407c8145059e31ac647805b190a29dc21480d1242a431c399849f261a03d412b81c680b700ec4248517034608041038c7300b60bdc0d490b8834700ec42485b10a220d9c28d851703b22abc0d18c730ba64f443f0875d0376092404f8c5e834700ec4248c810a220d9c28d851703b2016c17b82f92172324c2688675083a0f3463c401d8076146c1b385170a2214242bb8aaf024e00041b286d5003a04cc63381c901ee186412f819b034504ce0a58c80803b00ec28d83670a2e14442848577155e049c0ec800106ca10ac00e9407035e1dac12b803b0daa1b5c28d83670a2e14442848577155e0764603842f084a049c000836506b6521417e802f27a6167c88e813311b6064c51d839709c235ba099c4d109a6452409941af8daa190c06480b38336) (ReplayFast.packedGroup 6 0x9e428680d1094a1a6c0e7801700d201d439983930d7e0ecc9cf80a880eb065c074811102ba013c0b18285281a0db409e401781d20a140cb811102ba4ea4019801702e2503403a4017839e0e4c07484a50d3604cc13c850d01a21ccc0cb8111275200cc2c380170d3a06ac1d981bb26ee09bc1808272832f03a4142816102b60cdc30881b68303064c522410381b6064c19140cb816205dc6e0401d86a60072051c0a301960a3a06ec47b05120372080c103020105f61a2907107c100d60b08035275103b60c9819b17b226144be40dd81ea05ac0bc828501ba084423d8133028a011c21b8439089a113c076805908da2fac20383c3038e03d40bc909f036640540e4873306960d3c381827b05a103b6142821102f2427c85280ed0bde163411681cb205e00f44748443067a08c4078c25b051d0376108869508f604cc06e80e9166603c40a280f518fa0a240bc8167008e05ae6418c7f083631da0b3c43708720acc203802482c704cc06e881481e751ac860833501e5029e325864f136d0086057816306f60e8c053823b289a00840b3921328dd059e11d83a321fe484c5c140218bae029c1d18163047651342f08021047e0d8c8779053065a52cc33f821d20b9058e1bd80af20ea08eca5682570882310491a822507a2213c2f0861701f219620a6c013120d022648b8193033627fc044899a828f004c65640db8326293203bc061089607da017c02f221206048b04073833626fa029c13f0832051c029807701b63f8c039819881b7105c20d8fbd00e700d428e8073009e135c46f808b097101de70c84171c55014e0a38163028a014c64980771922036c030814c80a7051c09f8053112246640a58f0f08363c0a0b1d1ed0832237c49381cb04c2051c09f8077106215e40b140db828a051c64980771922059c099847b17d6147c06d82ae82cf051c03b90cf0296374a0a6c44b0a3e131c0b14147821e051c27d91a11b59051e09f8079045211c420c91b3028e013c26b88db11be249c133837f28b629ca0a3c13f00e6466401a8147063e3ea40a68f08828f3e6c0a3814d1e4e1664781414386862cec1a0411d88f60a22087c5e5012d042e1048a24808f07640684007808e001a062c4e5033e031203ac04f0f9601d2079cbed29a103ae0c7839681a7067414e864b03e903160c789fa8183000c1fc814500c203d406880230e2611ec637827d0436002405240238046024c0054047808e3eb418f8f98808f0fe420a82988047093401182930505008e023824d0046005c1c986ad266252940564023849a008c07983928047018c034800307f20934049802302a2034c60c80fb27560b42011c023008f09340cb8069008d02960a28b0b09920a2a035c1b308f611c4225824a800f001c7d0405197ba067c4f74023849a4f1c1c94003800601bc04980110045011e0218b21014a0b42011c023008709341c9402b80c211c2001c00300a2026ca52805300ca184402240079f2a106c7cf400380a2026c09f800300d600bc018800700563bec77c8efd2366106c77f402b895600ac73182f11ccd00ae3088e68800f026c001803102ba4f1c01781a300d6024c019805101d604fc00384a9099e46cc0218047018a0304015810b040a26344ca82e709163fda085cf8d0916278a015c02b091639fa062c1a3008e39cc060c21302160ed40cf84e4808f030410980c508363c0c0238eee818b3c2c779804785ce011a060cf0f1dea0b9c102804793f2063c4c640439cb2396c20d8e56800f01ac30880068057063c51d4007813600c49e3802f034601ac0c28e7a80070144255813f00ea1094217800302a2001c7db8fd11e0e122c01583590f7a41fc1f085b30b563d847ee8c6d1cf5001e09f84ab013601440a88007022e01d40b580eb00863ed478083470f7a1d7486d8f59042a12ac7da83470f761fdc69f8145018213447de85cf018a15ec2d080470b461ad48f581d71f720b9c1ef8381058631b41278f7703ca09b411e40c1868e1f0c3bf909d1eee174c06285a1008e168c0eb8fb9055a461c0e28324808704fc255809b00a205440038123023a01d42d380431e0a00ac0608f810ba608340878d1f1ebe4f443f087e320fe1df41f0848f1fae363c15681cf064a0ed41c9410f8b4e050a060c151027e12ac03a81230136014400380431e0a169c08e909d27aa4dac2e5858101823d7c109814321b5030604d91eb0182414c1c940438b4e0bc41a387c10fca494c77893d50b96085406240079f2a3e7c7d082f11df5000e0288075085e1094075809b027e05740039233021e010c0018e65077a3aca021c075084a078c28b850701a6135c04d815d02d61efc18281fb05fe010c0b9845c821f011c7db85af1fc1011e2d385a51f75000e25580031cc20ef4752400382ce3edc7e88f2d1fc2011c1728489068e043c3de800320fe0f820b3c5d3041a03147958167240d001e03a842f084a014404d84ab027e001c0ff817d1e9a3d7c7b08f53053e3c520bec05100ea001c0ff858104fe10940f1848109ae03d4075809b037e07b47ca8f9f005a3dcc10385d303ce3e9c8c38fa303be449ca3b81af02fa13bc126805683bf3dcc2e98f1f0b420b8c5e7915720b619747d287df03bd07fe21280d30eca078c28b827f09ae026c0ae80f5085e05ac07587bf244e1b0412082ff03fe))) (q (q (ReplayFast.packedGroup 6 0x3d48f6801f07460f041a793ff0022008c005802503d249048208044804b003c00a806500f603e400f83a30022002c0ab9167203d008e04b80c30bce4c3200fc01f01290086010800f0092007c04f402188e2008400a842f0046002400a806f00ca01ec07c81130e260094321800b03a606ac02d81490641008e011801500de019403d8113004a47ac321800b06da1a8c0a48e6b1d12033c72e4025802a01bc03280bc8047002c00a806500f601bc089921d06da0dec35192390c8610bc2e44021802a10ac238401580160cbc03d80bb002a0cbc0b0930506da00fc0af80b901f6125408f8025243a0dec03d80f906a631ec0d583a10516126c04f90a708c2008200ac01502f2003c845800b065e468c2088156802b015c00a80f5012e06842f381570015005600a801f86f648740054015804e008c0078049013e05842868239003e16ec46a80150015007e321822b003e0d446d340278046143411c800f0092027c0af81610172141c135800b035600840f48f6f0b0a1214321804b1b4d008e0078023043a002c1d081ab065e057c024811f243a01ec63d815706a60dec2f3809701ea027c06480bb0a3e0084853846103d5008605880208047003c01186c926f603e493f91a88047178c007832f243a05840af807b06f60c1c07c8015071e1832010c02f1b5100561b6807e801f013c00a800f0c220ce41418289012e179c241811d08e2008c046822b10ce0582007c01504be003c099800908f6108c2148091004e19dc108400f80ae005421780f504be4cf40b08423001e054c01485e30bce087413287130042037c01b803d00d2491403e4021802a108c01485e304ca1c4c10e85e704be03d40078153085e4cf4010873f00d2007c1a840699bd2016a010c0150052178c10e842f267a414c01080ca80530054217933d00520dec82980212612032a014c015001e18342dd842f02be048c08280f5267a00a412980e10e26007c02d402980520054007860d0b7610bc0af8123020a097c07a815301e6058408b933d01f601f48ae94fd1bd21c4c02d4029802a003c30685bb085e057c091810504be03d40a980f302c24cf406a80df006e00a403e8de9070a3a22014c1532489003e00a842f02be045c091812102c203d412f800f0c86076c0da905301f65064405400f802a10bc0af811702c203d412f800f03b60dec0da83c52529003e00a80f5085e05840af825f267a003c2838515090209ac53b8029038e01a4a56807d1b7d01a6135801d028a2c2c08d82450bae02c2014c09f006e02740b98245260e02c2007c015085e057c08b816101ea00740a2800f013e00dc86581cf02e9003e12f80150846009c303842f02c2057c08b812301ea007499e8145038e01a436380290b2610f4007804f01f501a607c807a8053071c03e82d50a3e032403d401584be00a40348023005201d4070871303b603040e3944b040605440328253039e4cf403793050a8a005402d407584be00a4034806500f61c4c060933d069201bc011406980060fe40a28133001211ec8e8827d02a23112032c3390135017e4fa871513ed00a60148057865e002a014c04f00be015c0af812302c202e400e825f267a051403280b704a6071c1be81db01be4dfc86580290c8605d41d184c7016205e40bb92091c5e36d411a835080cb02e40a280fb007e00f40bc84c7099e08d410e88611bce119402d405f80ae057c091812102c2007412f933d028a04cc071847b194e09ac0b6851f0102021402f8233028a25bc1d1846080bf0dc40d9405782be04840b080b9003a097c99e814514fa03d402b80e700d1015e35180fb007e00f40bc909f0462379c1c281851c5100be075802e809f0db4005402f9412029c14a89ae801303a400494e101ea015c017833517da0354032924102c60a1402f94fb009d017e19a83790d5e013ea068a9c805f0024a70828f0012538407480f500ae017c017804f0d921a0c0e7839303a21ccca22869b132e12941f3841d0852031c05892e10be900be074800901ea015c0e780a5005d015e0a0832902b900be0748075094a1a7413c851902c604c40d786d700be002407a94e100ae0ecc0dd818d27ca10c43b2802f01060a3c1c08c430579015e0748075094a1a7413c847d0a32058c09881af00be002407a94e1039e04f40628057075a0a8419593e501aa02a419081cd03a902a661b84cd0c8501d60d7805f001203a407a94e1039e10ac1f3816102b6029403a93590725029608c839280eb0cac0e7813d004a05a41d981bb2212020c41082bd051d017e074800901ea04cc0a28255044211ec14287670a822c8c34e83e7083a0094399802702da06e40bd404f801203a418e832b0e6608dc5f6401787f6155426184688013029402f8713001211c400b83ed07d603a409980750222057401a804f0fae02ec225845708aa147c249847d08fe0b6c9a0802523ca02a439981710d7e0b420b8c22f07ee02ba054c5d7281a02ba052c01708e21154a22407581d2058419b833500be11c400b83ed039e1ccc22a839302d21afc1d987c717060a3a034c0a508a1017e0e781d100be0cd41c9405f83a2073c03d8392802f03a40998279094a058c142850d0d361a7406881970222057402780170186184430581a1044e162c02f873326be090c09e4017832e03a414291ed0266) (ReplayFast.packedGroup 6 0x3e4014802d06c6070c01780a1021a02cc3218e888067098400289f5074a07f40b49337006603e4014802d036600844dd4033800626fc4ed800b006210cc21a89d500c203d400e80270a3e278c240883d000226ec80b899a806327bc4ed89f7198e26fa017c00301f20962016c0f9038100a607c8158804f000c077806b01b9009600580d88047073c0058106804304940cd89e30042066c011802b225627bc99b86290359008e010800b0fce237c99b912c80430084039852d019a0dcc00580ed0071008629680cd06e60e940cd89bf007220f466b80b28007008408a8131028a008c00183a10026009c8954023828a00840098023022a04c4895810306fa0e84012402786fa009605d83c6804705140108013022a2382010c021004604540c98cea804704540ca8a24802b44ac13091128007000c08080128007002c09b86c9002a004c0118f3b1bb21094012800311b60264a1781c72259009600986730301008e2178164802b004c0298f368027002c0094003802a03d40018f3d0046043c798402380063cf400a80f51e720c7c79491a11ca9000e79c801501ea106c20b8f291e62376c05a8003112100560118f3d08e23ce46ed842b084a3ca479885a70ba2005478d802d004a3d1424481e702fa084c10384ad1e4a3c743ff8f46804b11c46ed842b1e52005478d802d00463cf42128f310ba2169c79c80251dda122c3c383ff20fe3c943f090d902fa081c25584ad1e3a42cc7a34025802a3c6c2388ddb084a3cc42158f291e72008c79e8031004a049c01480711e3a081c01340299bb600940938031002a3c6c23884251e6210ac7948f3900463cf41008027805a17442d390d902121f84156907f00520f8424384e1055203da00acddb1e72009c7a283c91e4a00541cf40279e720054093802702963bb2013cf39002a049c6ed80270446053c792402780463cf479c801508e2376c2158f29091200cc212945900e23c7401383d305963c941068a96804f376c238842b0d0a07ca00ac4711bb610ac7948f3900463cf409f80250029008e0138dda802b0e747764009851a2732003c1930215000607a82010c220004004800702f2115422b81790402028a003c0f51f660024000817908ae071c0038023002a0a5c4b640158012000400a4023801200040bc845501ea001c0308013097210647088e1d07f6019c611401581ea00540338019833627ba00ac17901ea112c6428e1d190609dc25e800d8336278a004c007040203d403c400781ea001c100800d28be00248d7400d8002001c100861102f200cc00a80252751001e003820101ea1842003c001000e003422b8178801b001c100802501ea035a003c0f5000200340128015040200d40728006801b05e422a800b040203c2000c0f50402427c087802f29be37c40118201005e537c000810f003200342be8037001a102c02394ac806f427c6bb40198046080401794df021e006484f80371aee427c170805920d649642c083d103ae02bc0de83a5105500de100802f03aa1604170909f021e080401794df1aed008e017810f213e0804a6f8df1004633742044023840200bca6f80370126093419d82cb0b36008a01bc145040200bc0008341068600dc263812f051623a49948128806f00bc1008343058e0aec1a094df0002043c00c909f00c205ac204803707520fa4134889310fe0102017c10f005e427c1fc8061040200fc3fd803d0276010c1d18047008a131410e804905c2016405582412145012684f8cdb04ea09c482d85dc808b427c022404784020fe401f8145213e01840fe84c70a3e01162278bf88087427c10083f9007e1fec0a28061008607f41d2938b098e011a021c0af056d010684f80410086131418d831306ba0b82021d327010e0e2a020c14500ba131c0c886b6807f000c03c403d8032043c0178145213e018410087fb1bce0ad4204803f007a0174263828b0a3e113c1af8341068604bc0bf88e8807f0ad484f80610bde224c2628437089a0acc2e4803f05ea1b041c5403f867651dc15f82c90b2e0a3a01ec145006e0cec1a081cf09f20e4a01bc0930752050a017c70923da427c15b40198402107c22a801904020a6c84f8df1005e07e4020885310b6082c3848d76805f00bc719844b04020a6c84f813b00c21fec12d803719ba09d40a287f50a3e0fd426384f9295900de100806c805f427c100829b0b02171c1708d6a8033427c100829b027600642c183eb0b8e1fec2f5818300ee196412d821d051d00668eb800d003247840a2909f04020a6c09d83f502ce1fd47198c96805700ac0058127061a3034015825318221c54607402b981a0ae45da4029834e078a00ac1550029009e2178470804b054400a4021822a007e0058042802b002c1268393022a13e400582d1003e04540d4804d031245f427c800b002a02b404781e10c761cca00fc1a9022a06241a5801f016e076c9bf401f88e204540d584f900de002c8be8391002a1c4c00f82870621007e0058050802b0054010811509f1005601081a9009a007c0d5917d0016097400a892702ba4c0c21286c9001606c41db83108047002c1c94021801603841c9401f802a018c037800b124e038400f80d1043e04c410c80d3081602bc0ce83fb1d95007e037802a802b000c12a83f91919003e15389f68017003c00a80650042)) (q (ReplayFast.packedGroup 4 0xbc07f846b0f521d0481b800c801f001425580090026000c0cd89da800f001425580070013000c000800f001200440c7810a8023000400780050956005c0088146802f000c889400b8006005a003c19300250016000800f11be001c005801d249a064c0cd800513ea27dc38a89ee803b094c00b800b00021c4c014802d036600740934005800a007a003c00f00021c4c01080090046085c0038cac8043003c000818711be05bc00b84ef2229003e04580010e26003a001c0010e26000a00fc25302550076010812c8007000c123401b8006314a007c00301a10006000800f002f007c896400f800207bc01180012276008c00b800f0002006c01281931495005e0118001001e0094129819301b628dc3b08a2f202a0772007c001144a064c4a94001800203f400780010076005a007c001001e062c00bc0112229003e0d2911317822f9480a8251176a200458b4001800609841d281fd000a002c0b4800f12ba05344b68973024e4cdc03080f50052250400e802712ea258ca30839b102e1d1c4048433259a147c49c8481202e0004044400f801e00140cd89ef00160a444d48b9f052e0222007c261033600cc46f800513b607f407f80350062003c2fe8501086a005c07a89d4806b07f400581f100aa04e405f8005033604d413081690dae) (ReplayFast.packedGroup 2 0x1425580030012004c00a800509560024009819b0002002c0038009000600a44c140018016001c000871302b204aa005c0030002002c006805f00120014255819b0025003600480050956004c00180188017002c00087130012006c324821d0d5600ac002800f0aaa12ac009800303fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28303 : (runProg 6 (evenMask 217) (s28303,get4 s28303 0) p28303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h72 h80 h88 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u24 (R u16 (R u8 Z361 8) 16) 24)
  have u6 := (R u24 (R u16 (R u8 Z367 8) 16) 24)
  have u4 := (R u24 (R u16 (R u8 Z370 8) 16) 24)
  have u40 := (R u24 (R u16 (R u8 Z373 8) 16) 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R Z7832 u108 108),(R u1 Z3 1)⟩,⟨Z989,Z5213,Z989,Z989⟩,⟨Z1789,(R (R Z5799 u60 60) u124 124),Z1789,Z1789⟩,⟨(R Z2652 u60 60),(R Z6839 u4 4),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4420,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1205 24),(R Z5369 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2121 109),(R (R Z6004 u4 4) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z7019 u6 6) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z518,Z4922,Z518,Z518⟩,⟨Z1402,(R Z5524 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2306 45),Z6352,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,Z7248,Z3237,Z3237⟩⟩,⟨⟨Z724,(R Z5069 u120 120),Z724,Z724⟩,⟨(R u93 Z1531 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z7598 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3958 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5261,Z1025,Z1025⟩,⟨Z1848,(R Z5831 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2726 113),(R (R Z6865 u4 4) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z298,Z4548,Z298,Z298⟩,⟨(R u93 Z1281 93),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),(R Z6062 u6 6),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2994 u124 124),(R Z7096 u7 7),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z547,(R (R Z4963 u60 60) u124 124),Z547,Z547⟩,⟨(R Z1437 u60 60),(R (R Z5548 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2329,Z6432,Z2329,Z2329⟩,⟨Z3278,(R Z7346 u108 108),Z3278,Z3278⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5091,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1580 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z6722 u4 4) u6 6),Z2522,Z2522⟩,⟨Z3675,Z7699,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5303 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1941,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1941,Z1941⟩,⟨(R Z2783 u120 120),(R (R Z6884 u6 6) u7 7),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R Z5439 u120 120),Z1341,Z1341⟩,⟨Z2214,(R Z6128 u7 7),Z2214,Z2214⟩,⟨Z3044,(R Z7132 u7 7),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4999 u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1464 u124 124),(R Z5577 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2361 109),(R Z6542 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z7393,Z3333,Z3333⟩⟩,⟨⟨Z920,Z5138,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z6744 u4 4) u7 7),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3730,(R Z7749 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4304 u60 60) u124 124),Z139,Z139⟩,⟨(R Z1147 u88 88),Z5326,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R (R Z5958 u4 4) u7 7),Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R Z6962 u6 6),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z497,(R Z4720 u120 120),Z497,Z497⟩,⟨Z1359,(R Z5495 u120 120),Z1359,Z1359⟩,⟨Z2246,Z6212,Z2246,Z2246⟩,⟨Z3180,(R Z7163 u7 7),Z3180,Z3180⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5035 u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R Z5621 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6592,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,Z7533,Z3493,Z3493⟩⟩,⟨⟨Z958,(R Z5174 u120 120),Z958,Z958⟩,⟨Z1736,(R Z5749 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z6796 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3794,Z7784,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,Z7845,(R u1 Z11 1)⟩,⟨(R u24 Z994 24),(R Z5227 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1812 u103 103),(R (R Z5808 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2670,(R Z6844 u4 4),Z2670,Z2670⟩⟩,⟨⟨Z244,Z4472,Z244,Z244⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5379 u60 60) u124 124),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2150,(R Z6012 u4 4),Z2150,Z2150⟩,⟨(R Z2967 u60 60),(R Z7028 u6 6),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z533,(R Z4929 u103 103),Z533,Z533⟩,⟨Z1407,(R (R Z5529 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z7263,Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),Z5074,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5668 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6678,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,Z7602,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4112 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,Z5267,Z1035,Z1035⟩,⟨(R u104 Z1856 104),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2748,(R Z6871 u4 4),Z2748,Z2748⟩⟩,⟨⟨(R Z347 u72 72),Z4566,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),(R (R Z6076 u6 6) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2998 u124 124),(R Z7101 u7 7),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z554,Z4968,Z554,Z554⟩,⟨Z1441,Z5557,Z1441,Z1441⟩,⟨(R u45 Z2333 45),Z6496,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3293,Z7361,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5099 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R (R Z6727 u4 4) u6 6),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3683,Z7703,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4212,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z5309 u120 120),Z1095,Z1095⟩,⟨(R (R Z1950 u6 6) u40 40),(R (R (R Z5863 u60 60) u120 120) u124 124),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨Z2787,(R (R Z6891 u6 6) u7 7),Z2787,Z2787⟩⟩,⟨⟨Z471,(R (R Z4664 u60 60) u124 124),Z471,Z471⟩,⟨Z1346,Z5443,Z1346,Z1346⟩,⟨Z2231,(R Z6148 u7 7),Z2231,Z2231⟩,⟨(R Z3048 u124 124),(R Z7139 u7 7),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R Z5004 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6550,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3413,Z7490,Z3413,Z3413⟩⟩,⟨⟨Z925,Z5143,Z925,Z925⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5735 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2574,(R Z6748 u4 4),Z2574,Z2574⟩,⟨Z3738,Z7756,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z181,Z4336,Z181,Z181⟩,⟨Z1187,Z5334,Z1187,Z1187⟩,⟨(R (R Z2000 u7 7) u40 40),(R Z5966 u4 4),(R (R Z2000 u7 7) u40 40),(R (R Z2000 u7 7) u40 40)⟩,⟨Z2845,(R Z6986 u6 6),Z2845,Z2845⟩⟩,⟨⟨Z501,Z4904,Z501,Z501⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨Z2253,Z6232,Z2253,Z2253⟩,⟨Z3195,(R Z7168 u7 7),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5047 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5628 u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R Z6632 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,(R Z7550 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z967,(R Z5179 u120 120),Z967,Z967⟩,⟨Z1754,(R (R Z5758 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R Z6801 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3813,Z7790,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1817 u103 103),(R (R Z5815 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6849 u4 4) u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z290,Z4520,Z290,Z290⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2159,(R Z6022 u4 4),Z2159,Z2159⟩,⟨Z2978,(R Z7055 u7 7),Z2978,Z2978⟩⟩,⟨⟨Z537,Z4935,Z537,Z537⟩,⟨Z1411,Z5535,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6396,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z7285,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z781 16),Z5079,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1554 29),Z5678,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3641,Z7622,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,Z5283,Z1039,Z1039⟩,⟨(R Z1868 u108 108),(R (R Z5844 u60 60) u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2757,(R Z6875 u4 4),Z2757,Z2757⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4580 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨Z2199,(R Z6084 u6 6),Z2199,Z2199⟩,⟨Z3017,(R Z7106 u7 7),Z3017,Z3017⟩⟩,⟨⟨Z558,(R (R Z4976 u60 60) u124 124),Z558,Z558⟩,⟨Z1447,(R Z5564 u103 103),Z1447,Z1447⟩,⟨(R u45 Z2337 45),Z6514,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7369,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5109,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5718,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R (R Z6734 u4 4) u7 7),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3710,Z7718,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4234,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z5313,Z1131,Z1131⟩,⟨Z1956,(R (R Z5867 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2807,(R (R Z6899 u6 6) u7 7),Z2807,Z2807⟩⟩,⟨⟨Z483,(R (R Z4684 u60 60) u124 124),Z483,Z483⟩,⟨Z1350,(R Z5460 u120 120),Z1350,Z1350⟩,⟨(R Z2236 u108 108),(R Z6155 u7 7),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7144 u7 7),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z593,(R Z5008 u120 120),Z593,Z593⟩,⟨(R u93 Z1487 93),Z5586,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6568,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,Z7500,Z3456,Z3456⟩⟩,⟨⟨Z930,(R (R Z5154 u60 60) u124 124),Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6761 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3758,(R Z7776 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4356 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1195 u88 88),Z5339,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R Z5978 u4 4),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨(R u24 Z2855 24),(R (R Z6994 u6 6) u108 108),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z505,Z4908,Z505,Z505⟩,⟨Z1389,(R (R Z5506 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2263 u60 60),Z6260,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3205,Z7218,Z3205,Z3205⟩⟩,⟨⟨(R Z696 u6 6),(R Z5053 u120 120),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u29 Z1506 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u40 40),(R Z6644 u108 108),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3506,Z7578,Z3506,Z3506⟩⟩,⟨⟨Z971,(R Z5188 u120 120),Z971,Z971⟩,⟨Z1760,(R (R Z5771 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2616 113),(R Z6812 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3843,(R Z7818 u108 108),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5247,Z1018,Z1018⟩,⟨Z1826,(R (R Z5824 u103 103) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2713 113),(R Z6854 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4536,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5404 u120 120),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2179,(R Z6034 u6 6),Z2179,Z2179⟩,⟨Z2990,(R Z7066 u7 7),Z2990,Z2990⟩⟩,⟨⟨Z543,Z4953,Z543,Z543⟩,⟨Z1415,Z5540,Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z6416,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3268,Z7318,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z787 16),(R Z5084 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1565 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z6713 u4 4) u6 6) u7 7),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,Z7691,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4178 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R Z5291 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R Z6880 u4 4),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R Z4608 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5432,Z1330,Z1330⟩,⟨Z2210,(R Z6096 u6 6),Z2210,Z2210⟩,⟨Z3038,(R Z7127 u7 7),Z3038,Z3038⟩⟩,⟨⟨Z562,(R (R Z4988 u60 60) u124 124),Z562,Z562⟩,⟨Z1456,Z5570,Z1456,Z1456⟩,⟨(R u109 Z2357 109),Z6528,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7382 u108 108),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z894,Z5116,Z894,Z894⟩,⟨(R u16 Z1625 16),Z5724,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2551 113),(R (R Z6739 u4 4) u7 7),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3721,Z7736,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4244 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),Z5322,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1964 104),(R Z5871 u120 120),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6952 u6 6) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z491,(R (R (R Z4709 u60 60) u120 120) u124 124),Z491,Z491⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z6184,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7156 u7 7) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5026 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6580,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,Z7522,Z3467,Z3467⟩⟩,⟨⟨Z934,(R (R Z5168 u103 103) u120 120),Z934,Z934⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z6777 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3765,(R Z7780 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4364,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1199 u88 88),(R Z5359 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5992 u4 4),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R (R Z7002 u6 6) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z509,Z4916,Z509,Z509⟩,⟨Z1395,Z5516,Z1395,Z1395⟩,⟨(R Z2268 u60 60),Z6280,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3216,Z7238,Z3216,Z3216⟩⟩,⟨⟨(R Z719 u80 80),Z5057,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6656,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3581,(R Z7590 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z984,Z5196,Z984,Z984⟩,⟨Z1765,(R Z5785 u120 120),Z1765,Z1765⟩,⟨Z2647,(R Z6830 u4 4),Z2647,Z2647⟩,⟨Z3852,(R Z7822 u108 108),Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7835,(R u1 Z5 1)⟩,⟨(R u24 Z990 24),(R Z5218 u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨(R Z2653 u60 60),(R (R Z6841 u4 4) u108 108),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4442,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5370 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2122 109),(R Z6006 u4 4),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z7020 u6 6) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z519,Z4923,Z519,Z519⟩,⟨Z1403,Z5526,Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z6364,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,Z7255,Z3242,Z3242⟩⟩,⟨⟨(R Z750 u7 7),(R (R Z5070 u60 60) u124 124),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u93 Z1532 93),Z5661,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6672,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,Z7599,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R Z5264 u120 120),Z1029,Z1029⟩,⟨(R u104 Z1850 104),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2731,(R (R Z6866 u4 4) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),Z4552,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5413 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),(R Z6066 u6 6),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2995 u124 124),(R Z7097 u7 7),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z548,Z4964,Z548,Z548⟩,⟨(R Z1438 u60 60),Z5550,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2330 45),Z6440,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3279,Z7351,Z3279,Z3279⟩⟩,⟨⟨(R u16 Z793 16),Z5093,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1581 93),Z5701,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z6724 u4 4) u6 6) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3677,Z7700,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,Z4200,Z87,Z87⟩,⟨(R u93 Z1083 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z5859 u120 120),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R Z2784 u120 120),(R (R Z6885 u6 6) u7 7),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4644 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1342,(R (R Z5440 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2215,(R Z6132 u7 7),Z2215,Z2215⟩,⟨Z3045,(R Z7133 u7 7),Z3045,Z3045⟩⟩,⟨⟨Z569,Z5000,Z569,Z569⟩,⟨(R Z1465 u124 124),(R (R Z5578 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2362 109),(R Z6544 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,Z7395,Z3335,Z3335⟩⟩,⟨⟨Z921,Z5139,Z921,Z921⟩,⟨(R Z1654 u88 88),(R Z5731 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z6745 u4 4) u7 7),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3732,(R Z7750 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z175,Z4326,Z175,Z175⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨Z1975,(R (R Z5960 u4 4) u7 7),Z1975,Z1975⟩,⟨Z2841,(R Z6982 u6 6),Z2841,Z2841⟩⟩,⟨⟨Z498,(R (R Z4724 u60 60) u124 124),Z498,Z498⟩,⟨Z1360,(R (R Z5496 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2247,Z6214,Z2247,Z2247⟩,⟨Z3181,(R Z7164 u7 7),Z3181,Z3181⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5039 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6596,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3495,Z7536,Z3495,Z3495⟩⟩,⟨⟨Z959,(R (R Z5175 u60 60) u124 124),Z959,Z959⟩,⟨Z1737,(R (R Z5750 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z6797 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3797,Z7785,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z7846,(R u1 Z15 1)⟩,⟨(R u24 Z996 24),Z5229,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1813 u103 103),Z5809,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6845 u4 4),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z281,(R Z4500 u120 120),Z281,Z281⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5383,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2151,(R Z6014 u4 4),Z2151,Z2151⟩,⟨(R Z2969 u60 60),(R Z7029 u6 6),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z534,Z4930,Z534,Z534⟩,⟨Z1408,Z5531,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,(R Z7276 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R Z774 u80 80),Z5075,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6680,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,Z7604,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1857 104),(R Z5837 u103 103),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2749,(R Z6872 u4 4),Z2749,Z2749⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4573 u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1304,Z5417,Z1304,Z1304⟩,⟨Z2189,(R Z6078 u6 6),Z2189,Z2189⟩,⟨Z2999,(R Z7102 u7 7),Z2999,Z2999⟩⟩,⟨⟨Z555,(R Z4971 u103 103),Z555,Z555⟩,⟨Z1442,(R Z5560 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3294,(R Z7363 u108 108),Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5101,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5711,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R (R Z6728 u4 4) u6 6),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3684,Z7704,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4224 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),(R (R Z5310 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1951 104),(R Z5864 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2795,(R (R Z6892 u6 6) u7 7),Z2795,Z2795⟩⟩,⟨⟨Z472,Z4676,Z472,Z472⟩,⟨Z1347,Z5449,Z1347,Z1347⟩,⟨Z2232,(R Z6150 u7 7),Z2232,Z2232⟩,⟨(R Z3049 u124 124),(R Z7141 u7 7),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z5005,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1484 93),(R Z5582 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,⟨Z3422,Z7491,Z3422,Z3422⟩⟩,⟨⟨Z926,(R Z5144 u120 120),Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),Z5736,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,(R Z6753 u4 4),Z2575,Z2575⟩,⟨Z3739,Z7757,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z182,Z4350,Z182,Z182⟩,⟨Z1190,Z5335,Z1190,Z1190⟩,⟨(R (R Z2001 u7 7) u40 40),(R Z5968 u4 4),(R (R Z2001 u7 7) u40 40),(R (R Z2001 u7 7) u40 40)⟩,⟨(R u24 Z2847 24),(R Z6987 u6 6),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z502,Z4905,Z502,Z502⟩,⟨Z1380,Z5502,Z1380,Z1380⟩,⟨Z2255,Z6244,Z2255,Z2255⟩,⟨Z3197,(R Z7169 u7 7),Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5048 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z6634 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3501,Z7552,Z3501,Z3501⟩⟩,⟨⟨Z968,(R (R Z5180 u60 60) u124 124),Z968,Z968⟩,⟨Z1755,(R (R Z5764 u103 103) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R Z6807 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3821,Z7792,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z5234,Z1004,Z1004⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6850 u4 4),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z291,(R Z4524 u103 103),Z291,Z291⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5397,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2170,(R Z6024 u4 4),Z2170,Z2170⟩,⟨Z2979,(R Z7057 u7 7),Z2979,Z2979⟩⟩,⟨⟨Z539,Z4939,Z539,Z539⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6400,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3264,Z7292,Z3264,Z3264⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5080 u103 103),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1555 29),(R Z5682 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6700,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3642,Z7625,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R Z5286 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,(R (R (R Z5847 u60 60) u120 120) u124 124),Z1871,Z1871⟩,⟨Z2768,(R Z6876 u4 4),Z2768,Z2768⟩⟩,⟨⟨(R Z352 u103 103),Z4584,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,(R Z5427 u120 120),Z1323,Z1323⟩,⟨Z2203,(R Z6086 u6 6),Z2203,Z2203⟩,⟨Z3018,(R Z7119 u7 7),Z3018,Z3018⟩⟩,⟨⟨Z559,Z4978,Z559,Z559⟩,⟨Z1450,(R Z5565 u103 103),Z1450,Z1450⟩,⟨(R u45 Z2338 45),Z6516,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7377 u108 108),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5111 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5720,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),(R (R Z6735 u4 4) u7 7),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3716,Z7725,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4238 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z5315,Z1139,Z1139⟩,⟨Z1960,Z5868,Z1960,Z1960⟩,⟨Z2810,(R Z6914 u6 6),Z2810,Z2810⟩⟩,⟨⟨Z486,(R Z4694 u120 120),Z486,Z486⟩,⟨Z1352,(R (R Z5461 u60 60) u124 124),Z1352,Z1352⟩,⟨(R Z2237 u108 108),(R Z6156 u7 7),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7152 u7 7) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z594,(R (R Z5009 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6574 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z7513,Z3458,Z3458⟩⟩,⟨⟨Z931,(R Z5161 u120 120),Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6762 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3759,(R Z7777 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4358 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1196 u88 88),Z5345,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R Z5980 u4 4),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨(R u24 Z2858 24),(R Z6995 u6 6),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z506,Z4910,Z506,Z506⟩,⟨Z1390,(R (R Z5507 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2264,(R Z6268 u108 108),Z2264,Z2264⟩,⟨Z3207,(R Z7220 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z714,(R (R Z5054 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1507 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2469 104),(R Z6648 u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3545,Z7579,Z3545,Z3545⟩⟩,⟨⟨Z979,(R Z5189 u120 120),Z979,Z979⟩,⟨Z1761,(R (R Z5776 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2617 113),(R Z6813 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3847,(R Z7819 u108 108),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R (R Z5255 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1832,(R Z5827 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2714 113),(R Z6855 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4540 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1223 24),(R (R Z5405 u60 60) u124 124),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2180,(R Z6046 u6 6),Z2180,Z2180⟩,⟨Z2991,(R Z7084 u7 7),Z2991,Z2991⟩⟩,⟨⟨Z544,Z4955,Z544,Z544⟩,⟨Z1416,Z5541,Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z6424 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3272,Z7319,Z3272,Z3272⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z5085 u60 60) u124 124),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1566 29),Z5691,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R (R Z6715 u4 4) u6 6),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3651,Z7695,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4180 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R (R Z5851 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R Z6881 u4 4),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨Z2211,(R Z6100 u6 6),Z2211,Z2211⟩,⟨Z3041,(R Z7128 u7 7),Z3041,Z3041⟩⟩,⟨⟨Z563,Z4991,Z563,Z563⟩,⟨(R Z1461 u124 124),(R Z5573 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2358 109),Z6532,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z7386,Z3318,Z3318⟩⟩,⟨⟨Z905,(R (R Z5124 u60 60) u124 124),Z905,Z905⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5725 u103 103),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u113 Z2552 113),(R (R (R Z6741 u4 4) u7 7) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3725,Z7738,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4248,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R Z5323 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1965 104),(R (R Z5872 u60 60) u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6953 u6 6),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z492,(R (R (R Z4710 u60 60) u120 120) u124 124),Z492,Z492⟩,⟨Z1356,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨Z2241,Z6196,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7158 u7 7),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5032 u103 103) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5606,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),Z6582,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3488,(R Z7524 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z936,(R (R (R Z5169 u60 60) u103 103) u124 124),Z936,Z936⟩,⟨Z1723,Z5746,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R Z6778 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3767,(R Z7781 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4402,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1200,(R (R Z5360 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R Z5994 u4 4),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z7003 u6 6),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z510,(R Z4917 u120 120),Z510,Z510⟩,⟨Z1396,(R (R Z5518 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2299 45),Z6284,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3232,Z7239,Z3232,Z3232⟩⟩,⟨⟨(R Z720 u80 80),Z5062,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),Z6660,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3582,Z7592,Z3582,Z3582⟩⟩,⟨⟨Z985,Z5197,Z985,Z985⟩,⟨Z1770,(R (R Z5786 u60 60) u124 124),Z1770,Z1770⟩,⟨(R Z2649 u60 60),(R (R Z6832 u4 4) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3854,(R Z7825 u108 108),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z7841,(R u1 Z6 1)⟩,⟨Z991,(R (R Z5219 u60 60) u124 124),Z991,Z991⟩,⟨Z1800,Z5801,Z1800,Z1800⟩,⟨(R Z2654 u60 60),(R Z6842 u4 4),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4456 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5375,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2133,(R Z6008 u4 4),Z2133,Z2133⟩,⟨Z2946,(R Z7022 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z522,Z4924,Z522,Z522⟩,⟨Z1404,Z5527,Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6368,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3245,(R Z7258 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R Z771 u80 80),Z5071,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),Z5662,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6676,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7600,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R (R Z5265 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u104 Z1851 104),(R (R Z5833 u103 103) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2734,(R (R Z6867 u4 4) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z340,Z4556,Z340,Z340⟩,⟨(R u93 Z1287 93),(R Z5414 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),(R Z6068 u6 6),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2996 u124 124),(R Z7098 u7 7),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z550,Z4965,Z550,Z550⟩,⟨(R Z1439 u60 60),Z5552,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2331 45),Z6444,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3280,Z7352,Z3280,Z3280⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5095,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R (R Z6725 u4 4) u6 6),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,Z7701,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,Z4204,Z88,Z88⟩,⟨(R u93 Z1088 93),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1947 u6 6) u40 40),(R (R Z5860 u60 60) u124 124),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨Z2785,(R (R Z6888 u6 6) u7 7),Z2785,Z2785⟩⟩,⟨⟨Z455,Z4649,Z455,Z455⟩,⟨Z1343,Z5441,Z1343,Z1343⟩,⟨Z2229,(R Z6136 u7 7),Z2229,Z2229⟩,⟨(R Z3046 u124 124),(R Z7134 u7 7),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z572 16),Z5002,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1468 29),Z5579,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6546,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,Z7396,Z3337,Z3337⟩⟩,⟨⟨Z922,(R Z5140 u103 103),Z922,Z922⟩,⟨(R Z1655 u80 80),Z5732,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z6746 u4 4) u7 7),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3733,(R Z7752 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z176,Z4328,Z176,Z176⟩,⟨(R u24 Z1155 24),Z5331,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1989,(R Z5962 u4 4),Z1989,Z1989⟩,⟨Z2842,(R Z6983 u6 6),Z2842,Z2842⟩⟩,⟨⟨Z499,(R (R Z4728 u60 60) u124 124),Z499,Z499⟩,⟨Z1368,(R Z5499 u120 120),Z1368,Z1368⟩,⟨Z2249,Z6216,Z2249,Z2249⟩,⟨Z3182,(R Z7165 u7 7),Z3182,Z3182⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5040,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5623,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z6600,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,Z7537,Z3496,Z3496⟩⟩,⟨⟨Z960,Z5176,Z960,Z960⟩,⟨Z1749,(R (R Z5751 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R (R Z6799 u4 4) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3799,Z7786,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,Z5230,Z998,Z998⟩,⟨(R Z1814 u103 103),(R (R (R Z5811 u60 60) u120 120) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6846 u4 4),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z282,(R (R Z4502 u60 60) u124 124),Z282,Z282⟩,⟨(R u24 Z1214 24),(R (R Z5387 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2152,(R Z6016 u4 4),Z2152,Z2152⟩,⟨(R Z2970 u60 60),(R Z7030 u6 6),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z535,(R Z4933 u120 120),Z535,Z535⟩,⟨Z1409,Z5532,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z7280,Z3260,Z3260⟩⟩,⟨⟨Z776,Z5076,Z776,Z776⟩,⟨Z1552,Z5673,Z1552,Z1552⟩,⟨(R u113 Z2512 113),Z6682,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3637,(R Z7612 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),(R Z5281 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1860,(R (R Z5840 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2750,(R Z6873 u4 4),Z2750,Z2750⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4576 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,Z5420,Z1307,Z1307⟩,⟨Z2197,(R Z6080 u6 6),Z2197,Z2197⟩,⟨Z3011,(R Z7104 u7 7),Z3011,Z3011⟩⟩,⟨⟨Z556,Z4974,Z556,Z556⟩,⟨Z1444,(R Z5561 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2335 45),(R Z6508 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3300,Z7364,Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5104,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R (R Z6729 u4 4) u6 6),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3686,(R Z7712 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4228,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R Z5311 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u104 Z1953 104),(R Z5865 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2796,(R (R (R Z6894 u6 6) u7 7) u108 108),Z2796,Z2796⟩⟩,⟨⟨Z475,(R Z4680 u120 120),Z475,Z475⟩,⟨Z1348,Z5457,Z1348,Z1348⟩,⟨Z2233,(R Z6152 u7 7),Z2233,Z2233⟩,⟨(R Z3050 u124 124),(R Z7142 u7 7),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z581,Z5006,Z581,Z581⟩,⟨(R u93 Z1485 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6560,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,Z7492,Z3427,Z3427⟩⟩,⟨⟨Z927,(R (R Z5145 u60 60) u124 124),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5737,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6754 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3741,Z7758,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z183,Z4352,Z183,Z183⟩,⟨Z1191,(R Z5336 u120 120),Z1191,Z1191⟩,⟨(R (R Z2002 u7 7) u40 40),(R Z5974 u4 4),(R (R Z2002 u7 7) u40 40),(R (R Z2002 u7 7) u40 40)⟩,⟨Z2851,(R Z6989 u6 6),Z2851,Z2851⟩⟩,⟨⟨Z503,Z4906,Z503,Z503⟩,⟨Z1382,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1382,Z1382⟩,⟨Z2257,Z6252,Z2257,Z2257⟩,⟨Z3198,Z7187,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5631 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z6636 u108 108),Z2435,Z2435⟩,⟨Z3503,Z7556,Z3503,Z3503⟩⟩,⟨⟨Z969,(R (R Z5184 u60 60) u124 124),Z969,Z969⟩,⟨Z1756,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R Z6808 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3823,Z7793,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1007 24),Z5236,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1820,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2682 49),(R Z6851 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4528,Z292,Z292⟩,⟨(R u24 Z1219 24),(R Z5399 u120 120),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2171,(R Z6028 u4 4),Z2171,Z2171⟩,⟨Z2982,(R Z7059 u7 7),Z2982,Z2982⟩⟩,⟨⟨Z541,Z4945,Z541,Z541⟩,⟨Z1413,(R Z5538 u120 120),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6408,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3266,Z7311,Z3266,Z3266⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5081,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6708,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3644,Z7688,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),(R (R Z5288 u103 103) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5848 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,(R Z6877 u4 4),Z2769,Z2769⟩⟩,⟨⟨Z406,Z4588,Z406,Z406⟩,⟨Z1327,(R (R Z5428 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2205,(R Z6088 u6 6),Z2205,Z2205⟩,⟨(R Z3023 u60 60),(R Z7122 u7 7),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z560,Z4980,Z560,Z560⟩,⟨Z1451,Z5567,Z1451,Z1451⟩,⟨(R u45 Z2339 45),Z6520,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3313 u124 124),(R Z7380 u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5112 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z5722 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R Z6737 u4 4) u7 7),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3718,(R Z7734 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4240 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5318,Z1140,Z1140⟩,⟨(R u104 Z1962 104),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2828,(R Z6931 u6 6),Z2828,Z2828⟩⟩,⟨⟨Z488,(R Z4696 u120 120),Z488,Z488⟩,⟨Z1353,Z5463,Z1353,Z1353⟩,⟨(R Z2238 u108 108),(R Z6164 u7 7),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7153 u7 7) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z599,Z5011,Z599,Z599⟩,⟨(R u93 Z1489 93),(R Z5600 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),(R Z6576 u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,Z7516,Z3460,Z3460⟩⟩,⟨⟨Z932,(R (R Z5162 u60 60) u124 124),Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5743 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6769 u4 4),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3762,(R Z7778 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4360 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1197 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R Z5988 u4 4),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨(R u49 Z2895 49),(R Z6998 u6 6),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z507,(R Z4913 u103 103),Z507,Z507⟩,⟨Z1393,Z5508,Z1393,Z1393⟩,⟨(R Z2266 u60 60),Z6272,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3208,Z7221,Z3208,Z3208⟩⟩,⟨⟨Z715,(R (R Z5055 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1509 29),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2475 104),(R Z6652 u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3566,Z7582,Z3566,Z3566⟩⟩,⟨⟨Z980,(R (R Z5190 u60 60) u124 124),Z980,Z980⟩,⟨Z1762,(R (R Z5780 u60 60) u124 124),Z1762,Z1762⟩,⟨Z2626,(R Z6815 u4 4),Z2626,Z2626⟩,⟨Z3848,(R Z7820 u108 108),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5259,Z1023,Z1023⟩,⟨(R u104 Z1845 104),(R (R Z5828 u103 103) u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2719 113),(R (R Z6863 u4 4) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4542 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1254,(R Z5408 u120 120),Z1254,Z1254⟩,⟨Z2182,(R Z6050 u6 6),Z2182,Z2182⟩,⟨Z2992,(R Z7086 u7 7),Z2992,Z2992⟩⟩,⟨⟨Z545,Z4961,Z545,Z545⟩,⟨Z1424,(R Z5543 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3273,Z7331,Z3273,Z3273⟩⟩,⟨⟨(R u16 Z790 16),Z5087,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1568 29),(R Z5694 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2520 113),(R (R Z6717 u4 4) u6 6),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3671,Z7696,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4184,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z5299 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z5852,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),(R Z6882 u4 4),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4632 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z5436,Z1336,Z1336⟩,⟨Z2212,(R Z6108 u7 7),Z2212,Z2212⟩,⟨Z3042,(R (R Z7130 u7 7) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z564,Z4996,Z564,Z564⟩,⟨(R Z1462 u124 124),(R (R Z5574 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2359 109),Z6534,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3326,Z7387,Z3326,Z3326⟩⟩,⟨⟨Z906,Z5131,Z906,Z906⟩,⟨Z1639,(R Z5727 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2553 113),(R (R Z6742 u4 4) u7 7),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3726,Z7739,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4250,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),(R (R Z5324 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1966 104),(R (R Z5954 u4 4) u6 6),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6954 u6 6),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z495,(R (R (R Z4712 u60 60) u120 120) u124 124),Z495,Z495⟩,⟨Z1357,Z5489,Z1357,Z1357⟩,⟨Z2243,Z6200,Z2243,Z2243⟩,⟨Z3158,(R Z7159 u7 7),Z3158,Z3158⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z5033 u60 60) u103 103) u124 124),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5607,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),Z6584,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3489,Z7525,Z3489,Z3489⟩⟩,⟨⟨Z941,(R Z5171 u103 103),Z941,Z941⟩,⟨Z1733,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2590 49),(R Z6793 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3774,Z7782,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4408 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),Z5366,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),(R Z5996 u4 4),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z7007 u6 6),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z511,(R (R Z4918 u60 60) u124 124),Z511,Z511⟩,⟨Z1400,Z5521,Z1400,Z1400⟩,⟨(R u45 Z2302 45),Z6288,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3234,(R Z7241 u108 108),Z3234,Z3234⟩⟩,⟨⟨(R Z721 u80 80),Z5064,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z5652,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2496 49),Z6664,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3585,Z7594,Z3585,Z3585⟩⟩,⟨⟨Z986,Z5202,Z986,Z986⟩,⟨Z1786,(R (R Z5787 u60 60) u124 124),Z1786,Z1786⟩,⟨(R Z2650 u60 60),(R Z6833 u4 4),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3855,(R Z7828 u108 108),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,Z7844,(R u1 Z9 1)⟩,⟨Z993,Z5220,Z993,Z993⟩,⟨Z1811,(R Z5807 u120 120),Z1811,Z1811⟩,⟨Z2664,(R Z6843 u4 4),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z4470,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1210 24),(R Z5378 u120 120),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2136,(R Z6010 u4 4),Z2136,Z2136⟩,⟨Z2965,(R Z7024 u6 6),Z2965,Z2965⟩⟩,⟨⟨Z531,Z4926,Z531,Z531⟩,⟨Z1406,(R Z5528 u120 120),Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z6376 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,Z7259,Z3246,Z3246⟩⟩,⟨⟨(R Z772 u80 80),Z5072,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z5666,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6677,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,Z7601,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u120 120),Z35,Z35⟩,⟨Z1031,Z5266,Z1031,Z1031⟩,⟨Z1854,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨Z2742,(R (R Z6868 u4 4) u108 108),Z2742,Z2742⟩⟩,⟨⟨Z343,(R Z4560 u103 103),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,(R (R Z6074 u6 6) u108 108),Z2187,Z2187⟩,⟨Z2997,(R (R Z7100 u7 7) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z551,Z4967,Z551,Z551⟩,⟨Z1440,(R (R Z5556 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z6448,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3284,Z7360,Z3284,Z3284⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5098 u120 120),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R (R Z6726 u4 4) u6 6),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3682,Z7702,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4210,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,(R Z5308 u120 120),Z1091,Z1091⟩,⟨(R (R Z1948 u6 6) u40 40),(R (R Z5861 u60 60) u124 124),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R Z2786 u120 120),(R (R Z6890 u6 6) u7 7),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z459,Z4652,Z459,Z459⟩,⟨Z1344,Z5442,Z1344,Z1344⟩,⟨Z2230,(R (R Z6144 u7 7) u108 108),Z2230,Z2230⟩,⟨(R Z3047 u124 124),(R (R Z7138 u7 7) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z575,Z5003,Z575,Z575⟩,⟨(R u29 Z1475 29),Z5580,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),Z6548,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3341,Z7397,Z3341,Z3341⟩⟩,⟨⟨Z924,Z5141,Z924,Z924⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5734 u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z6747 u4 4) u7 7),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3735,(R Z7753 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z177,Z4334,Z177,Z177⟩,⟨Z1186,(R Z5332 u103 103),Z1186,Z1186⟩,⟨(R Z1998 u40 40),(R Z5964 u4 4),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u24 Z2844 24),(R (R Z6985 u6 6) u108 108),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z500,Z4732,Z500,Z500⟩,⟨Z1369,(R (R Z5500 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2251,Z6224,Z2251,Z2251⟩,⟨Z3183,(R Z7166 u7 7),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5044 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5624,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R Z6630 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3498,(R Z7546 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z962,Z5177,Z962,Z962⟩,⟨Z1753,Z5752,Z1753,Z1753⟩,⟨(R u113 Z2605 113),(R Z6800 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3800,Z7789,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1000 24),(R Z5231 u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1815,(R (R Z5814 u60 60) u124 124),Z1815,Z1815⟩,⟨(R Z2678 u124 124),(R Z6847 u4 4),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z283,(R (R Z4504 u60 60) u124 124),Z283,Z283⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5388,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2156,(R Z6020 u4 4),Z2156,Z2156⟩,⟨(R Z2972 u60 60),(R Z7035 u6 6),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z536,(R (R Z4934 u60 60) u124 124),Z536,Z536⟩,⟨Z1410,(R Z5534 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6392,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,Z7281,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5077,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1553,Z5675,Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6684,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3639,(R Z7616 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R (R Z5282 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1863 104),Z5842,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2754,(R Z6874 u4 4),Z2754,Z2754⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4578 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1321,Z5425,Z1321,Z1321⟩,⟨Z2198,(R Z6082 u6 6),Z2198,Z2198⟩,⟨Z3012,(R Z7105 u7 7),Z3012,Z3012⟩⟩,⟨⟨Z557,(R Z4975 u120 120),Z557,Z557⟩,⟨Z1445,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2336 45),Z6512,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3306,Z7367,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5107 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5716,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z6730 u4 4) u6 6),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3688,(R Z7716 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4232,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5312,Z1128,Z1128⟩,⟨(R u104 Z1954 104),(R (R Z5866 u60 60) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2797,(R (R Z6895 u6 6) u7 7),Z2797,Z2797⟩⟩,⟨⟨Z478,(R (R Z4682 u60 60) u124 124),Z478,Z478⟩,⟨Z1349,Z5459,Z1349,Z1349⟩,⟨Z2235,(R Z6154 u7 7),Z2235,Z2235⟩,⟨Z3051,(R Z7143 u7 7),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z584 16),Z5007,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1486 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z6564,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3430,Z7495,Z3430,Z3430⟩⟩,⟨⟨Z929,Z5146,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5740 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z6757 u4 4) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3756,Z7761,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z187,(R Z4354 u120 120),Z187,Z187⟩,⟨Z1193,(R (R Z5337 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u104 Z2067 104),(R Z5976 u4 4),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u24 Z2853 24),(R Z6992 u6 6),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z504,Z4907,Z504,Z504⟩,⟨Z1383,(R Z5504 u120 120),Z1383,Z1383⟩,⟨Z2260,Z6256,Z2260,Z2260⟩,⟨Z3199,Z7217,Z3199,Z3199⟩⟩,⟨⟨Z671,(R Z5052 u120 120),Z671,Z671⟩,⟨(R u29 Z1504 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2448 16),(R Z6640 u108 108),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3505,Z7559,Z3505,Z3505⟩⟩,⟨⟨Z970,(R (R (R Z5187 u60 60) u120 120) u124 124),Z970,Z970⟩,⟨Z1759,(R Z5767 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2615 113),(R (R Z6811 u4 4) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3830,Z7794,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,(R (R Z5244 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1821,(R Z5821 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z6853 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,Z4534,Z293,Z293⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5400 u60 60) u124 124),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2172,(R (R Z6030 u6 6) u7 7),Z2172,Z2172⟩,⟨Z2989,(R (R Z7061 u7 7) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z542,(R (R Z4949 u60 60) u124 124),Z542,Z542⟩,⟨Z1414,(R (R Z5539 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3267,(R Z7313 u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5082,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1564 29),(R Z5685 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6712,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3647,(R Z7690 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4176 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5849 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R Z6878 u4 4),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R Z4592 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5430,Z1329,Z1329⟩,⟨Z2209,(R Z6090 u6 6),Z2209,Z2209⟩,⟨Z3037,(R Z7126 u7 7),Z3037,Z3037⟩⟩,⟨⟨Z561,(R Z4983 u103 103),Z561,Z561⟩,⟨Z1453,(R (R Z5569 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2356 109),Z6524,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7381 u108 108),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z883,Z5114,Z883,Z883⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5723,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2550 113),(R (R Z6738 u4 4) u7 7),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4242 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z5321,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1963 104),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2831,(R Z6949 u6 6),Z2831,Z2831⟩⟩,⟨⟨Z489,(R (R Z4700 u60 60) u124 124),Z489,Z489⟩,⟨Z1354,(R (R Z5470 u60 60) u124 124),Z1354,Z1354⟩,⟨(R Z2239 u108 108),(R Z6168 u7 7),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7154 u7 7) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z605,(R (R Z5018 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6578,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3465,Z7517,Z3465,Z3465⟩⟩,⟨⟨Z933,Z5163,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5744 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6772 u4 4) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3763,(R Z7779 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z191,Z4362,Z191,Z191⟩,⟨(R Z1198 u88 88),Z5357,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,(R Z5990 u4 4),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R Z6999 u6 6),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z508,Z4914,Z508,Z508⟩,⟨Z1394,(R Z5513 u103 103),Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6274,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3209,Z7224,Z3209,Z3209⟩⟩,⟨⟨(R Z718 u80 80),Z5056,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5648 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6654,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3575,Z7588,Z3575,Z3575⟩⟩,⟨⟨Z983,(R (R Z5191 u60 60) u124 124),Z983,Z983⟩,⟨Z1763,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1763,Z1763⟩,⟨Z2628,(R Z6817 u4 4),Z2628,Z2628⟩,⟨Z3850,(R Z7821 u108 108),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1024,(R Z5260 u103 103),Z1024,Z1024⟩,⟨Z1847,(R Z5830 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R (R Z6864 u4 4) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4544 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),(R Z6052 u6 6),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2993 u124 124),(R Z7094 u7 7),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z546,(R Z4962 u120 120),Z546,Z546⟩,⟨(R Z1436 u60 60),(R Z5547 u120 120),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2328 109),Z6430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3274,Z7344,Z3274,Z3274⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5090,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1569 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R (R Z6718 u4 4) u6 6),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3672,(R Z7698 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R (R Z5854 u60 60) u124 124),Z1924,Z1924⟩,⟨(R Z2782 u120 120),(R Z6883 u4 4),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4636 u103 103) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,Z5438,Z1337,Z1337⟩,⟨Z2213,(R Z6120 u7 7),Z2213,Z2213⟩,⟨Z3043,(R Z7131 u7 7),Z3043,Z3043⟩⟩,⟨⟨Z565,(R Z4998 u120 120),Z565,Z565⟩,⟨(R Z1463 u124 124),Z5576,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,Z7390,Z3328,Z3328⟩⟩,⟨⟨Z907,(R (R Z5135 u60 60) u124 124),Z907,Z907⟩,⟨Z1645,(R (R Z5728 u103 103) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R (R Z6743 u4 4) u7 7),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3729,Z7740,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z5325,Z1146,Z1146⟩,⟨Z1967,(R (R Z5956 u4 4) u6 6),Z1967,Z1967⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6956 u6 6),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z496,(R Z4716 u120 120),Z496,Z496⟩,⟨Z1358,(R (R Z5491 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2244,(R Z6208 u108 108),Z2244,Z2244⟩,⟨Z3169,(R Z7160 u7 7),Z3169,Z3169⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5034 u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6588,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3491,(R Z7532 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z957,Z5172,Z957,Z957⟩,⟨Z1735,(R Z5748 u120 120),Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z6795 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3793,Z7783,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4412 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5368,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2116 109),(R (R Z6002 u4 4) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R (R Z7016 u6 6) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4920,Z512,Z512⟩,⟨Z1401,Z5522,Z1401,Z1401⟩,⟨(R u45 Z2303 45),Z6292,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3235,Z7242,Z3235,Z3235⟩⟩,⟨⟨Z722,(R Z5065 u103 103),Z722,Z722⟩,⟨(R u93 Z1530 93),Z5654,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6666,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3587,Z7596,Z3587,Z3587⟩⟩,⟨⟨Z988,(R (R Z5205 u60 60) u124 124),Z988,Z988⟩,⟨Z1788,(R Z5789 u103 103),Z1788,Z1788⟩,⟨Z2651,(R Z6834 u4 4),Z2651,Z2651⟩,⟨Z3857,(R Z7830 u108 108),Z3857,Z3857⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28303 ok28303)
