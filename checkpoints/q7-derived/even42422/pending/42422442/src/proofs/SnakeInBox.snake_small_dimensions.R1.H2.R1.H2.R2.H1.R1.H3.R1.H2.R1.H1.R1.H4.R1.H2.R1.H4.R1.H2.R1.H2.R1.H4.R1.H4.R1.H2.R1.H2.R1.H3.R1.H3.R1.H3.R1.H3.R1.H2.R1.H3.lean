import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s36111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 128105521160359) (lf 1135006073083625524) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371810785588483047582) (lf 1117004869049188428) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 1044936279022436408) (lf 7047258149) (lf 7047258149))) (node (node (lf 145140366778372) (lf 3391803) (lf 145140366778372) (lf 145140366778372)) (node (lf 25841409253391) (lf 109961632350236) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 9150503900445091135552) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 8707601867903835865096) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433429) (lf 698140415009931276) (lf 7852433429) (lf 7852433429)) (node (lf 66528305913909) (lf 9002839848374808018958) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777399822) (lf 774708756574732316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16711622825) (lf 139654889193596) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 738675561106538518) (lf 6241820701) (lf 6241820701)) (node (lf 8121147497) (lf 8560118003799113007142) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123400) (lf 1116998271643877440) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926090784102505085681668) (lf 7379508371979579588652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1130537660042870852) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 112160789856286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 9371954905720602493000) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980484269) (lf 9076842994153359736840) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777044239291965446) (lf 3359103) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667543) (lf 1130531059214909452) (lf 7986667543) (lf 7986667543)) (node (lf 136905641074869) (lf 7231952420594004721684) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 319523) (lf 954849988058832926) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 9150395795362336374814) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1130538756467507222) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238713) (lf 9003056039848619868208) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 1117004865827602499) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430052487) (lf 7379517380278345973806) (lf 14430052487) (lf 14430052487)) (node (lf 2023655) (lf 1130538761970434152) (lf 2023655) (lf 2023655))) (node (node (lf 918828892453707914) (lf 3211609) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953460911) (lf 14228455508) (lf 12953460911) (lf 12953460911)) (node (lf 61028331806735) (lf 129752774959212) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718383) (lf 6493992581253686394892) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659209) (lf 11543273516) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 117661166649416) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967253) (lf 828740405016592398) (lf 8120967253) (lf 8120967253)) (node (lf 113039213253971786519593014) (lf 8781397859094644441110) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125906229502117) (lf 139649252352126) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 819750800967778350) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 936839992360697894) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 8560226106682844512324) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577765) (lf 1135030262339436640) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 9298023803242437673012) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241449) (lf 7231754255613330292744) (lf 15638241449) (lf 15638241449))) (node (node (lf 783713206178758790) (lf 3539303) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 136350985551916) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469257216176) (lf 9002839847275296391180) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1269899) (lf 639043) (lf 1269899) (lf 1269899)) (node (lf 136901614297269) (lf 16912449614) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 792718756500865044) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 9002803831672416895012) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100616656707719) (lf 864786790463569966) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 900825489865244736) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 936845489918836784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8523849793)))) (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 128104984289445) (lf 1008906383028650038) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575609) (lf 1135023665605214292) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3350935) (lf 13490004101) (lf 13490004101)) (node (lf 91276186993368266130636814) (lf 117658213859356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 9298113881832055013440) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590572) (lf 8560081958509419560968) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295474325) (lf 3162487) (lf 14295474325) (lf 14295474325)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 792718755963994124) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434528969722038816768052) (lf 9076842997451894620174) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302685) (lf 1008895937198424092) (lf 1302685) (lf 1302685)) (node (lf 94905178124558540946620442) (lf 7379481341585722294300) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 1130500273559961622) (lf 15101305045) (lf 15101305045)) (node (lf 991349) (lf 8707908129171172032550) (lf 991349) (lf 991349)))) (node (node (node (lf 1089541) (lf 3293463) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1144019869408149568) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 7527091331768779194412) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1130531063778312272) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217674763) (lf 3539277) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781505959233624260750) (lf 123155906297886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 9150593979034708475980) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 9076870015751124008968) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282224791) (lf 3178881) (lf 12282224791) (lf 12282224791)) (node (lf 93694038668630720082395158) (lf 109964048269376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 1071933685383413772) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 9002839851673342902292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1466531) (lf 1116979577060089886) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 9298113863140357341214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 882795697320525860) (lf 6376054815) (lf 6376054815)) (node (lf 1121531563521933496) (lf 8560172056890246201400) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 136347495546947) (lf 33538124849165) (lf 33538124849165)) (node (lf 15436677254) (lf 7527172397661583638574) (lf 15436677254) (lf 15436677254)) (node (lf 13282196222757368004680) (lf 1130537662727225452) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 25840603750411) (lf 3359067) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953460905) (lf 16912810108) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644900102929465358) (lf 1130481580922486792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960233) (lf 6494001588452941152268) (lf 16040960233) (lf 16040960233))) (node (node (lf 12416376969) (lf 12080144436) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 139651399532616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549304248285167688) (lf 1044920335231418382) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 140204444672243) (lf 8560172038198548529174) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412490009117514285188) (lf 864785690951942188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 954858789789138990) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 1062940781927301158) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548160517701820) (lf 9003056050843736145988) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 1135043453861691459) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490495625) (lf 9150449851752004452406) (lf 13490495625) (lf 13490495625)) (node (lf 15638012073) (lf 9076428662987640897544) (lf 15638012073) (lf 15638012073))) (node (node (lf 10134659219) (lf 3260777) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 100067235512366) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 9003056020057410568204) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663780156267462668) (lf 14362632278) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639145) (lf 136353669906516) (lf 12416639145) (lf 12416639145)) (node (lf 2056403) (lf 1130511268542185492) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 8707691955289546227748) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322024707362447522) (lf 954858784151855150) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523341871) (lf 1135012670488936512) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 1062946279485440048) (lf 1876131) (lf 1876131)) (lf 8389599329)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716705222793) (lf 918839882200670272) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953526449) (lf 1144037461929738336) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 1130517868833275972) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 139648446742556) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 8560172030501967134728) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 828739305504964620) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320629) (lf 6493992585651732906004) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15101075615) (lf 810734798842003486) (lf 15101075615) (lf 15101075615)) (node (lf 1548443) (lf 9298113862040845713436) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 936833944711200790) (lf 16980353237) (lf 16980353237)) (node (lf 8121131065) (lf 7231952435987167510576) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 963880277192015939) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 7822338316140471222316) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012188368934) (lf 1130534362313244752) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 95118293049483) (lf 3539279) (lf 95118293049483) (lf 95118293049483)) (node (lf 167129056133164) (lf 11544100908) (lf 167129056133164) (lf 167129056133164)) (node (lf 121509793800333) (lf 1144050653250650190) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 7231790286609372577804) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429905047) (lf 10940022812) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1130538755796418572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 8707908119275567382548) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773348923200854310916) (lf 95668787241006) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575901) (lf 9372062969021915398174) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 9076680890955053170744) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 1117009263874179139) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 954858784151945262) (lf 5436416069) (lf 5436416069)) (node (lf 1621361843598311496) (lf 1130538762238869612) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 9961593105863866925062) (lf 3539291) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3557187603) (lf 100067101294636) (lf 3557187603) (lf 3557187603)) (node (lf 44535523156041) (lf 1130485978969063432) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927409) (lf 7674638245168773726220) (lf 16040927409) (lf 16040927409))) (node (node (lf 1515657) (lf 12885450816) (lf 1515657) (lf 1515657)) (node (lf 35737953558581) (lf 123158993305676) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 1071941932995690510) (lf 778315) (lf 778315)) (node (lf 140204444672215) (lf 6494001601647080685604) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10846928735012479320070) (lf 1008900885470511148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16980091053) (lf 1144009974139043886) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 1098969578946330662) (lf 827459) (lf 827459)) (node (lf 115457101795695841518534718) (lf 9076843033735778336848) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1144052852273938499) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 9150539923744552026166) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261412394) (lf 7231790284410349322248) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 29139004465171) (lf 3178861) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 11677581358) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1071941932593037320) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 6124994650483552600078) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 16643981347) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526453) (lf 136353804124246) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1130531059751780372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 8560226089090658467876) (lf 2039929) (lf 2039929))) (node (node (lf 97318121824421) (lf 864790095440904244) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575583) (lf 954873083440300104) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1098975076504469552) (lf 1990891) (lf 1990891)) (lf 1729451534465302592)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 954868679756505152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 680003) (lf 6641611587432091074604) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 98966650126366) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 7822338331533634011208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484325) (lf 8707800026287440527368) (lf 16980484325) (lf 16980484325))) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 112162400469046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 936833944040112140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 6789149498030877360148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1843393) (lf 864777994370547742) (lf 1843393) (lf 1843393)) (node (lf 1564827) (lf 7527046288075924013086) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1062934734277804054) (lf 16980353181) (lf 16980353181)) (node (lf 8121032761) (lf 7674728336952530599984) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 112161125417036) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878649892996) (lf 9298276000423524368428) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 12886278208) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 9298276029010826690656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718443) (lf 6124994649384040972300) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615985488007) (lf 1376291) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 139650862661696) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272585) (lf 747682759824424974) (lf 6510272585) (lf 6510272585)) (node (lf 69827109511223) (lf 6789140491931134230550) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125905692598437) (lf 123156577935456) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107765) (lf 900814494748966956) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 1130500274633703462) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 9003056044246666379320) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125925) (lf 1117010363385823299) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899512329) (lf 9372062977818008420398) (lf 4899512329) (lf 4899512329)) (node (lf 15638257833) (lf 5239505895649074839560) (lf 15638257833) (lf 15638257833))) (node (node (lf 86871016292486) (lf 3195235) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 11543363628) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791076936) (lf 792718755695558664) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15906513073) (lf 7231952416195958210572) (lf 15906513073) (lf 15906513073))) (node (node (lf 253979) (lf 13690830883) (lf 253979) (lf 253979)) (node (lf 1405189058262908980) (lf 14227767374) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810635) (lf 1107970730014720014) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 7231916400593078714404) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88859811120685952352403462) (lf 1144008871808360492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 900819992307105846) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 828759098861748272) (lf 843843) (lf 843843)) (node (lf 1148555359906676926) (lf 9076870068527682142312) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1188989884648439812) (lf 3211577) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941189316623) (lf 95667980976156) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 9298276005921082507318) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8559964864919107715080) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645083369476) (lf 3309933) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93089501971846011145191444) (lf 136351119769646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704933445) (lf 1130538755527983112) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 9002758783581515202574) (lf 2007157) (lf 2007157))) (node (node (lf 52228882882575) (lf 16912449603) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 1130534358286712852) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 9076734923155465437220) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101716705222823) (lf 954862082686738484) (lf 101716705222823) (lf 101716705222823)) (node (lf 17114325175) (lf 1144024267790205000) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 882806692436803640) (lf 1876069) (lf 1876069)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 1135006070465912884) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 138549740404814) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1130531062167699512) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520455) (lf 3473723) (lf 11342520455) (lf 11342520455)) (node (lf 61026049810471) (lf 112160655638556) (lf 61026049810471) (lf 61026049810471)) (node (lf 128656552321162) (lf 7896161332227578953792) (lf 128656552321162) (lf 128656552321162)) (node (lf 59930162339885) (lf 8707610875103090622472) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 117110136283283) (lf 3195253) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 109963242962996) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 8560172033800502018062) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572064459407374) (lf 783715955829489692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9150449853405433594024) (lf 774711505353801756) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 8389369933) (lf 747682760361295894) (lf 8389369933) (lf 8389369933)) (node (lf 66528440295481) (lf 8560172046994641551398) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335435) (lf 3162391) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034107016) (lf 1116998268757762112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1107993270875504708) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 10603839518) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 9298276015816687157320) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 8781713103371979554824) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424767508519) (lf 136351656640566) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 1062934733606715404) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 7674674278363839266836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 963859941058854942) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 747687708499165220) (lf 6510338079) (lf 6510338079)) (node (lf 136905708437736) (lf 9076861030542101807152) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1144026463994478659) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503908999) (lf 819750794927980590) (lf 15503908999) (lf 15503908999)) (node (lf 16577781927) (lf 1071986464089030764) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 3277145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766697) (lf 14362673238) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879407095882) (lf 698134917183275016) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140203773485231) (lf 6789140486433576091660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416376981) (lf 11678277678) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120868937) (lf 882790748645785614) (lf 8120868937) (lf 8120868937)) (node (lf 113039213253971786519461942) (lf 6789194535126662774806) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 125905692565637) (lf 139649252048963) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559213) (lf 900815594260594734) (lf 12953559213) (lf 12953559213)) (node (lf 794705) (lf 1130517866820010022) (lf 794705) (lf 794705)) (node (lf 1139548161054703836) (lf 8707800059272789360708) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 1135030259721961539) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028745) (lf 7527172400960118521908) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899561) (lf 8559919828922833928200) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3178857) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 1130511267736879112) (lf 15101206729) (lf 15101206729)) (node (lf 130857723101360) (lf 8560172032700990390284) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1286173) (lf 14228414548) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 17046683726) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 828747553519894548) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 9076590807967389319204) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127005875314855) (lf 900815593925050414) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 954868685393788992) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1130517867491098672) (lf 1892581) (lf 1892581)) (lf 8523817057)))) (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 1116992771199623222) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575601) (lf 1144030864859971668) (lf 12953575601) (lf 12953575601)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111941) (lf 3375425) (lf 110512261111941) (lf 110512261111941)) (node (lf 91277957943850287122169894) (lf 123155772080156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551710733) (lf 9150548936441364922432) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 7231952413996934955016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295408773) (lf 3252619) (lf 14295408773) (lf 14295408773)) (node (lf 134702591025301) (lf 117659824472116) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 792710508485935116) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 8781713106670514438158) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15100797085) (lf 1144000075715338268) (lf 15100797085) (lf 15100797085)) (node (lf 1564861) (lf 7822230220953321111580) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1130504671606538262) (lf 15101305037) (lf 15101305037)) (node (lf 8121131065) (lf 9076843010646034153510) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 872488965) (lf 3326231) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 1144019866924638272) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 9150404810258172526636) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1062963871671484496) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217674757) (lf 3359055) (lf 42334217674757) (lf 42334217674757)) (node (lf 1450033) (lf 136350046027806) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 9298167931624653324364) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 7231763265011608305676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429708439) (lf 3244417) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123407855654) (lf 112163071557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716439) (lf 1130534357749841932) (lf 16577716439) (lf 16577716439)) (node (lf 9298276040563618513076) (lf 8560172037099036901396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351717) (lf 1134993975838007326) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 9150593953745941037086) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 936838892849070116) (lf 8523604047) (lf 8523604047)) (node (lf 136905708339384) (lf 8707746009480191049784) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 138546787237955) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200129670) (lf 900815588220796974) (lf 126458200129670) (lf 126458200129670)) (node (lf 1621361843598311524) (lf 1108015258624950299) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 25840603750407) (lf 3391835) (lf 25840603750407) (lf 25840603750407)) (node (lf 864788446912544936) (lf 17047027838) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12322920488879407095822) (lf 698139315229851656) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16040960209) (lf 9076545758776975998988) (lf 16040960209) (lf 16040960209))) (node (node (lf 1220745) (lf 12215148598) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651826838) (lf 13690847308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956272712) (lf 1130531059349127182) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905775538391) (lf 8707908120375079010326) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8412526037914533249156) (lf 918828892922937388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 963865989043896366) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130533259983028262) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 8781713136357328388164) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 1144050655733727352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638077641) (lf 9371810780636921724982) (lf 15638077641) (lf 15638077641)) (node (lf 136904835670185) (lf 5534662808028219293704) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013707411) (lf 3309929) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 105564793733166) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 9076842996352382992396) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312397) (lf 14362001475) (lf 10537312397) (lf 10537312397)) (node (lf 136901614297257) (lf 138552693194836) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728667) (lf 936833944576983060) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 7674728330355460833316) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486285992611741450374) (lf 1116988373153112110) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 1144019869743693888) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 1130533260654116912) (lf 1925351) (lf 1925351)) (lf 8389599297)))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 128105521225897) (lf 105564055650368) (lf 128105521225897) (lf 128105521225897)) (node (lf 869299194305118384) (lf 1135043456814514296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 11275583518) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 9298276011418640646208) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 8707745983091911983112) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 1130504670935449612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 6789140490831622602772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1581213) (lf 819744752982736926) (lf 1581213) (lf 1581213)) (node (lf 2056381) (lf 783718704742776862) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 1130517865746268182) (lf 14832803997) (lf 14832803997)) (node (lf 991337) (lf 8560118009296671146032) (lf 991337) (lf 991337)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 1117002666804314179) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 8265060173910305767468) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1130537660848177232) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3178833) (lf 112710479093899) (lf 112710479093899)) (node (lf 167130062790702) (lf 11678318638) (lf 167130062790702) (lf 167130062790702)) (node (lf 130305886822541) (lf 1144052852273938510) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 8559955859918876213260) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615985488019) (lf 10469531676) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510272597) (lf 698140415144149006) (lf 6510272597) (lf 6510272597)) (node (lf 9298276040562678857908) (lf 9003056024455457079316) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773348927598900822020) (lf 105564391891008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389140541) (lf 9372080983420424912926) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 1071946881670430756) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 8560226100085774745656) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 1135023662652096579) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 963865983540903982) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361843598295112) (lf 1130537662861443182) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 7717953587) (lf 105564659515436) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412365) (lf 738675560167014408) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040730801) (lf 8560081960708442816524) (lf 16040730801) (lf 16040730801))) (node (node (lf 101165137297544) (lf 13422362659) (lf 101165137297544) (lf 101165137297544)) (node (lf 66524279136309) (lf 136353133035596) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608356753915930) (lf 1130534357884059662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672183) (lf 7674593222366639472676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10847144912193109418018) (lf 1116987276527599660) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16980091037) (lf 900818892795478068) (lf 16980091037) (lf 16980091037)) (node (lf 827427) (lf 1130537658029604902) (lf 827427) (lf 827427)) (node (lf 1148555360443678942) (lf 9076861048134287851600) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 86871887822876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 9150548930943806783542) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 8559955857719852957704) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 116559910174766) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8559964868217642598414) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414155484147122316) (lf 16644333688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136902151184565) (lf 138552827412566) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 1062934734143586324) (lf 1810525) (lf 1810525)) (node (lf 8121147509) (lf 8707800041680603316260) (lf 8121147509) (lf 8121147509))) (node (node (lf 101716168335525) (lf 864790088998453300) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114341567) (lf 1008916278968844360) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1130537658700693552) (lf 1925283) (lf 1925283)) (lf 3162371)))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 963875884313002048) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1613893) (lf 7379481350381815316524) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1071964473856475204) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3260741) (lf 11476770955) (lf 11476770955)) (node (lf 131404458746023) (lf 100066161770526) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 8265060189303468556360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 9002947931467330224136) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632915856606773254) (lf 3416479) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 12214452278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 1130517865075179532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028021) (lf 8560036929110215540756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 123158188507292) (lf 900809546275553310) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056383) (lf 783713201815928862) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130533258909286422) (lf 1826911) (lf 1826911)) (node (lf 136905775554793) (lf 8560172052492199690288) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 954875276826345539) (lf 59926672416811) (lf 59926672416811)) (node (lf 1026937276696404100) (lf 9372062976718496792620) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 3539285) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702701) (lf 13423149128) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 9372063005305799114848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 6789077436038792790028) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782210711) (lf 1376419) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967255) (lf 1130494775464869902) (lf 8120967255) (lf 8120967255)) (node (lf 66528440148023) (lf 7674584207470803320854) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517145063557) (lf 136350717468792) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 918828893258481708) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 1130504672680280102) (lf 17114587295) (lf 17114587295)) (node (lf 2072701) (lf 9076843020541638803512) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 1135024762163740739) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 9372080992216517935150) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 5534653800828964536328) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95667109314694) (lf 3228003) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 116559775957036) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791060552) (lf 1130500272620437512) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15638077617) (lf 7674674273965792755724) (lf 15638077617) (lf 15638077617))) (node (node (lf 1286299) (lf 13691543628) (lf 1286299) (lf 1286299)) (node (lf 1405189058732695606) (lf 14362001486) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056413) (lf 738675560972320788) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 7674638258362913259556) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100617059377319) (lf 810743594935025710) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 954863187835650102) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 1130504673351368752) (lf 843811) (lf 843811)) (node (lf 9408965512754617893054) (lf 9076897090125446414440) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188989884648439812) (lf 3277113) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 98966515908636) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 9372062982216054931510) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 8707538817509052563464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537312403) (lf 3162479) (lf 10537312403) (lf 10537312403)) (node (lf 93091568025198314593337380) (lf 138550143057966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 698136016963354636) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415221) (lf 6789194530728616263694) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551816850382935736334) (lf 17046986878) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953526441) (lf 139653010145376) (lf 12953526441) (lf 12953526441)) (node (lf 6510321693) (lf 1098963531162615828) (lf 6510321693) (lf 6510321693)) (node (lf 8121147497) (lf 8707908128071660404772) (lf 8121147497) (lf 8121147497))) (node (node (lf 97318121824393) (lf 963869282075697204) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 112161460961356) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437)) (lf 3260675))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 1144013269854871604) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362543153) (lf 1008922876038611028) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 1062950677531951160) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004103) (lf 3506491) (lf 13490004103) (lf 13490004103)) (node (lf 34637770711055) (lf 10469621788) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 7231916385199915925512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312389) (lf 3277173) (lf 10537312389) (lf 10537312389)) (node (lf 134702859493557) (lf 112162266251316) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726246480931749908) (lf 747682759690207244) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434676557187077582389332) (lf 8707745986390446866446) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10671546511) (lf 864780749122306076) (lf 10671546511) (lf 10671546511)) (node (lf 1007679) (lf 92369446354972) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 8121147449) (lf 8707745999584586399782) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1130538759554515012) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3440973) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 116558836432926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 9372062992111659581512) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 9003074032256896827400) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508503) (lf 138550679928886) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 1130533258238197772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 8560117993903508357140) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 963857187447791646) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 9371765731446508404766) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 792723704772952100) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933496) (lf 9076897059339120836656) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 116553870327875) (lf 59926672416805) (lf 59926672416805)) (node (lf 15436792008) (lf 9371765740242601426990) (lf 15436792008) (lf 15436792008)) (node (lf 1892519) (lf 1130534364192292972) (lf 1892519) (lf 1892519))) (node (node (lf 918828892453707908) (lf 3293529) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686313) (lf 15033761888) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720623630) (lf 1130480481410842632) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 140203773452463) (lf 7674584201973245181964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237129) (lf 11677491246) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967241) (lf 1130511268139532302) (lf 8120967241) (lf 8120967241)) (node (lf 113038991888536552793096246) (lf 7231952421693516349462) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 6641602578041397330052) (lf 783720904101576748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559197) (lf 918829992770109486) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 1044926383417786406) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054703804) (lf 9002947964452679057476) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1144037461594194016) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399365) (lf 900818886755680308) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 8707493781512778776584) (lf 16712016073) (lf 16712016073))) (node (node (lf 1543675923) (lf 3211625) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 936833943771676680) (lf 123159329734856) (lf 123159329734856)) (node (lf 130857454665904) (lf 8707745985290935238668) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10478164998020038606868) (lf 14227767363) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 117661971955796) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130504671472320532) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 7231952429390097743908) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 900815587818102830) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341879) (lf 1008911880922333248) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 1044931880975925296) (lf 1925349) (lf 1925349)) (lf 8523817025)))) (node (node (node (node (lf 548871) (lf 3211529) (lf 548871) (lf 548871)) (node (lf 128105521160357) (lf 1135007169977540662) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953559225) (lf 1117015864165466208) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 1130538758749208632) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490266249) (lf 3408193) (lf 13490266249) (lf 13490266249)) (node (lf 91277957943850287122169870) (lf 136349911810076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140421) (lf 9150593972437638709312) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484331) (lf 7674674271766769500168) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295670933) (lf 3277175) (lf 14295670933) (lf 14295670933)) (node (lf 134702859460757) (lf 123157382692916) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 1130500272888872972) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 9076861011850404134926) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1581215) (lf 92369916772382) (lf 1581215) (lf 1581215)) (node (lf 1548467) (lf 7822320292945868685340) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 882790749182656534) (lf 16980386013) (lf 16980386013)) (node (lf 8121131113) (lf 9076861025044543668262) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 109956397858883) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1130533262801600592) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3408207) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 138549069316126) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 9371954907919625748556) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 8559928838321111941132) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 11275624515) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 12885540928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 1130537656284774412) (lf 14967038103) (lf 14967038103)) (node (lf 9298276040563618382004) (lf 8707745989688981749780) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 29140078338053) (lf 1144001175226966046) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 9298167906335885885470) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1130517866685792292) (lf 6375989279) (lf 6375989279)) (node (lf 136905574121656) (lf 8781532985775163473976) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 963886874261880899) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15436791942) (lf 7822320302841473335342) (lf 15436791942) (lf 15436791942)) (node (lf 1621353597059760200) (lf 1108015261108060268) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43433863667727) (lf 3473755) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339945998) (lf 1130484879457419272) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040960177) (lf 6789194529629104635916) (lf 16040960177) (lf 16040960177))) (node (node (lf 1515669) (lf 12214362166) (lf 1515669) (lf 1515669)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956256328) (lf 1062934733740933134) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 136905775538359) (lf 8781695096670051434518) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8412526040113556504708) (lf 94568939372588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 1008901985317683246) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1071947981182058534) (lf 876645) (lf 876645)) (node (lf 2089087) (lf 9076861041537218084932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3391797) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1144050653250650179) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399305) (lf 7896107283534492270646) (lf 14027399305) (lf 14027399305)) (node (lf 9150634525732254580904) (lf 8707502788712033533960) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 109962840309806) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 1062934733338279944) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 9076861010750892507148) (lf 16577896691) (lf 16577896691))) (node (node (lf 12684861581) (lf 15033720928) (lf 12684861581) (lf 12684861581)) (node (lf 16711622839) (lf 139652204838996) (lf 16711622839) (lf 16711622839)) (node (lf 2056395) (lf 1130517865612050452) (lf 2056395) (lf 2056395)) (node (lf 9150697582724241866934) (lf 8560172045895129923620) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322021408760414342) (lf 1135002771931029550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 918844286421270600) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1071953478740197424) (lf 1990887) (lf 1990887)) (lf 8389402689)))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1138821) (lf 1138821)) (node (lf 128104984289417) (lf 105558351306816) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 1144050656069271672) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1130531062973005892) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221927) (lf 94568603549726) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 9372062987713613070400) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 9002893888271801679880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 882790748511567884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 7674584206371291693076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1843357) (lf 819741998096760862) (lf 1843357) (lf 1843357)) (node (lf 1564851) (lf 900812295054622750) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1044920335768289302) (lf 16980353229) (lf 16980353229)) (node (lf 8121032761) (lf 8707691961886615994416) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1135017065582231619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276964864197) (lf 9150503889449974857772) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577798375) (lf 1130538760359821392) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3244369) (lf 112711552835723) (lf 112711552835723)) (node (lf 167130062790700) (lf 12080971828) (lf 167130062790700) (lf 167130062790700)) (node (lf 8707854109071898132676) (lf 9298276022413756923988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182190) (lf 8781316788803793485836) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118208171532435) (lf 10940039198) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 136352327729216) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167561) (lf 1130485979371716622) (lf 5839167561) (lf 5839167561)) (node (lf 2023543) (lf 9076861015148939018260) (lf 2023543) (lf 2023543))) (node (node (lf 99517413531813) (lf 109962438402120) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 783720904437121068) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1098968479434702884) (lf 15101321375) (lf 15101321375)) (node (lf 2089211) (lf 8707800052675719594040) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 1144030862041055299) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 9150548926545760272430) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 1130538762373087342) (lf 16712016103) (lf 16712016103))) (node (node (lf 96217938911367) (lf 3514795) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691405331) (lf 109962706092076) (lf 3691405331) (lf 3691405331)) (node (lf 1513254010252525640) (lf 747682759421771784) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906709713) (lf 8707655913298387664908) (lf 15906709713) (lf 15906709713))) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 138552156323916) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827037) (lf 1098963530759962638) (lf 1827037) (lf 1827037)) (node (lf 136905775440087) (lf 9076545771971115532324) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10847144907794593103878) (lf 1116987273641484332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9298023808193998979228) (lf 954862088324022324) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876647) (lf 1107976778201088038) (lf 876647) (lf 876647)) (node (lf 1148555360443678910) (lf 9003074085033454960744) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 11275567132) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 9150593966940080570422) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8707529810309797806088) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 3244397) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 117659421818926) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089988771796639890) (lf 1098963530357309448) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16309182643) (lf 7674584203072756809742) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 16643981379) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 139652339056726) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 1130533258775068692) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 8781587017975575740452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 92919941079177) (lf 918833285130903604) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292335) (lf 1117002670025932872) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1107982275759226928) (lf 1990819) (lf 1990819)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 963875879145463872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1130534361507938372) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 105563719991326) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 9150539933640156676168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 9076734907762302648328) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777031044682629126) (lf 3506557) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 6789194534027151147028) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1335331) (lf 900806791725080606) (lf 1335331) (lf 1335331)) (node (lf 1466539) (lf 7379508364282998194206) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130534358420930582) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554745) (lf 8707746005082144538672) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 963882476215304259) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276964839556) (lf 9372080991117006307372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1958119) (lf 1130534363923857512) (lf 1958119) (lf 1958119))) (node (node (lf 918820095354028164) (lf 3424599) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106114751783081) (lf 13691584588) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707854107422429315212) (lf 9372081019704308629600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 7231799293808627335180) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551422750854) (lf 1376323) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 13422411848) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885321) (lf 792718756098211854) (lf 8120885321) (lf 8120885321)) (node (lf 69826975031351) (lf 7674593214670058078230) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905424130181) (lf 138549740724348) (lf 125905424130181) (lf 125905424130181)) (node (lf 8389107757) (lf 94569274916908) (lf 8389107757) (lf 8389107757)) (node (lf 1144037465621446814) (lf 882796796832153638) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8389566573) (lf 9076861034940148318264) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1543626759) (lf 3375405) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511141) (lf 1144031961552699459) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047094345) (lf 7822284277342989189172) (lf 7047094345) (lf 7047094345)) (node (lf 16712016101) (lf 6124949611188743929864) (lf 16712016101) (lf 16712016101))) (node (node (lf 95668115988618) (lf 3309923) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 828747552714588168) (lf 123709085556937) (lf 123709085556937)) (node (lf 130857723298000) (lf 8560117989505461846028) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1302683) (lf 13690830915) (lf 1302683) (lf 1302683)) (node (lf 1405189058732695604) (lf 15033172046) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 8560081973902582349860) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96218610196615) (lf 819750794189783086) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592287) (lf 1008906383364194358) (lf 4362592287) (lf 4362592287)) (node (lf 876611) (lf 882802294390292528) (lf 876611) (lf 876611)) (node (lf 8523849849) (lf 9076870070726705397868) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1188989884648439812) (lf 3309881) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 34637904994319) (lf 100066027552796) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 8781325793804024987656) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 3211631) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433477) (lf 698139315498287116) (lf 7852433477) (lf 7852433477)) (node (lf 68727597867093) (lf 7231952417295469838350) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960965571011592206) (lf 17046683715) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 136902151184553) (lf 138555109113976) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241820749) (lf 1130537656821645332) (lf 6241820749) (lf 6241820749)) (node (lf 991351) (lf 9076861023945032040484) (lf 991351) (lf 991351))) (node (node (lf 128104984289447) (lf 1008905283517022260) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325167) (lf 954875282463555660) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 936849887965347896) (lf 7852597349) (lf 7852597349)) (lf 3293443))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 864791194952532022) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806208975238779568176) (lf 1117009267095699540) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 1130533261190987832) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342520453) (lf 3522875) (lf 11342520453) (lf 11342520453)) (node (lf 61026049777679) (lf 116558702215196) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788191944845590604) (lf 7674638242969750470664) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12147990677) (lf 3309941) (lf 12147990677) (lf 12147990677)) (node (lf 101716973625493) (lf 12080234548) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 1130494775330652172) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582258228) (lf 9003056021156922195982) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 8191210140077751713934) (lf 89620667285532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 7527046286976412385308) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 792718756635082774) (lf 8389369885) (lf 8389369885)) (node (lf 8121131113) (lf 9076734924254977064998) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 729663413244969092) (lf 3277079) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154485291) (lf 1135012667535679552) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 9371756731943835041836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 1044949473161969744) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715618958) (lf 117658348077086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 9298113888429124780108) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 9076861008551869251592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 65424633159703) (lf 139650191573046) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 1071941932861472780) (lf 16577650899) (lf 16577650899)) (node (lf 139104664330421) (lf 8707691946493453205524) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1400995) (lf 1008895937332641822) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 9150539910550412492830) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 828752501791981604) (lf 8523604055) (lf 8523604055)) (node (lf 136905708437688) (lf 7674728341350577111096) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 117653516173379) (lf 59926672416781) (lf 59926672416781)) (node (lf 14362935430) (lf 9371810776238875213870) (lf 14362935430) (lf 14362935430)) (node (lf 1908841) (lf 1099008061853302892) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3342681) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 16644374648) (lf 12953460909) (lf 12953460909)) (node (lf 12322920481182758551566) (lf 698136016694919176) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144045712696983726) (lf 9002749775282748817420) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1515671) (lf 12080930868) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054145634376) (lf 936833944174329870) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 113039213253971785714155574) (lf 8560117995003019984918) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 8412526040113757855906) (lf 810742495423397932) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980123837) (lf 95668786544686) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 1130531060959739942) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054572732) (lf 8707908145663846449220) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1122439) (lf 3178801) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1135043456478969976) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 7822338320538517733428) (lf 15638012101) (lf 15638012101)) (node (lf 16712016041) (lf 9002641686692668473352) (lf 16712016041) (lf 16712016041))) (node (node (lf 3422740499) (lf 3228009) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1130517864806744072) (lf 1728595) (lf 1728595)) (node (lf 129757943038128) (lf 8707800028486463782924) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10478164998020038606860) (lf 14362001443) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 136902151184567) (lf 123159530176596) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 882790749048438804) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 7674674287159932289060) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875364007) (lf 918829992434565166) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 1116998271979421760) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 1130531061630828592) (lf 1990885) (lf 1990885)) (lf 8523620417)))) (node (node (node (node (lf 155659) (lf 3227913) (lf 155659) (lf 155659)) (node (lf 128104447385737) (lf 1144014369366499382) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559217) (lf 1135030262674980960) (lf 12953559217) (lf 12953559217)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812293645844612) (lf 3506497) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524510375) (lf 138548935098396) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 9298167925027583557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 7674728314962298044424) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136348821) (lf 3342711) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 136351522422836) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 828747552983023628) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 8559964871516177481748) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1843359) (lf 783713201077731358) (lf 1843359) (lf 1843359)) (node (lf 1548459) (lf 9150539909450900865052) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 9076870032243798425638) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 954873077803057219) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 1071971070926241872) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3457359) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369129474381430828) (lf 139648580960286) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306960629957) (lf 1135043453861691470) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 6051198665889813790732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642887) (lf 10469269532) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730988573316399126) (lf 116561118134336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650839) (lf 1107970729880502284) (lf 16577650839) (lf 16577650839)) (node (lf 9150688575524852891828) (lf 8560226080294565445652) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10773132750418740527108) (lf 94569275613228) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575917) (lf 9298275992726942973982) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 1044925283906158628) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 9002893914660080746552) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 1008922875703066708) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9150485876150976970798) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 1108015258960576620) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9961448981879698046982) (lf 3490139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 698140414741495816) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 7231916387398939181068) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416360585) (lf 12886237248) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 1130533258372415502) (lf 1007709) (lf 1007709)) (node (lf 140204444672231) (lf 9076861016248450646038) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1368103) (lf 963864884029186092) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 1135002774884286510) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1130534359494672422) (lf 942181) (lf 942181)) (node (lf 8523800687) (lf 8707908152260916215888) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 1144052854756982908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012041) (lf 9150485880549023481910) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 9076437670186895654920) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3539307) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 112161863598126) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 1130533257969762312) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 6789068429939049660430) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 15033172035) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288703145) (lf 123159664394326) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 1044920335634071572) (lf 1663131) (lf 1663131)) (node (lf 9372058511608756486326) (lf 8707745998485074772004) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486322024707295297670) (lf 1144009971319988270) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 109962437705800) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1130534360165761072) (lf 1892515) (lf 1892515)) (lf 8120967233)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 954868685058244672) (lf 128105521160329) (lf 128105521160329)) (node (lf 614467) (lf 1144052855092527228) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1062957274601717828) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 3195205) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 95668115193886) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 9372081002112122585152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 8560226073697495678984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327047) (lf 3375485) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1130511268005314572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028069) (lf 8560027921910960783380) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15101075613) (lf 864780749256523806) (lf 15101075613) (lf 15101075613)) (node (lf 1564843) (lf 1008898686111711262) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1130531059885998102) (lf 14832738461) (lf 14832738461)) (node (lf 991289) (lf 9002839867066505691184) (lf 991289) (lf 991289)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 954875284611965060) (lf 9298077842039919706156) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908967) (lf 1062977065811017832) (lf 1908967) (lf 1908967))) (node (node (lf 95118293049477) (lf 3342673) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524526761) (lf 12215189558) (lf 97318524526761) (lf 97318524526761)) (node (lf 8117504253868195217548) (lf 9372062999808240975958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 9076464693983683182604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118209782145171) (lf 10603749406) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 138551351017536) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120885333) (lf 738675560569667598) (lf 8120885333) (lf 8120885333)) (node (lf 69827109511255) (lf 6493992586751244533782) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95119098552453) (lf 117659019165763) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 810742502201393196) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 792724804284579878) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 9076734934150581715000) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 1008923975214694486) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 9298276001523035996206) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 1130538762775740532) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 3162467) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791076940) (lf 1130494775062216712) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 15906709681) (lf 9002803818478277361676) (lf 15906709681) (lf 15906709681))) (node (node (lf 237595) (lf 13422362691) (lf 237595) (lf 237595)) (node (lf 66524816023605) (lf 139651667968076) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810643) (lf 1130537656418992142) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 6789194542823244169252) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10847144912192639614982) (lf 1135001675037114412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564735) (lf 1008905283852566580) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1130538757541249062) (lf 942183) (lf 942183)) (node (lf 1148555360443547838) (lf 9076861061328427384936) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 145136138895364) (lf 3178809) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941189349415) (lf 94568469331996) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476249731208) (lf 9298167919530025418806) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 7674521149379438624776) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046450943836164) (lf 3260781) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1130537656016338952) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 9002749776382260445198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 34636696838159) (lf 16912769148) (lf 34636696838159) (lf 34636696838159)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321741) (lf 1071941933398343700) (lf 6510321741) (lf 6510321741)) (node (lf 8121147509) (lf 9002947946860493013028) (lf 8121147509) (lf 8121147509))) (node (node (lf 128104447402149) (lf 98961281540148) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292319) (lf 1135017068535447624) (lf 12819292319) (lf 12819292319)) (node (lf 1089999768121016482) (lf 1130538758212337712) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 1008911880586788928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115943860034904130) (lf 7822203208151649861676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1098986071620747332) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 109961766567966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 9150593976835685220424) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 8707908112678497615880) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777044238822162438) (lf 3539325) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772796967) (lf 117659958689846) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151127) (lf 1044912087619141644) (lf 5839151127) (lf 5839151127)) (node (lf 136905641205941) (lf 9002803822876323872788) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 303139) (lf 954852741804097566) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 7822230222052832739358) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1130537656955863062) (lf 6510338127) (lf 6510338127)) (node (lf 136905775456441) (lf 9002893910262034235440) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 1008918477656555596) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909065) (lf 7084369475098456277038) (lf 15503909065) (lf 15503909065)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3178841) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702697) (lf 1376334) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898083468) (lf 9372081032898448162936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 8559964867118130970636) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237141) (lf 11544059948) (lf 1237141) (lf 1237141)) (node (lf 105015642742935) (lf 116561655005256) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256201) (lf 828747553117241358) (lf 6510256201) (lf 6510256201)) (node (lf 113039213253971786519593046) (lf 8560036930209727168534) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 99517413499013) (lf 138549740404803) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 954857690277511212) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 9076897063737167347768) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 1117015863829921888) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416009) (lf 9150449850652492824628) (lf 5436416009) (lf 5436416009)) (node (lf 15638241481) (lf 6493884492663606050824) (lf 15638241481) (lf 15638241481))) (node (node (lf 95668115988614) (lf 3342691) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308953267) (lf 123156845821996) (lf 16308953267) (lf 16308953267)) (node (lf 14027432137) (lf 1130504670667014152) (lf 14027432137) (lf 14027432137)) (node (lf 130857723297968) (lf 8707691942095406694412) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1269907) (lf 1335374) (lf 1269907) (lf 1269907)) (node (lf 12416639157) (lf 16643981390) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 8707655926492527198244) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005338443943) (lf 864786796906020910) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523358271) (lf 1116992774421282870) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 1130511270421233712) (lf 942147) (lf 942147)) (node (lf 8523849825) (lf 9076897092324469669996) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 145140366778374) (lf 3359035) (lf 145140366778374) (lf 145140366778374)) (node (lf 61026184060943) (lf 105563585773596) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 7674584199774221926408) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408787) (lf 3285391) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025196665124454420) (lf 100067638165556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704818709) (lf 1130484879725854732) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867061) (lf 8560117990604973473806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777399830) (lf 92369916755996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711688377) (lf 139654620758136) (lf 16711688377) (lf 16711688377)) (node (lf 8389369941) (lf 1107970730417373204) (lf 8389369941) (lf 8389369941)) (node (lf 8121147449) (lf 7231952430489609371686) (lf 8121147449) (lf 8121147449))) (node (node (lf 101716168335497) (lf 1116991671687995444) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114325151) (lf 1008918477992099916) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1130517868027969592) (lf 7047258181) (lf 7047258181)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p36111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c3a385d70e8545be31b875922db1e6c2258f7708ce3dac8b5c031226545a602c91671ed6105401884250846459427b84ff092a3de478a8ec50a42011c08f80e302d604428b3c467168945960188425226613dc7bb861121bd458e2338f6aa2c30684317832703ad457e31c9074a2bb204c469886b22ad456e2028f5aa2b307f413a8f5b22af1014159515583420c848a8c1d722a221428a9c27903a94546489880b00fd453e3378f74a29b1b447ba514b863a4526202835aa28f0a548345145809e054a8a1c7930c91447688e885aa27b44f403e51418c520c843cc910f216644e289fc80b00f944f640a888911da193289dc561096944e62fd864ea26f18ec3b785f10d8d44d613d81d4a2671054304913189fa1092897c13f1e2942be23490aea25b01cc81a512b89d614c2894c6ed0c3a17da893c14b1e29449627f8424a2470164890c11f000a01f288fc327221d447644488ed0c95446e017802b1d894466475807d222f234c409434b8c82019c225434986920e541a55115807e4382889c6110f4219b284fc19f213d444639482db0e59443e0d09102a21b068419181d721661942885c7d70d8d442642a881b9216206a883c1a103aa4416861807ca20718a403081d6a2031bb43ce876ca1ff0684072832103ae047c87ec85721f723fc413431b80da112218bc31b071a0c5a80bc073202d04ae09585b90a6143e608485930a29303e60787ed0fce305a607cc0f0fc2304287bc55b0aaa0fe43eb50f58ea641c2399c1a300920712396c7330bce1cb23ecc39307161f62879c4dd0b1612fa430c90110c1322637f8701191143c631081cca1df14242b850ed813202ea875c6ed0e550cde376861d0e550cce19b8333075143a61fb83fb03dd040631081cd0202043c01380b30879439e1fa83429e0317d40134effa1ce3bfc3c68f00a1cf1e643c88f06a1cb222447641b1833e00d412581b0a1c7026406b50e1813202fa86fc6ed0e5d43760d290db8c8607ba86cc5890b1610f2443c3891126221a43ac91110e9435e04c80bca1ab05840ad80bca1a713b437b50d1922a240a867c09901b143360d3822b004d432e19181d69f7f1e343cc8fbe920b212c47f8904a1930b5c1d450c787220e8c13450c5834a18fc2fb50c381be202a860c3910ae142fe85f8b110dfa2c2285fc6ff0e022daa85ec07b108f211c85dc915101942e64738869921621a285bc64d216b0754859c0df11c5219e4898866a0cb007483250b184520a7a45cc911117142be022843a8de717dc3db86f30ae142b6027843aa157004442289130fe542a620a8422a14f15742b784b6a14b067c0d850a18f6e4282851c4150bfe114c21150a18dde15c284fc2f10c0200e40d9509d8bfe115c327509b86b2214448988768e4f1c9c3e3509988f615dc24c40c58b760ffc3ec40c18182005406250978b1e10a425b50958f6a16dc3b287d6a127403419d82a6a12305641f380cd0301423e33284df0dcd423639187130bed1f263da83f30b661f5c31d83c70b1a1f24845c673210542262d990878f6a0fcc3ec4803900620f2842c5950f91420e3d987c70f921bb430b85f6a1030b0436f507f8346010c30f83090416072a3fcc04f086d1fde00887f90fed41f633c8482a0f301c483c507b8f6a1d243eb855f0ded41e62978641089941de3098434a0eb069419c820103d941ce30081b0a0e30fe4806506f8f9e1ad2836c5070a1615c2835c5bf033541a60d2863903fa07aa833c6250ca1419601080d89fa3163c25d47a98e421ea25efc7ab17bd3ede7e88fb30f023eda7e8c7990f0a3f423edc7b50fb5418e474887b91fe21ea830c7ab0f9e31ea82fc1a300a2009a82ec4eb0ae1416e233884e920f1864257843c903f245440f48fb922623ea3ffc7ff120d41666a98d510ae1415e82788e4a0ab119422450538c42014421c505191a62272827c915108d413628e8548a097061406e504988d6213e31b84489003200442740a182c20282147c291051e0ea2461c8ff1185411e04f80d8a08b19141505043858240f2820c1b7004d40fe010813ca07b0fbc209503b898a3fb6402883e915f3fb445750398f6a1f6281bc7b503de18fc32187daa06b191422450338c8607b2818c1a503dd0b0e1e182c3205140be07f810b004d40b611482a4a057163c289502986f6104a813c645089940960d2864503dd408e44c88179216205a455c9231155208647f882091eb242c47a50218dda1ca280fd0110a8d24ae485892aa03b16341e6901b8f661f2280cc915112d405e32281ec917b23d44858898900b2014457485f9236217a401c8031179405644e88d31099404e1e18ffca023225c48a88c0a01f21bc4888830a01b1ed43ea500b8c9e402644b891511c9401e0ae816101b1401611482a0a007178c3b55001900e24727ffc1a703520ea27fec22904dd3fee23f85709ff30e3c1504ff7911a20be48d882e9feb06d41e4826890db246c436495592aa009a7f9c07108913fc616b822907920ea27f7c1570b0e059246bc61d0875224642280df9226214206ec0dd0036037a404c80911211fd63fa88d70bc13fb6480892490c724044314feb81d2009a7f4c4eb0a29246648d89189fcf222c41cc9231071210646a88409243248c4904fe5879209aa403c80710693f8e57080ad16a53f8633d83a30ae1) (ReplayFast.packedGroup 6 0x119c222518d834209e404090c303a1462e07284ff007603e28c4c5010a91454e0d09152a30f1bb43b45185805a01f28c1c6650f2e2b1a8c0c8110101456e30986111ed6456c7bb407f9ee201fc73f917f8c6e11bc224517d834a405a8bdd1650dd645663a2915910b5146e3ac83488a2f145c2ab851aa2f320ac44488c6a2ef00fc047517583aa0acc433c86710a145ce01d84ff01ca109408f9171912a208e4898822a07f40fc06b516f8c6e459a8b4c32103ad12c602584b0a2cf19942245165834245a28a8c7cf04f62f428a6c89709fe2454460854c8e0b19bc34546b583421b447ba862d050e19bc38281d90d6a0c743e6876aa293039408f50cb82ea433a7f5c0471fd541d60c280d890fb0a4c83447d58bde009a3a1c185219d1cfe02d807c8ba7183c0258467096312cc21c4423896212942b842918c5a45320f7c5270ae105be13a9106828709d406d407f9ee2050c2e985cf0b96108c3b887431ee645947bc81ef1ea6016c1488f670f423ddc31b807f0c1220547b5888908ce243c225851d0e7e1f3c0b7429180b60c8c8a841ef884607bc83a8f6683df459421180811026234c43e886b0c7206943b881ef1eb641a40fe829103da0c743ea835a83df18e40d290cb063a07bc13a9156a1971dc48a450bb8e9217da3a1c4230ee2174c2e785cb0c0618147bb8f6b0f361e847bc8f6701022054409888911a6243c42c886b08ce1d0c7a9805b21951d0e0d28639089614748b387448847174c2e590bb0e8645947bc90bb0c6e06948b886d71ece3d6c3c280811026234c43e886b0846455c1ad8275063a07ba8b2c5cb2176174c8b287439ea6016c3a151658c6e42ec0d286d71eb6459485d80811026234c435887d034a18dc211915704ea1e5c0f7831d06b542ee7b9860520b63daa83ac7a11eee18e483a8f3b2176456e02c9130a2b3222448748d9922a23642f0514f834a07b23ffc7ff113924264898908a28f18dc23386130cd944c6018912fa26641363a380788edb026406d47058dd21784368914e867b001408f41439ee2050c307833d0ee241347b387a11eee1c147a9805b00fe203440a89151112225c463876c8e0b18dc0d28704a09b0cf43b8860f0102203440a8813122a22244698897118e21648978f530342016c3b68f770f3645a47bc476d8c6e1db42338f6b082a00c4898476d88961db4826512f867a18dc0d2912f03da19ac224476d89ee1db2897c33d22b20694040881311a621f43b88637063a0d6c89781eb07ea1f567bc8dad080a3d6c8a38f750faa1f3c5655159834a020440988d310d6203448a88970c6e45bc8ac90da867b18dc19e8f7922b63d9c8b88f530342016c3178742a2e33de46d681a5040207b419a86c90faa3dd43e7877d1829456e19e8f790102204c469885922b63d4c8b6c1a100b645a631790caa2b7020440988d310d60cf47bc87850c6e06948ad9167863a40948acd15903d9020603f80010101456e40988d310fa108c1ad512f83fa456a19ec637067a3d4c02d807f101a204c48a88d3112e21648978f6718de42ea897d12f00b606840eb862d02dd0cf631b81a5067a45967b38201215b0cec0f6433da15a000402c80811e7620342978341122a225c19e50ad834a01fc40988d310d61e5c856901722b240928b1c40506b942b603f881311a621f44068915112e0c741ac82e522ce3dac20a91649207105401884248e8701fc40988d310b2075436486d722c63dd2382c20106da07b2211c6d722b505be3648f7482873dc47b9816f1ea6016c2118f6700fe203448a8903215a050c3cf87a11ef23ddc37587bd0e0a13dc27e85011ed61d0c78a4143901a245444b8142a15b203448a88970ee2050e856884f08ce3dac20a8031084a13fc6378f151ef20c9c0a18f3aa2c709ec7ad4c6f882a31ba856c05b03422034409891511a6225c42c81d70bb218bc7bc884f08ce3dac637c031084a44cc27f91651eee0c2c78a442380b618dc03f880d1026245446988971206216443e8797084631bc19083231e763de4297916c98df06840eb83590bae18bc7bc879b1eee1ef417a87051e2a13dc27e8f6b0e87119c30990ac8847108c02d807f101a245444b881311a621643cb887d0e863cec63783231ef214bc19e4c6f80b606840eb8a0b06b231bc31782e508ce3de48b28f6a8e87016c03f880d122a225c40988d30f2e202c489882310fa0c841ac82e522d1108e02d807f101a245444b881311a621643cb887d034218dc18e874303ae0d6479d85d90c5e0b947bc916f084645948b1512f863a0c8419e852f1e7505be31b81a502de3d9c83a82011e7607b402c831d067601fc7bc880b0a42244c411811f01ca053478a416f82de3dca3b6c4fd0a023dac8568f1482df05bc79d86370892119c7b580310102203448a8897082a109427f912e867f20bc41d416f834a05bc80b81fd1eb6409413a805922ba01fa19ec63708961db423386ed1ed645ac7bb416f834a18dc18e87970e863cec19e833f02de42ee7b58467089105be018816f01021d1e85d8896884704c4225416f9b5a36ac20a8031084a108c27f808109ee125478a88131d8a03a4469804710fa009c1ac809b05ca0ea40b781108e870c7402c807f101a2054409880b122a22244698913112e231c487887d10460d6c1ac82e522d245bc7bc85210a96)) (q (ReplayFast.packedGroup 6 0x21ba441c91b11051fee48d87fa9147246c451488592462212438c92310e1234647f890c916b242c45a47f392261fca338c8ef0ce118c647086308bc3237c2f048cd91ba1782465c8db0bc1154e4688552919323342a948859192154a441c8cb0aa50e2644283889103220c1c447fb91020e22008c7fb00211fce3f980108ffb1ff400850858c7a1112831c1a521d140ce0d190f0a04b1edc86941b18c0e06c23ecc5b30fb1405e3d990849ef316b484840ed82be03b237bc7b70ded08d60d382348fa71ed43e947d78f6a1f5a0f5c1a503d507a60d281e882e7056c0b941cd834607320e5c1a30395071e0d181c68393068c0e4467b8f7219ea3e3c7b30f8d1f163d987c48f871ecc3e142e383520b8a0e2c1a30389061e0ae81868f971ecc3e5434180de0d027bac64122f53dae037915e90fb01ac43e4f6787f24252062c7b501893d6e03990249ea712ac21c4f3b8276076c06e40059cfe0514002435b8c860d6a48ac45723210d6e376876e83af18a40d0903303ad09ce03281a503f60a4c0f54005a32e39fc002806506b619148ba426d84da0e3c13948d588d21122002d1970009233e2a9838911aa233a476c0610342452487e9102912f115c892485b80ce175628e8446800b39fc79d8f5300c200143148f6706b6113c2ea88971cfd0d6e79d8e7f000a3d9c3cc835b1ea6068431483212206216c44488c711da42743278f6b0bf211a485784f70a92225e28e852106963de21adce7f00ce1914224835b1cfe3d9c2348f6b000a17fc0d286451cfe019c0fd81eb052a3dd431287990c92225c472435b86b63d6a44bc915112e46948934f5ba33e39fa1adc0051ece3d6c0d287991cfe023423490171ed60c742ff840506b6418c32951a5807644928d1c067234318f4224519f80ce40d2258c61909613fc61fa8ff0906b20d41c488d591aa22128cec18501ad466e03281ff19394666444885aa32f054473f50b58342419c13d90b4a16f068413d90b6a32b42cc32651938ce617da8c8c03b213a40248925033a166193a1a0c1a5068240ca8bcc477089145a68bc811ea2b7069419d864303d107b60d281ed03d60cc41474c9d834a327289ac8eb1027234c4098080a24b10542ff9124a23700c403e50ef83f23b12872cff7080d436e28690ee884b105421250ad8342075a7bbc1a10c5245a27b8c06f034a0d0486d4e7f9ee239fa7b9c889102a02027b8c00508c602040028463102a22244768f711ee6172c3294f738ca200127b8c79300093b160d28ec49deb068489a4ec58672405a6d6c62922a536ae2ff8cb78c4a193264ec643215931be0399026904f439440a407f8bf61932002c07f089e3dc431b882718de018464e8f71000a1e7c7bc862f03420c9c3d08f770dd61dc42908745121a23fc42b81d6800b3dc431b807f089e001478a8e7e800b3dc431b807f089e001441344a5a18601da002c00518de016c64e8f710c6e01fc2278dad1b560c9c7bc84591ed6184c8a382131eb632dc009806d087610e477a858f04f2129422281ef8a5607ba252c4a509463b1488d8f7300ee091c890c8130562234c4354ff390b6178444488de800b01fc7b88005228e456a002cf71193a084c0028f5a90a318dc8ba40059ee218dc03f844f22423de400288279fe63cea002cc6f0342016c31781d710ae23fc41388511226202c2908004a24301fc2278f710c6e31bc02d81a122f63cec65b806d1dea09e40e8885110ae244c47f880b104e44828bdc0710a5e112a890c07f18de016c7b88637089e4482637cf710c6e01fc2278c6f1ea543fe03090fea247163c28a4c9d9ee218dc03f844f193a3c560338448993b32747a98f6700fe113c7b88e7f00b632dc00980711e760c848918f790c5e148422c909b21fe3dac7bb8f150c26143c21d5123996e007c00991231cfe3dc431b807f089e36b46d584591ed6184c21d84390b1e45ec293852b0e9615c423e85f6a2f73dc403f844f231d45d62278448a24739fc03f8f712246184c8adc4591ed5448e7b38e7f196e01c479d8c9d1ea60c8402d81a11ee218dc03f844f0cda08643688f750c5a075c4288857122623fc40588272243111428e8005823e001403b509b80b618bc3bc917a996f01fc227884f1ee132767b8863700fe31ce2278c6f80e61122479c91511e5243e30485030e1123f6191909b22c920664898818913b091c30284950e0921fe43382b0905709d415846b5834245d22ead0ff224d003e007811a8523248c43f838880ff3dc403f805500e601c40338f531e7639fc14885d50ee21e7c3d08f791eee0c9c31785210dd61d14486890f11fe2224408882b22411756148806d1dea019c73f80711e7601cc7a9863700aa004c2ea8f5b0426451c7b58c9d08821ad47bc83270a421b447ba877d0f9e31cc8388cb68d6b105436b8f730c0a31bc44e8897122a234c42988fd11ba1ad264ec2131b5a19b4889860f1eee3dcc3c487bd09fa328c64e85910f85175613c918d22b60204193880d102a204c7bc89151112234c4798897118e216443591530baa172c3168c6f1eea3dac23384390876121436484f705663dcc34387eb0fda1532148c07100ce01cc7a98e7f1ece01540368ef51e76448c190918d05223d6a8c7c6370889448e19081a10c6e075c4288857122623fc405882700fa448c018851d1ed6) (q (ReplayFast.packedGroup 6 0x18840e4401184223e348d68fdd03f601940a58f3500223bb401f808f08d211bc7e68fd70c4a17fc444901911ca4824324401184223e340fd917d063a01940a58f3521c63c340498033232e11b4491808f0a3a011402181311f9a3df47a78415033e01740728011023d465e1088f8d235a3f740a58f3521c63c347e984c1233e11a42378fcd1fae222424891a8a2ff097c0e4421184223f5c83fc06722fd177e23491f4842318a4108920121c63c3402f814b1e6a47fc7be80430bbe3ef43cc89151f9a18840e4825f1dda024c01981451e9e03948cb45dfa1c63c340a58f35240208448ff8f7d008618a402f81a120fe3f7c3c685010bfa24543278fcd11ca188486881c90396097c1728eed0e12024c01985df0fee03940a48f4ea3ff18a402f80390c0247fc84f88d31f7a08dc8a188e301be075413a920d88220b2a8ffc62920af413c10ac8e522850846900814b1e6a085410882071fae3ef47be8629213e415c8ff5201889e438c786805f02963cd49008fd70c52115c7e68067008a023c10882071f7a3df484f884501be075414391a11fb9480690092038db63f4a900c44f08ba3f5c8fcc067109d469e0a58f34a1c747e410a8fd721c63f3422b90e31f9a47e41038f7d042a3f5c10881fb234d438e8fc808d008a47e41038f7d042a3f5c8718eed006a18041088fbd03f63e349008f35232205047ef8f4f05e601840d988911eed48068fc82111f7a08547eb8799040e3df43009201213e413c472864aa3f3018c0a58f35241a3f5c9088fcd007647e40218f7d0c1a05447de82f10366212c410918b240547e6031808f089e47e2908c04508ea023a906d20d23e5483e3c98914a41b48040a58f350f3224547e68063008a482e234808ea3f3018c8fc8fd7042a11bc04751f9a3f24806311862904e63e328fcd0e3240247e47e9520180c611b4900808ea4131e648f9520183f608441038f7d1f1a3ef4300862924023cd484f904f240f23943ca864ea40305047a78061064246fa8d3cf8d0c523ef485b88e5209e427c79a808d02823d3c1a491a6a1c700fc8718fd3240207ec10882071f1a3df431492071f9a114c902520788ba18043148fbd0c9a2394474904f10f6427c79a846923223f7c7df814105e60d641908f4ea40300fc031808f240211a47e65201a4023df4031803f011e113c8fd92051f1a188c139520180c600fc047844f0132097c05f81c90bc610ac1398fcd23f63e32871c09900c648047ee8625007e11b404782071efa481c7e684ab222a435c15b818921c5481e22b9205807a180432688e52032413c85490a5090a08dc88a5203828a3d3a900c29701b547fe10882071f7a3df43cc86010c9d47f614b876ca3f718a485b88e511c6406406f88891e6a053c0a08fbd23963d3a8fcd1eb1dd947de2488abca3eb3f34786805f0c5205447de8799237e24541908f3502823d3a859c629216547ce0a88fbc90e721cc19644bf80b6461225cc4b90ab212fa210c03b084147c65b88b770a662da28f7c6a30dc147b614e863f206140de14e9036a3d743a485a425b804e035c16e83f7068d026e12d8677013547a64308880a3cf0b5c18851e58c921d1446888e8a3c70b7c81251e1846217da8efd0090ca547762908744a3b7239432451d984fe1ada8ebc50f087922ce31288b3116a23ec47386b70b9a192204dc09b046947568058888a04718140498037048e02bc81190a8a3a7123c85151a9a3521352210c4ff084147461fc83a8a39f16343e151cd8c7a11328e5c0611eed4726442882ca29b453444451c78b12144a859d0b31b5947168e08daca387162c25a51c181be46928dfc5ff0f32075a081c10301d946f62fe878f0c9d42d601b90b48c13182421251bb8bfa193245bc5ff12150d361c5834c89af135c068481d8c6a1e7c33644d789ae207445b4c538f32194a621cc530232310a8dcc20300ca023a8dbc55f0b91461e31a879b230d46d60d2863f229e009c8d9c2dd01d946c62e590a8a35f144c2b384b6a35b07ec0329072a35713fc59f51a9916a22628d3c321162d469647186538ca6172c328519783420c847bb81d710a617443fb51918a1e235a8bdc067088d244e3c18912a2bf16ec0c351278b661722892c47f0141004687d8010a21b0e741a651038342253485687fd10b143f624890a8a1e31fcc44a50e9a01242da859d0b3216d36b602f8daca1a718a40ea50b78bfe193285ac4912145426e3d686ed0f5542662fe878f0ca5425630c8438a127034488481d4a123157c28a5073852a40de31f81ea9fc3208400849238c8a112a48dc637089507b60fc81ec922718a4886491180b6441a080c1a3020124361fc9092921718a485b49018c5242d247fc6290ca123f602d88fc91df069481b48e18f723f8246fc0571b592376191909a91b7016c8a948d3833e41ca393c7b30e4d1f263e490889127134c84c416582ae05920bdc15902f506060ac81808f7f1ebc3df41af833e06ba0d9c19f0365059e0ab816682d3055c0b4441f882a107a210c4150841109e20a8426830705640c1417f82b205fa0bec15902f907660d081d883a306840e841d5834207520e9c1a103a51f463d887d09113115c8d248439126210a41bc893106d2076444881c902b222440a47fd91a61ff2462c8d3118920a64698828914f2404453486f9222) (ReplayFast.packedGroup 6 0x34404880931dda01cc8be81eb066a0a9411491ff02d6011c05d51ff9e1a08d47de80111d4e3f740078fa3234e037c89f8f8d0402015c8be831d0c7201cc7b58f4f10463cd407291fb823e47d628e844ca3e713047e980732091469e11a8fbd232e00447538057233b202c03b519780223a9c014802f005a3df479a9183841a1854246c307039508d60088ea7001e3e8c7ee82351dda1234014802f00623df47e686152306202c040844f08be3d4c7e9518380223a9c06f913f1f1a01cc82d513f8c5a236a5fac2f317e912360078fa31fba09fc0088ea700ae4574208423580223a9c0078fa31fba09fc02b802b01261044405881901a2130411a846b1fa5104600880771d4d08d60088ea7001e3e8c02b8fdd109e01cc03b8f8d101618b406f88da801f3f740088ea7046a003c776802b082207f47c6862d091a44fc7868287094a07528b9c071109d44fe0088ea717ee117c7e9448d9fba10440fe8f8d0c5a084c7de80111d4e003c776802b046a0254786848d227d441e24290698c1a42a2246c0df03aa21dc2464bf78c6e469a04ac62d005602525fac60b036513ee30690fc88231044901448d84ea412c7a7441188223f340078eed099e465a208d17308ce2aea131c10d0629097623e867a801f1b6c007423580223a9c02d80571f1a21f4786400f80223a9c7e9845f1fba003c0fe8f8d0c5a0044753805b04123df401782131f7a025c7868099046a01f440580df10ee3d3c034919c846b004475382751221003e7e9800f1f7a07b48c18aba83db004422f8ea6801f10447e991731ca239340078263046a3e3431c81ec846b00447538fd322e6003c12f8f7d005e08dc7ee805b0c5a01f40088ea700b600bc406880b209e037c85281af215a182c172831d1fbe1e841c1416f8c6e119c889400f801e0974147823502de3e32147c0111d4e00a401781c91ef909768b9800f0c22197c32e87c517c22fd43f58bf6801f0044753800f04ba3df4017816f051e3e320b7cfdd00223a9c02d862d02de0b2a04bc62d00b602561439106801f0eac0088ea7002600a40258049008e3f347be8f350c1a18dc0078f8d00b646e403e400f8c1a067c20a80111d4e392c727887d20d2453c7b58f0d04ea0c747a7805701ca01f4406880b2032413c3fb8823001e42a421281b3012e025408f85a902ee123427d82eb119d46e64069019023546a622c8fcca34f11ac18d51a5a0923f4c8cfc491084145ce0088ea708be480a12ec25d06060712865c4670871135e32281ea851f0044753887d1e1a015c7ee8235241a05b413a80bb01821b6c04884851fa613042e184d6846b18e47288e4d03db01cc0f641e984b6097c0e487330bc6179418081ed051e006c0f48235066a0ea212dc30304b542e6804864c90f300d412190a490ef018419090ac90b7187c0e5484b85ae0fd41a345df856242e432942658aaa14c210bc5e3089107fe09380ec801f017440c8823001e033a0fdc03d0c1a046c178889f100206ca0a1c24323fd046e27f8424802305140088fa31e9e07ec776803f02363c3402e806702863f5c23791b91236023c7c6851d042e09e47de832103a2215c87d9149234d050e03381ff0c4611240a88fbd0f32113c2348fcd0ca6239480c814284b709940e241ff80ce046c0ff851d04b6409c7c6425b8a3a096c8bd41ff9e9e07fc7c6814b1e6a43fc8f9425b889e177a0ffcf4f02363c3402e919f089e11a47e684150bfe02348be831d22e6469a0a1c889234d046e0fd8eed007e018c08d808f02863e34227846908de3f348fd8fd68287018c0fd8eed007e046c04c81a50c8a45f401381eb07ea0b740a88346823707ec7768f4f02363df40a1884b1f1a07fc1018fd7034a113c04c8063007e11a47e692050c4a3f748f6829d04b5212e227811b1efa11a42378fcd1fae18a4902414383f63bb48f9879700c600fc7a7811b1efa0264425887910ee21ec82780df11d2432c42d8fd704063e34030814303a1216e42d8f7ca197018c18e83211f1a46e48f68fd71fba1804312864a90973df4425831d21960c847eb82031f19432e1a78f7d00c600443238601043647b47ee86250c962394827885ba13e469a425c35905e2469a08dc09900c6082c0fa820f1f7a3e347eb80610c523ddc190879910ae037c87d88e3213a3f3482f80e32196046a0fdcf4f03f63c348d291f510b6018c05180111f463df4136803504862b548d48fcd23e601140a5834f1efa3cd407282f1159e06bc18b884b0c3a208421d84f701f1216e0a58f3502a23ef40fa820f1f1a3f5c314885b21fd47fe30690a5202a10928fac063014600447d1808f008a010c7e68f7d04da090c5dc91a988a2115c7e990491fad4696051808d08d211b47e68fd3232f12e48fb41fb83f63d3c0a58f3501ca00cc8f9808d012601748cb846f1fad465e3cc893d232e24e43f95197889e4692881c6390c2a3fc68a781eb03963fc40e450ab8c42072a0fdc1fb234d08461cb826e83f705440198f4f01ca00447d1809300ba3ef40fd8f7d00860844033808e84233ef47a781f5041e3e341a48fd7064218a488141fb8066028c0d5819f04860bc41368941215606ba008c2111f1a01940fd801123ea465c7e68457235147d67e9801104223e340fd806508ba11447eb92111f9946a636d8fd6a32f0114239808ea1c7)))) (q (q (ReplayFast.packedGroup 6 0x3dc048816301850d761828eed04fa191c25586e6860b000c31f807322ea3e8c0088ea7005601ec4069117209e23ac18186531efa07cc40d43038c0221e214dc62100a210f213ec0111d4e3f3422d8031242109060088ea7039e015c00186ad1c96393c7eb86690d9e198433381f704023f4c7be8fbd033e00bc2028411101a203c40891172032413c434887b17ea0ad41598fdf0472090c120827d1dda0a6c7e6841508aa183421281b3215213dc17282e7090e1cbc44386e90ce218c4466429b8096464479a82f102db1e5c1ae40eb9e1a32dc7d180030c7e03ac7eb86cf1fa6412c7de807303d61aec36083031efa440c7e6816d1dda09b414cc243156105b60018613218a3944726904b1f7a18fc039914f066207ac14d8299075209d48cb80111d4e069402b804b03da01ec407886905620acc11b840302da4694812908d060a0f528d2c61308ce10ea881c0111d4e412c7de919700ae115403d880d2032440c0a68f34a2070044753845524090c0e7288e4d000618fc8a7833103d60a6c14c83a91fa6185488191a5060601247e684b9038e3bb41e183d109222d5c5aa91f38fc22caa825c0111d4e015c202807300223a9c001863f1ca239340f58275056621ac88b8411005200bc8f940eb81d601cc001863f00223a9c224844f04b5176e88b833591d6194a12dd04b010103ae8be8fbd00223a9c001863f00ae3944726831d06720cd41988f4f01d609d414c81e50752096c01492131efa0124028804d1dda3f3479a8093082a116c2ff80e500f6203488b87f711d6176c3265213805200447538601089a112428e844f00f62034405904f104621e4776804722923cd212dcfbd00223a9c02b8449089e096c7be802f242301ec88b88eb23b31e4c329425b80223a9c12d83031dda07140f48237224103ae001863f01d544f601790578c0244f265bc003196e1b447eb4cb7800618fc7868cb718e60044753805703d23bb482b8f7d005e01f282bc0111d4e07c412f80490392188488d8fcc996f000c31f807322ea32dc7de904ba22e23ac6294fdd8be217943974cb780060a5431f81f901d701cc0f54003800603ac908400f8c02189482b887880073f74075800f1fae000c7be8601196d07a6015805700f5000e0f48f4f00223a9c7ee92131f1a016c07580031dda025478691d91016037c0078fd721a609d48255213a3b2445c47580eb1fba003c7eb8625216e19343288fcd0bf217f43cc80511fbe3ef418481f3039548260f98ec4a3b303ac88cc01101023a9a884c02b00f907a607580111d4e000c776802b00b207a403e481b8f323ef20f4d11711d6202c06f81e91efa0044753805901d63f740078fd70c4a193432890b70bf217f43cc8fcd1fbe3ef40288309039608140f98fa31dea3e321fdc2050612072a147c051087507a60088ea701d6000c7768fdd001e3f5c31286010c9a01640159118820300ac312913c81d7003c7eb801108c63a9a001c00f1fae0044753846300223a9c080800f1fae03ac7be860100063f743128011227a3a9a09ac4852151040602a805900ae3d3c3a18f0c81d7000c0088ea702023c3402b807d02023c347ee800f1fae1894405911701d623ec4758fa3216e19347e685cd0bf2476490684c11fa5040602481a30006003c7eb80111d4e0264036802701c6433c0ba81e900fa202c06f88230202147409a811d1e9d07a60088ea700b2016c7a78f8d026a409a080c06d01b6113413a8645241103ae0088ea700ae01240078fd71fba202c88b80df11d607a47c680d1850e434a001c00f1fae3f740088ea7000200a4001802f006200b47be8fcd1e6a188407581011e1a0fec12f828f03e23e3414380d12212434a1fdcfdd00223a9c7d1827f01a2206c407808082031884906809900da040412bc25f0dc1040608080ba81d748440088ea7005a3cd40188fcd005e3df4310920d1fa63f742608f0d013201b482f80eb01b6433c1fd800f1fae00a43128e511c9a193432885fd0ee23f7c287830f0e5a07341e882570751484600891351d4d48362328feaa413434c7c641e99fba003c7eb86251ca2393412f81f1039207a42fc861f1f7a193c3c78fdea0eb01a483a51ff8c2611c47f551a580a2440a831c04f23213fae0258f52846b126c45388c8801f08d40088ea71ca239340368bf71fa6003c000805900b63d3c7c6845f010220348ff90191f9a3fac7be91030092013477691a51e693fae5fb8fd300223a9c22f81a500da13ec9028eed1e6a02647f5400f846a01b44288fdd001e3e8c0088ea720c63cd401680771016037c77a8f8d101a406411a806d1ca239348ff8fcd234a3bb49028f7d0092440a902c0111d4e00b4901c60d023547fe036905aa0c708d45fb8fd300da004475381ed20c600c482d8fcca0c7003c7d18fdd046a2fdc7e9806d00223a9c03d880d1016203c80c80df10d23bd47c681a523fe3bb404c804720c6009c0748f4ea3ff47fc026804f1efa480627d8fcca3ff3944726884f08ce3f3427d91f39efa440e0fb9102a34f184c865506382263f740078fa31dea3e340d2823500da18dc04c8047234e40c40f5802705ba08041a3906301c13bd63168ef4a34f011c0078fa3046a09d4158823702d643b211ac00f1f463f740088ea71e1a015c13f82351f7a469c06f8819227e3e3431c820123e6) (ReplayFast.packedGroup 6 0x17440a38f4f01ca04743fb8175012203822edcfd7000618f4075806d22ea0044753827d1e6a00b42ed87468ca344d4329427d800603ac036863d1fae45d40088ea70102445c475814d0ca23ef4314879904fa3e32328c0111d4e000c075806d1fae18f48ba8081222e23ac0a68fbd0f3219420c2c06b23d901a60c28069207d1d1e008807d1d4d0ce6300802f101a202c82780df11a606cc86983b5044e1d1a14bc02f217a0c0a090c1ab0a5a03ac001801100da0484776809923fa087414e80da82433f5c001863d01d601b48ba80111d4e00bc0d5852d02420aac1818223043a21348f69117067201ec02c8f4e8243000c31e80eb00da45d40088ea702420926409884c8243000c0758fa30c7a01b48ba80111d4e09247c691810a5a03ac001806d23da0c7414b863d089a14740088ea71e76037487d8f4f02ea016409042499fae0044753802f11a608f412486010366000c07580c70d5a392c7278629232a1d1e314805b21a62204856452d81d6031c00186ad00223a9c7258e4f04263e3402d852d1efa00bc3a3806d00f62034405904f01be31cc728876d1dda3c347eb86290c02234c86990ad0366092411e8881859e0f84146886311013c3600180eb18e601b43b68eed0e8e004475382131f1a016c2968f7d005e01ec40690190c1211ac23392011fa539463a380111d4e000c07582131f1a016c2968f7d005e01ec406904f0c1239447768879060618347eb84671f99394663980eb00da1db265bc6290c021932639c74700223a9c00180eb04263e3402d852d1efa00bc03d880b01be203482790190c1209d414b90d303aa3e8c7eb85cb10f2119c8528eed1f9a08dc04c850b21523cd42428047017d221e1ff85bb0fad21762d987d68e8f03ac001844f0c1301b48d0452d800614b4304844f234118263048f3504823f7c0088ea7000603ac1098f8d00b614b48d087471fae17f4314878d226a193a3a3c0111d4e119c8988fcc8c1314b4001863d01d6113428e80111d4e084c7c6805b005a18247e687471fae2fdc7e9807d09fe204446185c30a8d1d1e0088ea7000603ac1098f8d00b61bc601691850e8e225a304c52d000618f4075844d0a3a46840088ea704263e3402d80510c42119c0e58fd7230a204488b88c311d618247ef830918a63ef2304c78d2311140e28186088a5b01b4075421380d640da075c213029a03aa0f6c6290f324272075cfbd0de200447538f0d00ae07b47e6803100f6202c06f80eb1f1a000c42e8f4f06423ddc8c6852d1fad217609f82128de3004475381ed235118c608a87f6850b1804017862900ae2034405904f01be234c0d988df21a642b416783b505020a14284c29110ba09420f6c5091dda1bc47eb91ff1fa607b431846f180223a9c2318631a23203ac7c680111d4e3c3402b880b01be31cc7eb862911be221c8568fa30c621bc47de4c739022230c2848eed0426013c00186330c2647fc7e981ed08ce464421d8fdf09ee111428e87890a91221e88b88eb01d63e340088ea70c52143623191428a13084c02780eb1f1a3c340088ea70a123f5c314850d23223f7c2fe84630f1a07a4413864e8a1b03ac7c680111d4e14247eb86291e1a113c0f4880b01be015c85686f10a1a3ef2378c0eb1f1a084c190813f1e9d14360758f8d00223a9c78685091fae18a40f4880b01be236c7d1911711d61bc2284c6130426000c319804f08ce10ec284850d0ac2213c222881b80e214c2286c2130c26013c233843b0a1a432c00180a30d9e12ea285c02d08b2046a109cf3500223a9c1098fbd01d63e340168f0d00ae206c2e5850b1fa601dc405911701be23ac8a98fa30006004475386d11fae118462941af85e206ba40dc81b1fa6142e79a80030da61b3c7d1850b1fad206e79a80111d4e084c7de80eb1f1a00b47868057000601dc407911710d223ac40d8fa30da23f5c314884788c2193240dc0eb1f1a3c3413c9156842700447538f35005a03ac7c682131fae18a42858fa308c612fc4069117203223ac44b8fcd0de31934318c5f90c0217f47be8fdf00a20fea147c621051d142e0758f8d00223a9c0168f0d00ae12946d6421380223a9c0168f0d00ae01dc0758f8d00223a9c2858f7d000600b47868057101a202c4079019209e037c45a863104263e8c8a985070b963f7c43c86111dda1bc422f86cf1fa51bc60088ea7005a046c7e6920d00963f4c86584850ce3170c26d46319016037c406901901d63e340088ea70a163df40018633005a3c3402b86311f46454c28385cb1fbe05bc8898fcd089e046a318c6d10005142e001850b0a5b1b447d1450b9e1a03ac7c680111d4e083430a802d00ae01dc406880b2032037c8a985cb0bb2142c0728f4f00e2213c227846702363f32285c81f00223a9c01680eb1f1a068478680570fee024c776804903960b9418480f90a023f7a283c60b05ee01dc42381b2890f01348c1435d83ee072a182c3a90de20b8a13ec653000618fc6394241809a187c18781ca81ef012c21b40eb80223a9c7868cb71f46015c075824106ba09f41828eed0096000c31f807322ea06940088ea71ca2393488c880d222e413c47586530f321e347de8fdf03e618747be843d033e00bc30088d309ee142c283850f0c9a08dc79a85d901ee038c07280271e9e02742b884118a5a113207bc81f0fee)) (q (ReplayFast.packedGroup 6 0x125481148458d9e0e441d1826f0ade157425d800509262b5a3fac8f920a242a2374c0d905491a263448051008a334a344cce1008636a2286c49515ad109e1d18399084e401c152442793960e441d1826f084e498c5cc8c1d0a1a334c34488671b451a262138c1d0a1a334c1c883a304de272c5cc926302c2057432290310d12203c434927724e91a260408029089e01dc02c8d810262248a286c50d07220e8c13789cb084e2e6433792630c0e06c442488f510d21a2415a926307220e8c1378565073240e43f08ae48a1b30741c883a304de272c2138b9924c615742b2856f0ad623840148d031986181c852884501be49ac2868d0500b63bd2286c66f1a06181c01490a5109223d4345904f11ca213488b88450a1a347431c820120621ba49378bf724e51ba66878d03033e00641c8839f009e184c67e83110bee0bc437489c718321fd431586b11a5e1d74613450d8c4a143293cc059229149ae1c883a304de05840ae926b176930761c883a304de272c2138b9924c630749338cfb04fe021c5da4c1d8aba15bc4e58045097a0e441d1826f084e2e64931816102ba30740d8884911ea21a444e927701ae350a93bc27f05613076022816102ba36a424a8c1d04fe49d606b8d369733498c6d98ab10c0e349c01481b11092213440b911720a22e640228cf10ade15942ae856b02c2057407580e120b12e6669380290ade15740ae84bd1c36125460e8b99215249d40438cf0a4eb15bc2b2855d0ad6115422d80af1c5e38ec0648bf720b1109e1c883a304de15bc0af855d02c2417c25e84271c36349c24a9261848e2b5a213c55d0ade05840af905f097a272c021802907220e8c137842724ee3454661860524ea34140f586230c72498468e5277848e2ac2213c04d008605840af905f005206ec93b8247084e338493c8dbd10cf09ec316805b0562219c0ea527982c2057c82f81f71c261894231913500fd109e123815b092a181444e8c1d170e308c47c827b20a242a421380f51aba332c0fb845b1add49de021816102be417c0148d151986181493a8d0503ee34743129260a4eb05840ae827b0c5a016c0ea8859222e0384939c0eb19f549ae13f80e119f5498e93592631a4549ae12182471b6149a6934827f04f23732934c56f0aca15742b58d3904f64162933c16102ba03824e5c391074609bc2b7815f0aba05849348de91a1249b46d2824b139612f401381a50bde499c4d749cb9b4a092c0af81611396124c24a8de11bba009c0d285e924d610e2938cdbd04f2350a936c15f02c249c2934d26902be05849368245048e340c938c1a3004d272e0af81611396009a937d26f0926123c68a526f9a321254707526d87220e8c137815f02c224fc013526b88e211cc10e89aea4d3057c0b08d23004e068c6d8824307220e8c137893ea4cf11242348467043949960af8161138a009a931c2451a0549860b0815f20be345401480431986116c32688eb24bf445c92ec16102ba03ac06c8cfa8e4f16441e68726a4b702b40b3525983b60da41105257821a0dd40a9469b8d1e1a6c2fb51a989a615dc05681671c9646a292ac6190c2e1442929c5b90eb204ec298525187a6166491d901b0e1a4922927c7b9249b19e42b8442d89be10b423b524b861e48e28d4c5772351492634c868d0bed1c5638a87250bed491e2f685e30e5d491623b86370899490e2b385610a6148fe15f923ea483164c38c923aa47f076c151523d8cea120a91dc3d30f8d47fe2cc91fea4630ebc1569230a473187c0e652378cce1eaa91ac36903c20862919c3fd054f1d442db87d685470a9c1cb82a2a463089c128522f89d2221290ec6c124511d963b2921ca45b0424289522b8b6648a61fe9038a44f163480d52258e060bf2911c4f301d948861e3901aa43f155c298521d82620d1a90dc5b7210d486630d81c8a42f0eec7288703106e247c9004509844e1422909c23905f10a36909828c838f186c0e352158ea61f5a909c84110c9484630f861b0f9548163469082a4031a142c187bea3ff0f4c80d42fb870e08e417d51fd8d8243d28f6c667044546a623d849aa34b1c6c3e341e583ca439a8cbc75d0ec6464634e86910bed46260da82d90621412e1e8904aa307158425d51818c3210ea8abc58d0f8d44660868514a20721d441e504b8b1a3df281fc61d087140de03582a49fbf13bc07641838b5a03340c14fd784d23f4e30d81ca9f9b041c18a4fbd88f613227d1c06b004d3e3604182229efb1a8480d4f779fda1322145c86305153d3e32084448a4703342d687b10d66132445688b1100a220c42189250306148c3e84f3ba03619f424d4f0d9e1a130a79ac4eb0a21126620d90530932028c1364f0d915e1f42776c3ef05493a9e167829085db0bb41294e51876a15f40568e4f81ea05a2725c8a7106531ce3208f149103187c0e34813890615c23a3c5150a22176e02790948ba301340e2452d83b60a7a13ec615038d05c603884468243183443c40eb80ae01da008c0470222056c0b885708007000c0758609002219a4296411da17a21e2008c52d01d6000c0088ea7023a015402c805b1e9e3e3431f829d1eb63cec226411d9fae09f479a85db02423df4001863d01d601b48ba80111d4e00b43a3911711d6202c41180df101a113428e852d0f323ef40f98f8d034218a4869864d04ea) (q (ReplayFast.packedGroup 6 0xd43008629029226d432789af11ca02b480c90a908d237723cec00f1bca02946ec8009033a1e74496c15f02c2009a3cec045008601046ee8da503f635820cec457184630a20a4c15b12fd0296684800f1bca00240a48c29028e361c1d1815f0722056c0b08027034606740d282691b4a36dc01a806102a2053466c821d1ac202044bf89af125a039440680a50fed05260078de5001215942b589cb183a36dc3ce8df5029214c451f844f124528fe4e58a3f170d05266fa814919b2118c0408827170d1e764e580292336190c66c84630f3a37745dd81471b0d30a6227845708ba37746f08c278c32181a60ecc1d08c6115c66c8c23808a377260ec6291396450c51fc8e511d6406488b8a3f0102336260cc53108991e7664e81f3010236944069019209e44cc21281b31be213dc17286170f3a437a5ddc05908c6272c01480190aca0e64028804f1b4a35848c2880d222e413c47581b305ee37c45c38df50f3a1bb419d91290ed619cc81c4b878c4e1e043274a3f808a01046ee88891ac1272e2ff86011bba01446d2487980a2013c6d2909f1ac121160af81611e01181e2548438801f057c0b0800f004e002449d86d503460e441d182690c0e34223eac7190f8d181e6f0815b0aca0e642ae86c90cce172481c85c3131227445328a5f015a1f7451f869f14c109260af81610fa9003e00486d5001e37741248cd908b200640048d091bc2429c24886370d92181c6f68de1072215941cc855d0cca172481c85c3195a32a43e787dd1bea481465546079bc215942ae85c90b86326a124c009001e37740208d611a1215742b584ff0a261b546f090a709222d320d8c6d50011003e0048467001d04763648dec801f011466c86d51bc2117c6f085650aba170c2e48b428013272c0048de91a12003c6ee804519b206c42278463023906c60228cd900a2369412481b0801f00246848de913961814007824b1b4a010c0268cd91ac2116414ec6710a1504764278de4801f15742b7841b097a00246848de9092a272c1c883a304de003c0268d610836181a007c55d0ade106c25e80091a1237a424a89cb00520e441d1826f001e014c0a68da5092a18140d88bbb109a088c82888512151003e6d280411ac2003c17881511bb1003e1c8839f170d00260048391074609bc4e5811d1c2e003c676804324c615742b784bd1a460a748d0846d15ae1244715429d8012272c0078ced008636c4931811d1c2e348c7218121109221a493b816fa00e3532007d00700120e441d1826f1396047470b80291a46003c6d8804d02de38dc22d8d731a9a015c378416f90a205bc40690191ae6385c0ad855d0ad6144c21084ff092238ac2358c2f015a2e32007c00f108a38da007c121109a445c22d81e900f6003c6a6805b1c86499c14e8dc8908b04844269051222e21440f484fb1a9a2fdc715411d80520144022804f24c636c46768d73023a05ba213c05900ed05be04080eb08be118c6a68e2b17ee38da08ecd23101a202c407904f01be21a48528303035e172c3058e371c0a391c0b782011b920ac402d915304ea499c6a6400993960e441d1826f0ade15742138009023a091c43c8045097a46842368844970f308c4e3c151062121e621388792341238604980ae90f3272c213800907220e8c137811d10f215bc2ae89c70836125425e88e0938f119467048e19396109c0048391074609bc930811c90f3091c1c883a304de15bc2b2855d0976339424985c90b8630ca422d26f15ad0476014856f0aba330c0228043008212f468a92631a0633f408e8d1d0d9e49bc67e8d150c0f15742b5851309fe30c208ec8d3109a414444b4009939600a400486071a3a17ec422811d24be2132422c02902be058482f804d1a2a33f444b889f102a4972338cf73113d181e00489cb0052057c0b090491a32181c82f8d1524de181422a90a9113222d433846078012272c01492631a06181c08e8849109a21a488b82b104ea499c939411da4c642946814009884e272c1c883a304de002408e884490d7401c6a4411d80520472286c49508b642a208ec56f0aba18f4224844f08ca12f408e90070a190476123811d04ea0ac40f4911710d51436123850d1a85047602b88e11c26047413c90d3218607a208ec0571c2636f42fd81eb03d2047488b8da911d607cc32987991bf121160048247139600a45c3849324de389c0288005060621244268869222e0ac413a926701d6351a004c845084e272c3038879109a445c4248817048e00a44e380af001201da5c3c24707220e8c137856f0aba12ec56b49c78052306423384930c0e21e442691170d9e03ac3048d46908b109c12389cb00520e441d1826f0ade057c2ae856b02c2271c60e884520be013430a81bb041a12f46138b87092a37e46de805b00ee202c06f91651c461bb43cd85130e5d2e1e1c8855d2036056c5c38c230aba15ac61480f50a2630c2614cc2307320e7c6b38d63185a30d439583530dda0d146144c2d8cd611646164c278aba15bc25e839102b615ac3e585191832308c5c38c3718621c0c07a8d7a983b091c2138391074609bc2b7855d183a1b3c25d800509262eea60ec247084e0e441d1826f0ade057c2ae816120be12f45dd8c198d9e49ba4e3c24707220e8c1378ab103ee271a5ccc16102ba0a7407049c7884e2116123884491c3) (ReplayFast.packedGroup 6 0x24b622b90491a392356298917a8c0f00240a1808b08e60a6404386068d1317a4013460782c2057c01380090286022c239800f07460e440ad83990346069413486cb0daa0a84933926924ca278c4c189e7105602b422b8d1c88e7186402284730c0d0a6649d83910746050c496804304d2235400786890082271c14c8cfc938f15ac2ae80410a26010c4e3882b08ae13fc0448bf0938f0e440ad839f177e2e0c07a89c7176d1a26020804300ea15742b586891ab6144c27f8ac091ab2354614808a91ab06c400788d5200e0e8c1cc82a509ad235671d83a307323714150827b156506c60d8808a8407021c013408b8116050c0d282030c7e057c0b0802701121122101c2030dc921ae68e82431b5d1ba664e8c188407050c04583a3073205840ae82030c721ba40f5482b98363452181c36d02621d641a3408ba00e0e441d1886b04d220ac0a1800f001230dc04592690d92235412189c5060621348288c7f216a49c263fc93f189127166a482791b8923566d182791a6d022e61b839907460a7c1c8886b04d2050c0ad808b0bde27144c180ad13ce2354853408b90560e641d1829f0286057c0b0808b004d31260af8161008a009a61bc39907460a7c4158143001e341467d827902be05840458943004d022e2b7855d008a12dc5778af1156613440458aec986b2cec54080ad15a930ce0458c1f94ea2af40568ab09837090c6d4486b90d6050a48dc1a30086009a435c04324d920ae8038dc11a32050c00783a302be0e441cc8161053e351c13c8943004e010c134800504862b32210c375043106be3648db28293401c82c414382860524007886b123633a42108e2708be34740b0815f20be36bc12181a5004e013c6b7802910563654040880d209e06bc0a38e009057191460d8427063a203c81888691055108600781490286246c674886b1c2605840af81a5004e00a468e8e27179236bc0268d6f092211542104c1b80b2039403c880b104647ea5e4c4551791246e00486c9123526d638686f6923721ac0a185650ad6416c4da82011d8a32742989245123526d642889b4978b116422f8e0e936b416c4358143001e0e442b283990aba213c4da86690cca104c2e484d704ea2f1468c8d0f080a170c5f24bc58732159481c856f0aba12dc5e2915d01012f162ae85650b9237f46fc84910b8632b465487e518fd26d6427856f0286157482d84b7001e330c6728ce1092233741c883990cca104c2028797190121ae435885110d6002436489b519aa050c661886b001e0e8c0af8391073205841508cf104f62f1482f846704d2334c1218c1a978b3394661856f0aba12dc6708491178a19a462449b5801e21ac00489b51a0a016c6198c1f186201ec40580df1dea1b246934c1f986626d4682805b001e057c0b0905f183e308c693807b21863bd2619c9b51a0a050c68c800f02be058422a8d1520be307c61184a51a4d26d643588511369307e43586c90011129602d84a51de926d6007814310d600244da86c90056057c0b089cb0346009c0268c1f00b601ec406880b2032037c77a8e2f1c36467c6bb4c1f939605840af81a3004e01346e08dbd1aba1244210c081101a406421049cb8056272c6e08dbd1b462f26090901509f5272e015805b00f62034405904f01be3bd46d981211c3526d682d886b8286052400783a302be0e440b08d1d19d2389c6e2886b1c26417c1348daf043a0a62435c05b0056124422a807b101a202c80c80df2152172c46d81d5136a35220a1c149001e30a40d88d1d1c7633a4015814310d6371402d8ef510a62164827911700f6113c0708d4913960924027804d1c2604846d7486b82be05840d28645004e013c0268e131b5e0484426911710d6272e8ba81e8828705240d88ce9001e34746148e3b0746057c1c8839902c2050c07082a51a9209fc5e4905f04d236bc12189cb17692f260a481b119d230a40a180e11a3a352471d8e13179240d46e24bc980ae116404a41439ade15742b584650a26003c68e844f08ca384c27f81431b5e056c040880d101e40644348421179202b45434bc982c2057c0d180271c76003c61992671a9209fc60f81b7179130ce415800e828700ac0a14c31805600c468a4c2d86c20c52448c89103a930a63658008984700bc0158d02983b0134925414980123074365814908c611746724c1d8292118c60e8149089e003c6618cf119a6090c181884910d249dc0708cc6983b05240af816120be118c22b8ce0977702b456640e187460e640b0815d01c2411418d4a3f81be237a4e5d035043926d613a926692ff401c6a148798be21aaa3cec2ad15a90526007815f02c205243ce8cc319c2417c6698303209e23948ec479d8f2619420a4c00f0f2617fc0af815b0292193c48a88e511d6406482791170102330c6658037024210948998cd309ee33d4026819d861e04420a4c14911ca194a0a4c62902be058480c904f1112194c47591170102330c66a8ccb02420694669804d004d029633990c4801f0024684800f1bca02946ec814919b200ac2318081101a445c80c904f11d61e640ce8ddd0bfe44cc0f6909d170e37c46db86230c4a37d430b86ed034a464c6f6419d82be058482f88791b4a009c30081a50c9e18a46db4149801e37940528dd90f32342400483a3072206743ce81a3034a09a46d28db70436))))) (q (q (q (ReplayFast.packedGroup 6 0x353408a8e17096a00c4061823704be37a413c912100f504560388d9900da35340338ced00aa04040fc8dc90012348c26783a3073205740fe811504be37a414f827917262f0c2208bcb023246320fecd4d1b3204040fc8dc90012348c02481fd1c6e18a48aa8e05040a37a413c88df10aa21644349117056201ec11b802d20660c1c6b941fd9b3235346e483a307320e7c2338209041a37a414f8e05068609e41908c40820313ec033810083f301cc0804115809215bc0ad855d02c2030c87184b48203002469181610092133c2ae856f02be02be82f84b521a9002605180af1a9a176400481fd1b91002608080af1a9a133c2b7855d014612ec0af8161022a38dc036800920be08248fb8e16822b0454676802b00b601ec4069019020202bc6a6815f02c242d470b806d20bd040608a8ced005602bc66081551b6207e471b84610c021ba46e4805b020201ec14b83388dd302bc6a680a303fb05840ae806b00120a4c06b41f99b6207e470b85d90746028c1c8827103f9176608a84fb88be33b20fec4cf0ade157405184bb02b6119c61a41f9822a33b401580af1a9a11545e484fb1bd2227c43e88150e7e372208ac0af18363532057c4cf0ade157405184bb02be0584049811519da07e42608e430c7a019c0fe84491c2e11bc01b84911c6e42d444c8817015e08dc2ec895b004d17660ad8c3283fb019c0228c4908d217a421c41f9822a33b4033811519da133c2b7855d014612ec0fc8e1709222d2a0fcc0a30746057c1c8815b02c2312482f8987147209c405689cc822b028c08a81f900e6003a0fcc11500ae133c2b7855d014612ec0fc8e43098207f42ec84cf0ade157405184bb02be05845fd84911c2e01cc82f45d981460e8c1c8815b04e22fec5c280ad177907f60f881fd1b62278c71b41f983f2381408a802b02be056c22f85d903e207f40f48db11c6e20343009019209e06cc27d8bf5213e0b9470b8e471ae6013c28781108c733dac31c85650ad601cc37441f9822a07e42b2856b1305176614a84d6822b117c0f490c30126015c6e485d91c8604546cc802b03d220344059019019e09e46f48819221e31fe3688e36903300ac267856f0aba028c25d83211c0a1b4471b90b51c2e206461b8db0903315742b5820500a2188414d87f387f6072c1838514822b3724015805708be07a4406880b20321fcc06f90ad063a04523f9c5cb0c5218bc71b8e4d1eea119c87e8e16822b015c0af815d00e204f4297800322ca04522ecc2870c5a13048494115828e3812067c1a11032037c0ea81d1019e176408a87f2986f11843149056985309e457748e18b5e060243fc8e10db221fa60dc063200d2efe5f28c110fca30325dbc9e716662ddc3f28b7a93cf279c59c87ef16fd279e3f387e3166923860ae89e707460e64470800f00d60a8406e4b839bc238bc77a8dc093cf21fc36c800f00aa004c1d188e107320a9436a815b0aba15ac0ae819b09c613840a8814d212a03842898c3113ce37946a48e3b1c2635bc13f84ff08b231324f3c3a307320a942b785650aba15ac2318079222e279c47590591b56350a4f3c46302ba2fbc5e180cd1729135e03984d693c711843008100938f1304693498380e6191487786e892ab3f8c546493d95962b243f08ab892732ab454e892d8fc22aba48dc15b02ba066a470c6cb10ff056c2b2855d02ba21262e4819a814f212456286c9001e01541c8815b073205740cd840308260dfc1b8814d02a22b1c55a80e1014e1e4c68e40a782b629d449e8939005601dc406880f10d2029c55e869f10a71fa456440a7815a029c15a87f701e23582424c5650aba1722303c15d15260e8c1cc82a5157e2acc0668d3d00e649a214cc3710825080e3648cf0836309ec43f8ef481c3003c07081b0828709d40a141b180da331a090c2370241050e0ae80dc81c3330c66c800f002601cc66a82790286080c6748dad10aa21a40d88ced01c20ac2101ccd9001e01cc0388399018e0e8c14f8cd504f2050c30381a1199e330c049805500260e4410180e10c1e2ed413482990395181e6678cd507320e7c66e834306422f0214cc2e50aba15ac24383091996145467a850101ca00cc4f48fe101f1080e0a18cd9001e01cc66a82790732031c1d1829f19860e441378ced048e2ed20a1ccd9001e01cc66a82790732031c1d1829f19860e440a1826f19da091c566414382863364007807319aa09e41cc80c707460a7c36486d519e233942608af08363091c15841438286003c0398cd519b233a46d688532032088410e83a300260e440a683751996222467084652066414c254826e8287003c0398cd519b233a46d6885510d2214c80c8221043a09e4661801319ca42d41588ce1046e1884090c3750399038611b82432432334a045c02d029a33f2007c08b0286003c0048473011a0a62007c0090286022c239829907220e8c0078269036e09240dc81a3108a181c34b85f6801f050c0af8161123600240a1808b08e60a64007815f02c20384415893f040503864968037001e050c045800908e6181c0d88955090a04841218849102e2384070495588ae41246d741b182be15ac0b0895515aa01044158243205646ac6ad40e18286022c0048473200e350c22b81b11a924684070492d8012050c04584731a2a340c4968d1502a2052c68781fb19f9) (ReplayFast.packedGroup 6 0x431c00780550242216488b807b050a0a1c5da81e91056116c43541e99bca116c6ee41218c5a3bd40ea82871a79022e007806d00e601c402a8075001207e411081210d960acc0458ded1bba36dc69e8de51a12116c04a408b83d2022c6a88d491a7222dc6a1408b8116202c88b80df11d60ad446f913f1c750ad66e28dcd1b5636f2159c465049107a6004844f049230c414281e908b636f46c688df10b2445c21341e9850a30c468e8d951b8a27140f442859a92116c6a1412180ea003c03981f904420e6403683a3053e01c402a828502420acc6a484611a8d0ace15984611b2234646e0802b012612aa159cd1d1b2a37144e2802b03d3024c26d412180da01c40398055024234746ca8d491b8a2714159412180aa01cc038806d01e604849348af103d234e46a88cfb005612920f4c08b0982202c51f8dcc81e7351c6c88d191b82022c015809304f203ca090c01f001219cc30d863d0bee01b4038807300aa048469c8d3319f618a4015807b1016445c06f88eb223e19346ac85fd0dda3552090c0550116203c43480090c36004c090815b0aca15740ae82b508062122045c07b03d2022a142c00f00da01cc038801f001236dc69e8de51a12361c6f086290056118404b81e91bda203440591170ce618f480c80df11d642d488f8ddd1bea44a48dd8df083f3003c03681f90c0d0926254905283f3002436580a682f31b2c6f04101809204020bbc3a30732456c81b8c9c82df014400841558ffe243a080c61b04ce0722078c05d229102a625690d48083310c5cd40358d4602ea008c2612431002601a80091c5604040208e1701e236c401e8035089e05bc03e816f03f235cc0788db1001238ac01a846b1c6e010470b860d007a067c20a844f19820e9c2b7815f02aa056c2b2856b02ba203480c904f084a42a40d988d309ee15f427c82e5076a044400880131a4608f424480ad01521fdc16890071a9a29cc0bb813f1b3105de0bb8179119d07e60048e2b006a11ac71b80411c2e113c378816f80aa015c0b740f18082385c01a844f001238ac0788043009a33b46b9846b1c6e0676338888881e300d40048e2b01e211ac71b40f1806a002471580f1020311b467640f18082385c2ff81a3006a113c0af815b02c200c401380550de235cc03e880d203210948b584f7033a391a067c61f07f501060048e2b08ca00d601a8455006a09240788e17006a004c0048e2b019e0104676802f005636c469186211ea5033e14280350106002471580f11c2e0404691809303f2372401a805519da13ec2ec880b019e0a1c3698e428bb300d402a807689f7002471580f11c2e0404691809303f2372401a80551bd212ae13c84da850b00d414281f9006a37240788e1700aa002471581011a46024c25584db819e4672255c15d1526033455f445580da3532159c02b03d2024c079c0cf101503c601a807301e637a46e480f1006a0e8c1cc806d1a9a0a7c13c8aec81e700d4079828580ce33b2079c0f31b9207e6039803481e700d407981f9049301c46cc40f381e203cc20d855d0ad608140a68d730a2613fc5f841f9822603c407981cf006a01541cc839f1c0a0d0c1908bd9237e082471b40f381e200d46d8860d00620154009815f02b601f44069019209e109408d81b309ee35cc172811081e3010422c8cec815f09e419080eb21860742020c067006b02bc71b80351c2e115c0fc8d23015e38dc01a8e1701e6401c6a680930bfe00dc20a855d0ade12f41d1839102b601046768c351502254c138804d037e35cc58180f501e2109402b90f0808303cc01a8e170aba15bc0fc84bd1a460e8c1c8815b0ad6010402185131ae609c427f8b8d193202b461740f3a00e057c0b091a101e6009a01ac15f02c200d40139007234203ce6a681a51b920e8c1cc8e4305520a1c4a1403583f2348c0b0815f20be36c40578e3702b601140278ced1ae6092421990071a9a118c02b8093006a067c0f4895715022cfc40680f30fed09260228ced074607e41c8816102be417c1388d23015e38dc0ad8463186908e656780ad160907e60578e37001238ac0808e172342390c0fc8029007e011c6768d7308b6225c31280091c5604048748e1683f302bc71b80091c56468472186250202385c2ff815f02b6058412480bb0672009c18d82371b92068c6a68db100be0a1c01e81f8822b227c40090a48203012c25590d4815f00248248e2a801304040048d23009602bc234806704921122057cced08be04040048d2300960ce46e48ced047204546a68057015e36c40178cc102aa01ec04b828518fe390a11ccced08be05840048d230202012c0ad83a3015e0e4413580c3090a36c46f481151a9a015c0178cc102aa0e6403d880d1016203c82780df10d222d426d83391b920a7c6d6915304f238dc2e581d105660ac423381b3059e0ebc1ec823917120a442bd882d02cd0ce60af8161034a01cc0134101899e15742b784b51c2e04546a680af1b620024691810121aa08dc01f8ced08aa015c0fec60d007a42f485241f99122429208ac0091a46133c08a8de9020205840ae806d0576035a08ac0af0012348c26783a307220aac13581018ade056c2ae8161018202ec02584b4815f002469184cf0ade057c2ae8161009202bc02a810103f237240048d230092133c2b7815b0aba0584033806d19da)) (q (ReplayFast.packedGroup 6 0x2e0c0189104805f056c0b08db31c3600bc0fe807b046e20340619019220d03ce0ad816101e608dc061848502da3bd442a8859116a445c26a807b098200c46a1416d9b4636f4017904d20d103ce0d88da303fa36f2057c09502860024045860f07460e6400780f302da0ce403690cb015e0a7c364926913962bc44e38cfa815f050c04a800f01e605b402a80090116183c1d18399067201c403690cb053e30c403d880d040205e46828d0119f602bc6874179873e0e641a1815d02f236f46c18d39082a12440498959154218c458c4179835e05e46c6819d1a6508060078009041a1b2430341af9bf234fc0cec491185105e61cc839f069e0c8405783431a86124458c40f380aa346419c807100da00ac6e08d9101e6351c0578dfc82db003c04a81430012022c1d1839902da0ce4036829f15da1b24934416da14e119c045414980d6433a09ac1f70201047600486d5011502560a18009012a117c22c8de1050a377204ac13500da34f40a183391b6e016c04580090292342404a811c829304d40a1833900da36dc02d808b00120fec03e880b01be048408e413582860ce46db805b011600240af815b02c2003c01383fb0ba6068c6ee8da50c1a116409a41438026003c02581431bba1164009800f008e050c6b080491b4a012c6ee808b02da05240fd8dd882db050c009800f0052022c0048db70d9237b404b84ad1a79052610086388287004c007808b0012050c36a805b0c6e0124023804b0052006400980090c1e2f140a4816d00f6202c06f8ef50d9235da0b6c04b178a016c8c2880d1016406406f8ef50a160124004860d035d05265e2805b0012359c6d49185094a141c4058e1b1c3e037c33985f70dda388c31788db12fd050e04580132092022c009800f0092050c0a4804b005206740bb8081101a204480c887b02da37e49018da682db004c007804b008e01240bc856b0aba144c0b68da909fe0e442b283990aba104c2e484050b8632120b6c2f1080a05b20bbc56b002600242b28176833b050c0ce417784023dac36481770a62409a0cec013001e01240238d5b0096359c306802902b602044069019209e41a48528485046e03020bcce0f1ad600140fd8dfc8293050c009800f0092011c02580291b7a35746d1860d237202020a1c01310a2022e0a184630286022c004844f096211647094143828606746e2805b011637940a48e13006200240ad8161053a004c03681791a9201ec6d7880d1016099c80c80df0186454c24291b0853b050c045815f02c20a746d781a30092009a14ec08b033a050c6e2805b0292384c018807b101a40643068179008e046c6b7419d8286022c0a48e130672011c0248d6f1b5e183414e41798292384c306803102b6058409ac07b03fa203411b9019026a030a0a4c009009612cc86a4143811601d4004815b02c2050c0a48029006200bc0168339084e11ac06184ab04ce39fa0a4c143011600240a4819d056a05e4004833900961b2c70742b58116052415a83390096012427d42b58116050c0a4819d0012057c0b082b520be12ac0028e2f1bc237043008296856b36f4803805b056a01ea255c61924190ad66ee9269056906760048427002643520a4c143011600240ce81490026015403680a91bc212ac6e04149833a050c004814902f31b2c6e0805b02f2029c80384ab9a8e441446f417982f200220a4c19d0bfe106c0a1808b029236dc6f0805b0956011c3788d60895702a40044149a00e49a40a4805700f60ad6405911701be23ac86982b4829334e40a4829780b6242a0cec08b0672011c0a18009226a06746b58dab0d9635da0a4c56f0aca15742b581488287022c0a182970026012c02380490956136c5cc84fb226a36ac0ce8d7689f736a43008e1b0c4a44d432644db80960124023800909f636a46b38d430c02015c03d880d222e413c47581b30c9a0bdc31386251c3e388c26d8e1a89f70124023867109f6203404044fba26a413c2ff842509ee002485b86530c4e1dc44448d5b1afe06cc17287011af6185c86f44db8ce61bb430b90c4895b057486744ab8102022c14b8049008e012c00c8143222e23ac25584ad00b630da256d11711d6203480c80091b7a0ad46ae86730c7a140c85b8dd10c4e185c6ea86ed0bed12ae6d48da3091317fc22ac6290c990a5e0a1808b0012057c0b083390912121425984ab095a01ec406880b2032037c22a90a31b5236f40d188df004e01b414b44ad82be058402a805b004e068c6d144ab8116050c244833900ea06ac10e84ad095601ea256c009096612144069117203223ac8518cb71b7912ae0af816100aa24ec0134489a1aa022a0a1c08b00ea00240ad8161005200c4017802d07f60ce42358619096610f4061823704ce356c6d1850f1b6a1e348e285df02860a5a235cda91ace186c0808267039a0c1c1104455890a12b42598de1214637721fdc15b02c20fea01ac15b02c200d405e4427895a12cc707429782b605846a182971a6d0fee0148031005e37746d282978966099c06141f9890a07a62ff90a8814f1b2c004408b801e01d4004807300da022c10e81e9014e181a0f4c075001e01cc045821d073201b41d1829f00aa004c00486cb050a07a46e28da31b6e34140fc8dbc850b119461341e9801e01540f48ded1c7636cc6938e1b03f3116c14b41e99846) (q (ReplayFast.packedGroup 6 0xcba656c44f0c9d32ae111821b00ca4372482c753110d16ee482870880d716ec1ff806a99530f346184c9b8cce1eb264cc68f04b9321635686dc99031c84086831698ff18ec3b74c518e6a1ab43e84819879220641884c4b8fca32e2624c67d0f89310e1a38129033530de38d856a975b1a8418f419d818a1ae40ce47db8d4247fa0c2c189175901ae03581850fb530ce255819a98631a7c80b4c2f8cd61eb2616c5570ace12f2614c6670dbd309e15d822907fa1b040fe89c50c864012611c4951f4d306e2aa918297f71a8c86b4bd98f7208b41d4459797b248da05cc0b90b2d2fd638f865d0f592fc633382ca97b3199c16281b517b23e3486e4bd98cce0b145e4c1b504350cae27590f885070e1c141832a978f48c45e2c861106522f626f829a83d7137c8f7406f80de07aa345c8bd0d152ef62aa8172976b163c4914b9b885212e25ccc4e908d523be339826a80d73dc4477806b02f906160c288ef00de061a5c9c42b12a5272e1ce838f0746272a5c6c39d071e0c4a5c4c2db0ded05560aa8502970b0c4c18a804d03912e0e38f87ac947f0b64013428d9ef20f9c1464a3992321efa2cbc59702e5243e3b1890e939b004c22649c58542271415249cb9ffe47841d449c78cd21b7a4e2c06b229d26c633286e4930f0ff4816430187920c024c1c1c104d925fe7f3840692b3012c21e495388ee019c2264923885212d2180c26b06020ea23edc5bb07fe1f6a487c75d0bed237e276851091b708b412e48d387ba060245bc597116d233e1e780b904dd22de1e780b9029a05ca45ac6c105761b7a15ac2c5036a0ad4188489f845a19ea44cc7eb1975225e024917e9123046443ec5a902fd21ae2b384b490ab043428b48518852145a424c5f7102e20ae0f3834490330e7413848178e9a1d5c2fb48118cca1eaa407c6bb0d7e17da285c5950a15128e1f784a2823b118c08e480b8c5201fa400c3bb23510bee1da82fa88a7114c8f547ff88a642ca3b2c4572299043e390810e8de3189489c40a78bfa029a374c3f90ec918e6275922c8c630f2c7e644bf88c612fa068c05b01a1046e01d811a8c0f017c8a94507856e141a27dc3bb09f50c7e1e6831e853b0efc14e40f380ce03ca300c03d20d1176622c916a8a0700ec28144118c7a10422e9c3bd24010d7630a835c8b9b1e047df416d8c3605b2070c61d01c1172e02890e28adf0f1c913456b8b3248ea296c0731245143e02890328a171ecc254849f2182406a283c3fd0d8a077c80244fb8b0a496a26dc58521ca496a087c2d7021e30b226ac1db21cd12c63a687570d3512be2d983f90fad12b62c584e10b9112ae36080c489470b047fc841288eb0fd4296446b88f615f42a944278aaa157c1fdc72122310ce609483f706850c7e38d87c4856b0e741c681b504d50ac615082a501323e8a14ec58702cd099e3a887a68407164c91642018d52405a0fec3fd0d8240320fdc5ad0fae1f4c1eb86ad1eee06020d7c74f217506761ff85bb018a1f5c35e90ba82fb0ffc8af417987b20ab41138407071205de18f82888023010c103801082db012413381cc8287128c2578570826b16b481d817c8243016c869411d8bfe45ac3c6900a81e711b48bb40e1809e475a057c47523f1029e31387750c9d02560098448811746540ea40418f1a193a01ac32103ad00be00483a3073200bc01a80e119b2025466380a719ca02bc2e98ce108a203cc66a829f04f2022c0208c4a811713041014041805e00d466c8095198e03cc66a827907320e8c14f80af01c200240af839f02c20574090808b03460404106802700e2110466783430081022e0178035015e038400485d3073202541d180f3053e33646638cd504f2048408e815d011601c42208ccf178e2e6c91a8c4281170e641d1829f0116053410c411d99c215742b5811c824333646638cd504f20e641d1829f01c2174c670855d0ad6011c08ecccb0a2613fc62840f3805e00d40538ce5015e038400485d319c2114419c8135008e334c66581fb02ee3372057c02f006a029c6728ce908ba336404a8cc701c200240ad8161015e0ce466a8279216636b46708855096621a40618237056102be6728ce908ba336407080130096338423b90b3206a3352053c0090daa02bc017803501c2002467480a719e2189419c84ab008e33849078cca815f00bc01a8095198e002466a805f19aa038466c84ab0d96338467880af0daa33a2057c5ff08ae242a04ac06d005e00d425680e0806b00d4033800e806b002404a8034815305142984095802600fc007408b82be05844d8802680ef1a8c05e402f805e02540a1808b00120e8c1cc83390152003c038806d053e1b24934811d0c0e2bc4057807708be38ba03bc39907460a7c0078055073e048442c911700ee0d0c57480f3098236441908dfc81e734cc1908d3e80ef003c02a820d184601da057cdc11a7213046e640a9805e113c00484b1178a00240a180a8805f002404586d5015e03cc2568143067200bc02d80571a7100be0a18339012a05840af80f3004e068c057808b0012174c364802e81e702bc04580090ba6050c19c809502b6058402a807100da1b24934802f0202099c10680c3090a03cc018807b101a202c80c80df11f642a45c185cb03aa34e46e685cd09821ada079cd8d1b7a386c6fc862d22a900be01780f31c1e) (ReplayFast.packedGroup 6 0x440e2d085a3155d42ce8598a96a1fb006c00980baa1f319142fb4959809610e2259c4b312b108ce119867a8897178c22550f180b6244a010c021002e02fa86ec1a321b943be2cc87caa1d315e42bd8a8e820713bc08150e58af615dc54146b584f61ad2871c04b0875437e1d88166a1bb069c13550d58c361aaa0ffc4f303fd434e2bb85751699432e0988cc6a18f414c21a87f90c3a0c5a861d05d0dc11ad631686b4a183184c21d50bd95ca2bf41568b3890f3179c43c50bb8d321a7c21e50938346424a16cc943055a24fa081c2d9020507fe16c81fea1672ba44488af4a1570e5481250a7a4aa1aaa852c4f10eb614c25c8c5790af615d45c84c2398463ed284fc82f02cd4256342891e8d131a2421e5093834a0862834c82f09f5417630c843492b318644ac505b872a0e2c18c505987f21d74707505780ce010c047504f8f6a0b5c8e850338c3a1ca2816d0331539322e1ce838f0631320e8168c8b0a82320a822caef055a2b5a81ec891162940a68148ab8947f3ffc51f83a897930dd45e450378a822d9281ac5ed0bc61ca2660c1a303523302210c1b5084133062fa85e9198140ce54a82ad152d40b629d8533190d40a655982ad1561409e6c39023867e224280ac01d002604420bdc3e702b205ea6bbc70f1aed37062c88dc09b53055c07a8da91b0d402e2c8908d0f8d21c607a82f91b0d0a063808d7a82f720e4438829102f60a04194433187520cc414f44bf8242430c25f50078c3e1caa31cc5930c71035e06b85f69ff3187c3984ff78c3607325ebcbdd17ae0d445f24c8d87fe056c3da83d319193fce00a801301b13fbe0e5801d0bce0b8a7f1c2e307513f8635382f38e2e1f12178c2f305e23c7a7e6c36508253efe167832d87c60cb2727c3810f5936f61db85811c9d36be30b87309a8f04946d742e78e42098a0b4c15705ce36f40b440b9879e02e2440c3e51a8d174637c8d7a8a3322040e387330a1e174428c4fa3878e37b61f68dec9ee70b3c6bd4f71878e1f5217ec3ad05f9135616e84d49ed706847f981d29ea71cd43d14ecd8e963b32780c6f90f453b763a5875523213b363aa869a9d8b09dc19446f38c821bca753c83b1cff089c1da87fa919f1a8c4674e4d87721efa723c5e30c36346268ac14b02e513561b584d490c716f42b84289907620fc3fd8863059a34541444e4386a225fa71dc1b904d938de0dc821a9c5f0e0433382209af70edc6bd8d8681af008c00f80d681b7008400e80da9c571d448954e27866e1452711c3e11d4d387e1f082cf106936461db8d87201e364237ac6f509e60b8a70dc37f0825385e3508d730f89383e16f83449c0b008400b80bc9a8f169c6a3420187a208026fecff71b0d06de0db808704451bee37d88d89bf3068c0d2821a9beb06e43984df18eb21eaa6a8cd5114c137b61b384128fab16443ea4d7b81ea35ea6f4c69f0f8537960118019017537462ca8dd0870f086c1c3822085ff06ac17f4de18dda1daa15ec3ef057a40a26eec67d244137661be84129bab0f1c3e34dd18d4a373638b87c286c70fb41b184129b9318dc2fb4dc58e321eb26e0c7190f8516e61fb85b89b7b0bc417491e904990b9e1da82e69b6f1bb4923876a9b6b0fac2d782bd07de076c1b18db51082249c209838d071e0d1462882a08cd719ac1104db586c60af41f585af11c205fc06381131b6336c423a4db38d5a1b7a6d8c39d09a936be16e84d49b5320b4418829110de484a173c82d10660a4443082e6870f010c91c42e7870e0b9c1264da78c2a072a6d2c2df0e1e40926d1c13109ae146a5cdc4df1735366636b87aa9b2b35542b390969b2303d49124d8d8e3a1eb26c3c3b70b0203d40b2489187c622426c1c5e30e55360602890aa85f320c443782f8865b04642d4832d220605fa6bfc6110e5535ee80782fc9aef1c742fb491f8b0e0efc48f829c9ae709bc135804910b51c2e01180190179011e024804706211c1e38585cf0e0d093e1d7824e84a30ebc1284d6b8e3634226b3c7931db9358e00d8013017d35862d783eb02fd23861f588e08a33163c25e85670a31180622786009abb33dc3de8cee9ab70f642034d598c2a184418b4d55885240aa6a8ca1f0fc229926a6c1a7034a0a826a4cf951eae092c7664149854a05241504d478e7a1f4209cc2d70e3e1c444244133827204cc0134d43878240f269fc2a5053e18fc8a74ced879a4692625c58f20b9226644c8c4a991b3ffc2cc91ff19da19cc0624c4b997a312c6474899991a226269ec6ed20061ca269cc3f9242934de188861f0629226644c8c90991b1f846464d3390820e225c2c3130c362e12691c9270fa1346610d822300ca40c25e2cbc504a134560e783449a1f1d4c1a34d098cca1eb25f8c6e317e21b722dcc5b90276061a682c6410ed5340e33386e69a032f141264177907620fc3fd886302ed247e41b891e99fb0fcc2094cfb8d7a403264cc6b9193133d6113883499e315a42ad8512856f08a415b826a83cb23d4473412d825a0792676c887018a18ec8414ce587de0ae42094cb787e632da66ec6a10dbd33661df8fee99ab19543d54cd389e21d2c3888b88999f052c1884ccb8b6e48a2663c2d70685247e48f87be80ef01dc1344cc3828a0862660c729062532ee031808f002a035a646c7dd191932e6335821e996f0b1c209432fa206)))) (q (q (ReplayFast.packedGroup 6 0x17563208c408b9f018c01a8cdf1b76016c6c582070412380c88f885901be445c47185cf08c6029c7058c1d230a35922e7c2c5040d143601585fb0a19083e24a90a8806b081c1048035112a083c6e38d9700b618bc8b68859222e173c70a803100fa113c19282e50baa0b1491c81cd1c7e178c46e851d08891756009804d1ae2175487f45cf8412371c162850f05ca0c963c288fc841f081c01a820f0f06189c44a82c5064a194c325846108b6173c2fd8c53064645b442b88d10f9e1d02629cdc31b7e0acc6e543258f06238c47488eb01be21ec88b916d1b0a016419283590a920b942878dbe841f00d43138207112a1cd410483a107360d0c16282c9189a36146e78059064a1b4c3668dc31b96118410785fb0c9a1e944758c1d222e46146af4c4d80b623562318912912b08240318ceb19ae334488f80df11c6215c46883230f0618a432585cf23b900d6103820907420e6c1a180630f6e1ed401a8ceb19ae334467c86292396190406f8c410ed6238c67188778ee2427201ac7b90ada0e9c2b1855b034600d46e38d851bae016432086f31882187c6df8dd310ee152201ac0350c8239046d091cb10b21dfe88b84630101152622d911a806b016c3dc87b70f6a068c62085f70bf2187c2a48895006a1dfc3b740359b42395c3c780348eff18a402d87b70ac61ed42b485310ed61dc401a864f1b1e367c3bf88e4912b152470a91311c7d21de406877fa03217622a4c4630913116470a420780c6088432c820684f30c8c107c7b30f6a1dfc6348c790fc231ea103c1a300c6088430a87b90f6e17da031c063089e31cc103420b8ee2192a103c14500c6113c2b1856911a907563c087991c1907463dc87b518a5018e10781f5040e082c0318de704f2037c7018dc703a205146cb41d18f721ed4030887706423bd431181d11da638f2031c27901be082c10381f50f721ed444a848911ca40640a285490c5236b40ea8d8b1a6a018c6268da10f7215b41d385630ab6068c32086f31882186c30f8d8f1b36367c3018d9308da0c6a626c5630ad21cd4191853103a609ec8e68d9c83ab018443b911f03aa3bd47048e0d04ea31322a4c14503ea36141058dbb07420e6c1a18279091223a446189090ac615a42a486411bae14c42908325011a31b22a4ce590f721edc0d18c410bee36fc30f8dd30f1e15246eb83250dd647722a4c7b70f6a1dbc28e85489cb31ee43db87b50346188c3138c410bee375c6df861f0ede1dac6e9851d0ee2152627e85489b131904297876e98a718f436348959b72037c6ed91cb028a362213cc20b040e083c47182791bce314c6ed427991c6225410581f5091209e2626c63b0d8d31063dc87b7034618842fb46038c0613f4247841e84f3083c0fa8dc70416081c3dc83a50ada0e9c2b1839b0ab615a40d18e591c2a310472086f30bf2186c30f81b90a2238e471f84fd2266107c01b8485091e3484714911508da0a7c6a582791899310610781f5040e082c72c8e15082a371c70187b90f6e0e6c3da83a103461cd43178323068a31042fb85f90c36187c71c8e3f0ef21bac7328e3d1d923b4e13a86c69d93371c191862f00ce074c42b88d123ea1d12732c27b0cde3daa620cdc706460e941cd863d054238f413d808d188139666e38e030f720e942b687b7074e158c1cd855b0742068c31084690de617dc72083450c7a0c8c1508e3d04f63102244c7b90ada0e9c2b1855b034601fc31086f31cb101fe03f8dbb091237ea03fc7b90ada1edc1d385630ab6068c03f86f30bee188c31e8e651c3a38943c190669ccb17fc6d5864f0f06395272ece451b56386203fc61b0c3e01fc31490991ba501fe03f91bd1c9139666298e0d0f02194a68ec5ff0bfa3882303c4e309c21b3c0608d1d0c0e468c73146079a3a138406086cb09c639647648e650bf644b472e87930c0d3b2627191a29cb31b4c27191a31cbd347627080c10d9e1b2c36984e31cb234747698ec91daa118c2df880b11d2230c31e84450a3a463268ec4e101821b3c27191950c7a4684222801b002616c483e84631a42347422c8ee3086e10e486d919b8c3a453a8cace5909c21b2c36984e3099e2b5459e8b3b150211ec8ca8685168e163480d856f07160e3c59482ad15da182414f51958b0a126c8c9c8a9106e13ea8c6c7930a953966271912c8c0f18a432588e301be181c3048e58a2ff0dcc82151778c52193a8bac79b21d545ae1838732811718a4045417b87ba0eb4167840702f6222a691c5af07d23de435988411a45457e1e6858d23490e7e1cf8399068514ae2958f4ea2bb14045ea489d84be172a3fac495006e1fd444e515b87160e347ba852d068545562c491b70a21454e2c5913b0b9141be1e387c48c5718ac837514f8b123fa28a6c37f1a11450e66c833f02fd44fe16b835f04c544863f38a90a2331a7c6e050e9878e30c2872c3fd201915d62bd90e90aea2a1c872869f1b822a342b992210fde29fa349c69304b93f860668f769a9b0edc0b24cdd858e33726a3c381185d30fe1e88fe090cb0da46a3410f8796043a208c071082105e6432817885633534158452387d6148a26dc3bb09b5040e2178103004d0f961f28c3ea13f427c41d4c4587be0f6c1ec8c44a21f086433651078776059a344c68908ed3206320876e83ff0de464040fd81fa07fa882c61d0879) (ReplayFast.packedGroup 6 0x3fe46e9420580c603a466b8001040a01f41068c410c7a07446e182b30dbd07462308c410c7a373c2b181a30c42156c3dc856d074e1bcc6eb8781226a419a074c0010702018c03e862901d200041028cdb0416238c06f81d10ef223942448cf70bfa1dfc227845708ba338c67382490b9d1dfe67b831d108e33e4375901903421ee43db855b0f6615a40d1877f188217dc67185110c36105427e8cef11b232d433f841e8eff0c744238cf919b60e941cd863d054233cc3bf827b087e313a423c7b70f6a34123bfccdb074a0e6c3da82a119e609ec62c873d18a907460e9827504f60744679477980c60004074877900f9082e031800101d201f410587798ee212243c38cf689131edc3d98488841701f432980e900c6082c671807d0c52113c32585fb19de0924340c45d19cd082e03180e900fa18a42ff820b19ee1e1c325464f8f1a4272105c07d0c5200043db87b3061221dc80340e981d2037c4718859222e01f43148001040a1edc3d9820b0ef21a0422ac6210f7215b41d385630ab6068c32785fd08aa118437986530f02395a105c20b0ef31de468e805b0efe1524413c78d1c411dfe314864a8ef31edc3d986818612401c3b886808e8b17fc22d89028d03118c47f420b899e1edc3d9820b08aa0c24803877108c6194a105c6290f6e1ecc34083090416401a340c2b308ca173e31083a50726156c2b4828f1fd6145413785ce8c9f211c3dc856d074e158c2ad8e330de638d43ba864a81d301f423180e888ab17ec2fe8e49056638ca074c07d000203a43278031040d03a602d807d01d2115447591170a92193e02d8001040a01f407480411dea04842f0c27503a2387222acd1d08a90106314805b1bbe00c42ff82071be6225402042078bfe1edc3d983090c3e1cc480384f70ee21094804917681d301f400082050f7215b43db83a70ac6156c3d981a30c42310407491350c7a1bcc6f78df7014e37cc18490070ee2419a074c05b00fa18a40008ef5040e03a418483071ca635e42fe802d02db1934413873e81d3016c77a86210f7215b41d385630ab6068c07486f31ca903a602d8ef51b5a354c3db87b3223e367403680e91a56442488b88eb014e194c7298771200d03a602d816d0132391482f880b01d223ac6bc911723091226184900680fb122403e82078c7a310203ec001041a3854103807d00c633ac1ba80311b8e016c3db87b3200e44bc71f44898912081c000820d00c633ac6e3805b040a379c71e8ef510b2445c2f0911b1c2917866e3805b1bce38f477a8859222e44246908621241912261038001041a018c6758dc700b608146f384891c7a3bd442c81b1222e08dc03d8031005a38546b885cf860e143a244c001040a08343dc87b7034618f42fb861b0dcd081e000820d00c633ac103848884f31ee41d2839b0f6a18f4304829f0d8d081e000820d1b8e018c6758205006a0dd4287407d8702000201acc410c7a38f411b805b0362379a000c03500d200043d5856300fa068c2ad87b90ada0e9c37941d7a09a42a203ec61f1a8e3dd2000c06900fa000410380350f721edc3da81a303ae310470a84150bee17e430d861f037238e471f82790a5e1da213ccdc703420e6c3d983a1068a3904317832322da1de4375919918f230ac34085e083af190400080691b8e018c110820707360e841a28e41059209e2034c1a300d101f60008063034633ac034c61500bf1ee43db8dc88003081c01a806307360e842e7807d19ae338c31485ff03ae000402f8cc920f20d1467c87830646192c0318cf90bfe18a43db87b311ca238c80c80df1212074c13a80690a3a1d143758457122a33dc2128ccd0c3e314a286c48503db012412f90e083af018c31487b70f6a07b447180df22ca42b467c831d1b1101f662685cf040e00d40d1807d1b7e016c46a87b70f6a38943a0852f0c823dd42fc876f089e0c740eb407d989a081c01a85ff08b601f4327850d203223948bb90791bad14361038c4d00fa116c2ff877f222e23ac8bb850c8eff081c626807d0efe1432327c45b0bfe189c32788e511c6406406f916d0a1b17646e9407d88b617fc01887b90f6e1ecc30f88dd0c4e193c47288e311d6406406f9117120642a48b684f7090a1cc40dd81b50d56372c286807d1a0e015c8708d3a91bb187c22d85ff0f7215b43db83a70ac6156c0d185f70de6188c32788eb222e2372629c4f7061e1cc2626c795040d23766eb877f80b615223a0c7b90ada0e9c2b1855b0de63892331c02b005a33fa2e7c62100c6191c10387b90ada0e9c2b1839b0ab60e840d185cf19ae1bcc1a28cf90f060c8c620863d19e6158c31081a30ab61ee42b683a70de633e43da90608b9f173c10380630c8e088431087b90ada0e9c2b1855b03461bcc2ea82b305921eac2e487b5176d17566e58c4d0005173e2b186210346156c3dc856d074e1bcc620862308c6075489a9138840f018c66f82071bf6310431b8e030b9e1dfc47545cf988218dc701846323b1081e3dc87b70346081c70186151b91081e6dd81a3006a018c66f805b040e3834317845b11ba42da103c7b90ada1edc1d385630ab61ed47ba852f0c821bcc227876f0ed217e4331831d0ee2075c701403580c6081c104803519be36ec701805b0c52173c70687410baa37ec44a90b691bb016c44ac8eb222e15223a0c45b1bf6)) (q (ReplayFast.packedGroup 6 0x29e00080a683a700042b185690c8a45f40399209067630620e1c27504f6135c66b4081800e00dc323867d010107060748d5e81030aac6d94037801a00043dc87b7034601a40408e151c72040430d86d91a4203a42fb8de7006e371c311863d1c7a09ec48880a719d5020600087b90f6e156c3d987b50ad2068c040863d0bee186c30f8e191c92018c27180f38a2213f46048c0b0fbe3012031d12d00c5020600080810db238647228625014e33bc0188e19001a00040798e4904820c946ba8771122903ce89990090c9d029e236905681030704053800d0002020472285d709be2aea040c00d000236ac47288eb2032445c0e18081006200dc67780f31a4902060e1800d000202040e4861f22663922040c00d0086020467741c3801a000490c85d7005207e20e0c00d00020e941cd81a31c3238746ef861b01d21d046df82a1019e09ec4808bc300b611b467140a7801a00043dc856d074e158c2ad81a3038239746d581010c3634ac07486f3006e373c03f8e55040e029c72941c180d2003400087b90ada0e9c2b1855b0f6a068c0e08def1bd6040430d8d0d01d21bcc01b8db91bee1dec3e78c150f46081c3d541c191ca40640068001038239140808d2b006e222489982b28383189400087b9074a15b43db83a70726158c2ad81a30382190437991910c3e09bc72480f3023a33ba0e0c8e710d208dc00083a507361ecc3da81c3054207046eb827b17a22f3c3f082ae838700041d287b70726158c1cd85690346135c322917d00e603a48c881c3089a09bc15881370a6107061d2839b054201a400680010f6a07043bc87cf17f2305423687ab0416335a0e0c7b522a1001e00680010f720e942b687b7074e158c1cd855b0f6a068c13c8e1100d238a418380071c5a186c130919101d21bcc6f186230c7a370c1508e351c6209ec6d58bd11786238c21f80df17961cf40e94007860e38440348e290bfe003433e84951c661e340038e310de2239480c820f04ae346a003c30703461edc3dc863d0bee07040348e29092a38cc3c68e11001a000432988e511d6406488b85031ada001c31486271b8638d41a08d9303e6052c67340079c66384480c8e290bfe10542ad87b30ad2144489984fd000e107c6048bd50cfe1bea24ac0691c52384400087b90ada1edc1d385630ab61ecc0d1861f04821bcc2fb8d6d0c46192c71a8dff0f062452183ce1100d238a42ff8279001a068c1838d1b0bae38b4107901911ca1254719861f01d2202c6e145d78f721ecc86a44959c2212543de86f91c22156c3d985690a2213f4653430780d238a4708800d0002012439981c905ca187c719878d0bae0c1c0aa8d6c8baf09e43a241558bfe140c0aa90190bae476a3a2c00100920724399839307421d1469b468b8d16083a3bcc7711b8e1e1c3ca8dd3091236ea130c7b90f66186c13086aa8ee7000472481011a591d1608380c0841f00dc10747438002123c24886819aea040467f4671829e35f2192c61f0649194630f82410c970c246788730891b303c24646318c6203022e7c7b70f6a190c19d876a891b12345f544b797f2138c608448d97ca1f7c5f44461809a123222dc77b0ee638fa1acc4ff1af90c9600087b70f66090467887288567394c1208d7884f300042b6855b096e040425a425b800215b42ad825b0b9612dc36a84bc84b70e942b683930ab61a8c25d86db04dd06861249052801b113c00081a120ae003201ac069034618840748dc7000200d42e54249800215b42ad816f113a12ea0d0c46300d2092470a85630346156c3dc856d074e18843798e4101d2371c000844f051e414c6c081a104b638fa0d0c2e50612068212dc2e50ad21be4891830703430c9470140cf8ee21e0c3ba8dfb09123882006c24900d2113c0008ceb19c6172c829800d0bf61a8c677400d80d233ac34080cf0492338c62085630346156c3dc856d074e18843798cf901d2335c2278623000201a467587b504b623c447980df11ca0034856864b0e72270a067c1a30492338c31080e919ae0684620863d19e6158c2ad87b90ada0e9c3798cf90c4600046c082e5089e172c028806919d60e941c9845d19ce0acc7f5825b04de33bc47b88f50cde21ec46586eb19ee033c66f878306460d6212dcc410c7a33cc82984850002172c11b82b30e0a33ba124c457049107de6798cd7074a0e6c15081f719b50926000806908b233ac227905683ef09ec5e040638da609e2000c00100c6113c89641f380b2152203ecd2d0e86355a031c00103ee07cc03181a301d2187c03e8249006238fc3389132849300c412d8e0b0f1a477c899407d8492018c00081f303ee068c6fd8e1501d2187c03e42498002068c31080e8840b1e0c32841f1899e19140399178837b00c48e940e98f721edc87c407d9c421e3c3284063800207cc0f881f700c61ee43db81a319d6191462085f70bf2187c0dc81bd19be33dc3c7865311d221ec472901919c601cc322855b0ad2144427e9133083e00dc2428cc501d201f467940e999b6337c1c9839b2342104c6178405190d01f666d86ad00fa452c818407d874a0e6c87082a48003018c000807d01d2335c1028dbf0417116c3dc856d074e158c2ad81a30416375c379861f1ba617643c691de8417116c2ff80310f6e1ecc3138781170e24544728d5f20320c1c3a2913309ee) (q (ReplayFast.packedGroup 6 0x9ec2ef40f38c4a001c00680010bfe03ac32488e5203242d444480f30ee6090434040f3801a189400385ff01d6192447290190a0613f420f814b0e8503ae00384cf04f21edc0d18771064a1e343c08e491cae175c320919080ab00042ad856919e209042884041806e001c267827900021ee41d287b70736068c71c8e150202186c1308d2101d217dc6f384911b8e18f471e82a104f62bba01bc007001a1ee43db81a3006e010402a8e151c7a18f42fb861f1c7e180c44d8821028a052c0a88d971ae2380c17a918a80ab015470e81a30f6e1ee431e85f70c3e388400680010ab615a428880eb1b7e05446fd91411b1e05046fd8393074235a469b82f522b903ae0d187b70f7218f42fb861f104e38842fd8067001a000426b917d235a09d418e80eb241232746c78e250c4e1bac29091e481d7377c021800d00020e4c1d085df046e07140a5831480ab068c02a80e90c3e001c24784cf04f2156c2b4851101d6052c1ac8b4c81d7068c02a80e90c3e15a42ad8511000e123c267827909fa038e0008bfc80ab003402a8dcf028a05446ce91411c110156003848f0bf6133c13c87b90f6e068c31e85f70c3e020402a8dd28103068c3db87b90c7a17dc30f8007099e09e400085630ab615a43148081069e14442e487ad17fa2ffc2a08c008103068c3db87b90c7a17dc30f8007001a020485c90a28103003401d80e320322394324878d0ce20202071c00d083e13f46be814f0565010601b867d000e133c00680010f721edc0d18ceb19e6338c31e85f70c3e33dc3c680412272239480c8602808333ac3148cd700e641cc3734037800e01046758ce30c4a00dc66d80e308a63312071c00719c6003400088970c3e03ac67b4037800e1ab433e8036814f026486b802701f605140764041808218942fd80070cde133c13c800d0002029c30f80e301e6388441386f111ca238c47988fb023635140f68d1709261ef4343411b89821adc13a828709ae36fa079c00d014e187c020862501e6239489c8151010103ce006800701d6123c2fd8043099e09e400083a111e6406438290b5111208dc6968d7d038a053c31840eb83f2180a071c6ad0cfa133c37040a78082010c00386ad0cfa133c00081c904ae010c00081c9046e17ec003800d0346029c3a08d17019e124c37881e50e09029e0218001039208dc2b181a30ab61ee42b683a70de618942fd8007001a123c38288f911e6414447290b522721e0469840418086001c337867d001a000470a8605091e01046f380a70392225c11b868b1a41029e30f8e3f000e385424784cf04f201562ad87b30ad2144427e87bd194d01063568007006f133c15586e0800f001c020803700d2029c675403780aa01040348e15000e00dc018860500d2003400080e31b8e016c39f9131101a38fc80c861f0482083c08d88971d65038e034800d0002068c26b80e90526187c6a58e3f00ae44c202ac0690082015471e8e150062001c01b8605001a00041d2839b0346379c3fa8d21009203ac26b864522fa01cc07482a50562113418e861f219e038c28e81371c7e05d46cb8059024645c42ec40eb9bce38f46e3862d011709ec4884055808201a470a8007006e00043dc87b70ab61ecc2b481a30c7a17dc30f8e3f0a2213f43de8c088083001c01b800d00021ee41c9839b0f661ed42fd804100aa3874053863d0da6338c03186c709c609d4246807d0826074c6df40558082001c02a80010f721edc0d180a719e618f42fb80630c3e138c67b855b0f661ed42b480f280ab010400380370bf6000402a83070116394c0758dcf0c520472075d17d06763954313811c81171ee43da863d0d8e09d40e9800d041601f602d808a80ab001c00687b90f6e068c03e86230bee187c07590190102015432940eb801a239432980818f1a1e64705407d806e17ec00690b9006e17ec006864d00ab23ac88b800d006e17ec10780310bb222240f9873f01d615240e0805500fa367a020c007006e17ec00686250102029c0208ddf19b600c410a864d203223ac88b811d11121cfc0e08df28083001c0408041014e189401b8207042a406415780370bf600340d182b30c9a238c47580df222e07a4710861f01d21d048b68dbe83d317ec006820f001a00c40f4848511121cfc2a48057038234b40f68d56838300040d1861f04820702159c0011bf6382c44482411ac90abe00380370102010431280a7040e085480c8001055e17646fd42af8df2191c3d9878f0f7a1eb460942158c4a17ec0068214840f00dc2fd800d19be481c67180370bf619f40068001203243441078cc504be225c399861f05ca33dc3cc84fd1aba1c1a020c0a70c4a00dc2fd800d0002081c47288e32032037c020830703a60abc6718cf7041e140c66282b319990abe1839019006e17ec0068001055e03446df8dd3041e140c6838d5f0567097c8b542af806e1ab480c8341060e17ec00680010566116c157812088b736fc69d820f00da1db468343418bf600341d2839b04ea0aa40908dbf041e00c4683850d03d10ace2fd8dd3056609d4090430780021edc3d98650856738846ab820f00da1db469642af8f661ed43de8c170d66300a020c00d19b6074c0208db8840f00dc2fd800d0c921dc42448037001a081c3c38e571016173c6e942078ee21224323845a83f340643c688e50de1) (ReplayFast.packedGroup 6 0x2fc68a4141855a048e113811d819a0a32080c59101f31a8491040f38d820a92075c3f3054d03a61e9817281c7165467640df879a0c52068c2d707f2343a067c2cf06a61cec19640a78b22144a045c6650dcd02060a88d0880ff1a14400407d8e42215203dc83708d501e615c901280eb163489340698e621eb202bc3ef216101562c680418b62172201bc5b70ae100d61648dd880670afc36f403186be432a015c3c122fd00362d984ac8017189c22b85ff0f024752003c513207e1452000c1a30f6e1ee400080070b9618846c082e5005600d401b80411bfe002c27b828f0536092403480310f7215b41d385630ab6370c85786f319ce23f471a400b806a00ac00580691c51002e01a802b000e3104005863d1c61002e0158035008237fc0008037000e3604172800d0016378c32988e910f6458a005c02b006a000402a82411ada00dc0038d8105ca003444e816f1a3638b401986f111ca23ac40f911701f2002c07280791b2605146734055806a00ac0208dff000e3104311800d1c6646f40158035000e31040008d8105ca00dc71985fd11ca434438486eb0c8238d2020c0350002001c6c08c410c42172c2ad85690612118428a829b0492010431e91ee808300040038d8106121884230855b0ad214541478657188100de0158035000e31040008d81008237fc1848e330f1a1ddc01b40418f0a1e6401bce350c6a38a201ac001000e36043108035061200dc02090531fd6096c02a4041800e00d401b80011b020c242388054806f00dc0208001000e360401a88bd0f661ed43908c0d182a1f7c6094037808200d400080071b0200343d987b5051e1c8401b4041800e138402040558f2e1e4c701404189c6414a01bcc9f194a1f7c65140358002001c310855b0ad200d42308515006d00d60038035006f22f414740358002001c6c083930742098a018d0c503d500ae02b8031000e0004020802b00d200d40b78e388057068c003862101d201040e88007188200046c080410346188407485630ab61ee42b683a70de600ac1848031099e188c006805b006e01ec88b88eb08a9010600080071b0200ac18480310b9608dc620800d19de33dc0b780690c7a336c6758cf30f1a070c2ef402b800e310431080010f7215b41d385630736156c1d081a3008200ac66f80e90de618f466b834519f20c8c0fb402b800e31043228041000e00d40208031000201540808647000e310431180010b9608dc310800d0f7215b41d385630ab6068c379863d005601d46ed8e09011636ea03ac075040a375a03ac05b122637dc0d88e5480ab000400385cb046e31046f58dcb0c7a016c0d88e44808300c4003862100021ee42b683a70ac6156c0d1816f19de381c03480e90de6175471c40378c8e001c310800d000200b40158101000635d448984611c0d00ae0038621001a0004015866308c20152018c67d006200dc02040578002001c2349056806f001c33e8031099e310431986e2806301a400384cf04920a6c000889d034200dc6c086210f7215b41d385630ab6068c37984690062331467587a90926075460040378cfa133c0038c410002360431085cb001a1ee42b683a70ac6156c3da81a3006e068444e8249058e195c14d803101d21bcc3d4805509262d4c5ab87e5165501566908d071a6243c468940378002001c620800d0082195c55d4031800e188402880010ab615a43f94007806201a401b807503e2001a018c05700d200dc003800d00aa00c42fd807f1bbe36fc02d807d1216178203fc00700ae003401b8069006206f480c88e51016082c03f405580ae01a401b8007001a0154018ce151b8e00c4302848f00b6075a02ac057006e001c2678279001a00043dc87b50bf602046df880b00fa238c13a80df00aa124c68b889703da178c6a280d10d8e3872040c00d006e015c00381bd2032239440580690ef2194a02bc069006e00340408e191c7200c42ff80571b9618a40b640578102068c3db87b9014e391431e85f70c3e392401b8e190062003400082131a9e015c89740a7810238640348e39006e068c31280a71b9603a430f811d1c91029e040800700aa38642488d2500d238e42ff80370062133c13c800d00b6025c4858d4f03da37aa040c05500d200dc00384cf04f2003400087b70346040430d82610bae4644074863d010212446908d2b1a1a341c2ff82968103068c30d80e9000e133c13c826100d200dc0068e1502461d046ef8dbf019e016c4804055806e01d40348007099e11dc00384cf04f200340008bec806f01a401b4041899e1b9a01bc007000200dc020805519de338c0808141198a18942294055800e133c13c800d00021ee43db83a10ad2068c021806701e6048c07581411c8a18f42fb861f1c92015469280a71a9e02046f587ff1b96135c13a80e3038a08dc2ef40e3801a0b940aa814b1ae9020607981230282015469281a30f6e1ee4722863d0bee187c72480eb0bfe019c0218007099e09e4006800120e6097c6e581c501820204172810702aa1d0a02ac0f3024605040d187b70f72391431e85f70c3e392427e8055000e133c13c849101c5050600380010f721edc0d181010c3617dc311863d08a634aa091c7b90f6e068c70c8e1d0c36046e31e85f681e7001c2678279001a068c0798e190c3609842eb80e90e82377c11b8dbf019e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb621f8c3f1083e063c4b6441f8d6e1fbc20f46b78d6e25ca1f8c41f0d6e030c1a7836906ea05341f889728d8b16546f443f18de21c142b583f10fde27f21f8c3f10d8a1fbc4d346c5859e033c36287ef13111b1614086c50b22145427587ef14ad1c160ca8947129624d449882cf019e0a044b4914f12c51bee15684da8de71b0415046f18fd625da362c7ef149d1ade1c080c28d531f7c51246938fda2802345c7ed0fce29ba325c7b507fe3ffa2adca0713e228842f785e90bea063c2c48997019e286c2d884eb229e44ac289872b0ed6192c03a44d789ae297c3f58a60838318e4214855a818706940d481a32126178420f80c303820fe44b986878fca25ea061c97301861a063f7896c818725cc4a5835507b224fc0a281a3032a19446f28931018604644b485b105b219c44ad42d9927e136c3f282d9243a25ea338c5b10959107e007894e81d3166407443f18fde2822061cf431e72090c75d400f81860dc4007893a878b299c14c8a5e801f424c06181a3001e0e2c0d48cce8187107c00783f313820fc41e2841f01850f1620f800f07e627040bd841f078a0fc220fc67107e2107c3ee89728ce3003c1f9897a883f0df42f043f1801e0fc449a800f07e625ec20f819912e61f8c4b6441f8ce2003c1f68193128e252c00783d712ee24fc7b8841f12c519c600783ef1285198e41a8e50883f0b3c0ac83b50f62089c148882d1b0e24c2125c4df1245003e0cc824b001e1ed420f829914be17f63ee8a64883f003c12581990f661ed4206ca6f14ce1f8c53042998fd21f7c535424b801e0a641be824b02f61ecc3da89bd13820f163ef89b88533003c1c984128497003c1c9829881871f744dd400f8032069c00f81a90046092c1e38563075200bc007867d202e030a125c24b034e007c0d4840d0789092e338824b083e275c33185fd13a5198e3338662883f06940d1841e8bfb1fa40cc89d08497092c2fe46638cca006400f808e878b0ea40ad8de5001d092e1e283c10cc6379412585e11275092e2f485f503461cac33f824b0d0e09143408ec28d0f19f40d186811a91092e0d1824b048e3d5c340c7bd0f16299a33fc67f0496091c7b0467f9d8e091476b46718bfa1034849893a8bfb069c0d485fd0751198e01786631ffd19be7b48f9504863b7a331c93b081a17844bb819912da1fa44b945fd8032007c011815b0176003a2efc6a907a24372250c3c30032069c0d18023058e01de03b90dc82f7177c0cc84a112ee17f40bd4651831e24d20bdc17b129d193e39e832c82f71ebc4a38195031e24c449a87e112f616cc13c921d1296250c167835102f63644089811912c615a44b4464d89c626c2325c5ef003e4152323cd5502d6425a313c2cf1b2112860ca84a0846b05642d682348bab13742e4451789c61722254cdc10e3212a428b44a1831e24d4318818f094217542ef8627126118c600c80230176080438546278c4e412c49f462787ba175c4ad84db0bfb24ec15585e18cce37e22efc3811275175e2c684ad09c21a7c8c145d58332253a250c34f128e06940d184a10baa0e2c3ea899f0332265c1a88993131a146c4d185351336023465c45d583320d3c4cb8351132626340d481a5068605142ea45cf9b821b546e244a18942251c0cc834f034a06a40d1894f06a2252c49d8343028a173a2eac1a50346173e333821e8943251c2e7858d0942172403a859b07161f544a38c3112be24c44ad81590b0a11ec4b1897b12d2361c3d884e9239112861c587d50bea00942e784f50b1a406c1cc87b30be6008c2e285710942120a2e7c1a5069e146c0cc894b06a2253a28dc1310a3508d623d82348adb1c647f445698b6e38aa2b1c15b0f660f4c7ff455b8bde007c22445498b664872286c38b0685140e26b8a250fd2288226bc7ed0fde299a259c74f0e9249246e0449586a23efa244c68d091240e42aa856120360e3c33d448987160e5c80d85590cf511c6487907088c31d84183445b86a23dca22acb7716f61ce45904453854a029414f441f843626ba05ec01b002602f21d3c07d20a607fa1b1c7af0afe220a1acc2af10590d06118869286773de4156897e864b1d3c36290e48647184481043158ec21d6c2fb4309883a125a183c5b70fa50ace2c685b10b92370438c914f1e6a013c14242b1879a1f1a157c8391ef10a1e2d9858d0fae0a1c81c42979fc23de2042c089010a009a149c7c70aaa15743eb8fff035d0a362f5836105ae17b42f18848850f18ec845901a84f31d4c257426380da111a08dc67302350986850906d0e61096e3ea8dc1071a0e2c83d900d0d7a492212bc3a10f660e4c00083110e61092602584b3087a18743e542418cea02742414215889217ac241420f8b6e1d443e9420b808a10da103c7b70ab61ecc2b4872b0e5a18742894205984a2e2c0568c6683f339fc446409984de09ac04c904083ef0e741c7831083e70d7c42541f18b661f4a0f6c3f9207107261f981c883d70b241b141e985920df48f641e587e640320e9c3a503a5075e1bf904283ab44043eb41d3800209aa0e8c3bb048e059a0e4c3c70825015e15c8056837b0f040de40d186da0342079c3fd01e507161ff82a683870e3c67e41c199860d0a0dec373082506c67bc847b019a134c7bb41a180023fc20b7c69f23fd05b61e886a10f8905561e88f7c829f) (ReplayFast.packedGroup 6 0x178659a87e9166d177e5998b790b771fac5bb40df85ae037a277c22905760b646148d728407105c20c8882816710a42c781090406007c8d784ef09da06a405980850ac7195c23b455b8cca137c23b42f78d421b8a069c2f701a5145e375877723b9034e2dd81b2801f003c0694503801e212a12dc00f04b5135e007877e8967003c2594471801e11c2042c00f0109046e007811a862b003c18a4287801e0a1a146c00f05190266007809880bf003c02f4103801e040a258c00f201512860078d768267003c099441f801e3b32207c00f1db904e60078138833b003c0ce440d801e243a1f8c00f232d06be00781ae878b003c25843a9801e4642175c00f0f290b66007880e8533003c40b4277801e40ba138c00f24a1070600792488353003c34d41a7801e1c520d2c00f2251068e007908c82f7003c3e440d9801e420a06bc00f0bed009e007802680ef01848b0402f871a1f0437b401f8496159c6aa40198d66048a007c01f1276003c385893b038200bc00c84d6805f007c49d800f0326128200cc01f1276003c3858018804716c42264019803e24ec00781c100320dd435b83c907e100660cc81950c962894498893b0382006400f85e9034a17d40d1872b0d2606a47b0802304323e5c0a582f08047066400c893b003e051c0a683690ab63c7c07a8a16803300640e0893a803300640cc801f1276003c1e190dd0cfa00bc1d4827102f6103200cc01f1276003c385801f1276003c2f985ef0bd206942fa81a309ae0364379864b144a277c3d78195130a055c1df801907921a4c39581a91426063c06b899705320f9c7bc8ef91dee20ec13b882f0ff60bac66c4019803e24ec0078019034e068c01180768533257c49a80cd1285070600f841e8353288437f89f082bb0f3439740d982ba178451240bf875a1d12012c0ad178e13ea00fc0d9003e02fc16080250c9606a206cc0bf0582253a00fc0bf034e069436083fd0552007c01184ab01b102fe05f82c5004a07044de87ed0c9626e20e0c0bf058a0b1c4d941a98d1635420bdc3c5053217f20aec5e114421f74514414f8b12145a05fc02512ee02fc4a787ed0c9625b205fc943127e089c01289770556102c207814f12f60ea405f8565126a40e4356811d12bd053e3ef815c804b0094205814f02f60ffc0c78bb682f7053c4b980250816253c0bd81c1129505ee012840b129e053c4b98687004a102c0a786a9126a0f5c4a7819512620ec4155897306aa101c445883907fa250c7bc895e829f24ec012840b02f616641c581a50032068c011838120361b5c350869f029e087a0bdc70712da253c0cd83ff05b105760cc896c804b158c49d82ab057e0b2416285df129e24fc3b6815d069e0aac49d82bf0592158c2ef82c5127e253c3b6815d0f6600640d3801f004605ec1e68a3f004a246a0bdc94f034a06a44a3835106ae252c4b9833902f6066a0aec94f12860f6c2b189310f66136c203895b1116223434f8839105e257c7bc893502ba3ffc1e689470bae361c4b689631b82140a354c94f12da140e3f7897289af140c26b8a1e8d171a2c3548a28856f06e415b488f8fce2e02339c7ab0da21f4a26ac6e50ce61b9a069c0d501a6009c09984d490f7199c15f80438442010c10d406580ca010c30f81a090ef0b7491148698e9a0b7c1a348558b920534848484b8b221c646e086990d1a1f1c3d1838d0caa40942fb48498cba3632413c58308f6154a211c15b0b6e13ac211863890430aec7fe480d87a643ba259d0f506da1d4c35c86bd1aee1e9a12dc4b30e32096a09cc3610271092e2c7824a84af1edc12b460388a2180a020c5890081146e1b6851a8adb16442b6480b878633923fac5891e691e0e3089174894f0e5c3c14241894e09020e9c39303a51a5e34b88da8fe711b48d147a9877636a20b4c3bb02d105de1f0817682f3223c0bc433187ea0cc23cac3f5109104e61fa81388a470564291478f8c1e391a141c3e105050b9e1bc82e68f0f0db46f84783874a272a3bfc5b7062a1f5a3bdc2df0ded1de616e812521cd1c2e1e8870a8753069c0d487b507e60ea23b9c3fd07511db61d783b113011d161ee8e4311211d0e39a84948e831be422d473f86a20b3c17e470b8d424372379c1a5034e1bca318c35109b5177e00c802301761c2c16285de84e30f440d381a30d4209c48ff86308e73053428947338dae47fa344c4f5102500962c6901b0db21b5c61885ef0032007c01280230e4e1ccc0a886888e6717bc00c801f004a06a40d180230622052c344c68908911c2636586d905451c1e8af817a8e0b0db46d14165876216140b246938d2627c2379c3fd0de51ade0d481a307920c42349c64b0d2627f2340d21f0b91192e35b868102f60de42f7801f0c961d448b387aa8de309c436c82688d6f25dc3f589728d0317bc00f844c8ca31b1c36e464b92ee1f844bd423d82ae222c4468291105e08f488345e18bc229bc3f58a6a8bc31f943f08a66883f0e042f043f1821a3302061c2ad080d02fe0ae864a801f030c1ba83f1018602fc00742d98fce25ea0e0c3f90d0d02fe4a385e9003217d40118369070205340c4894b0e561cbc4b9893507a61664067817312d2070405f400f928e003c4a783f101860d3c2f480190bea008c05d893106d20e044a5872b12e61a041ec8651019e175c4b4895b0b62)) (q (ReplayFast.packedGroup 6 0x106429246f3929a1aa61b6875321ea0fe40fe86bd0d721bcc35480d68de719743d546a990d2383c91b806e896b12843d2865d1b4a035a24ec7531a72157c0ff90f721ea1af435c81c11b9a035a0ffc2df1369035642587ed0fce07fc1ee83d901aa225c4d58905141903561ec83db07ba0e1406a83d907b60f7424e89950956277224ec9050ea607f437940d58206212c2bd8157082a106420b89ad13de283c06a8a5d11da16742c88dc1223222140aa867d1486228424e89d881ab16e406a916f0f0d07fe42587e702061fb42bd81ff113a12d435488e9140a361c29f8831146e22e428286f91a8e270a474ccd3063e1c6c1bc81c10eaa1e9a354c1ff096a212c3f687e7113a1a4e15383fd071607143a88103109615ec1498c310d26361c2e1853f10621aa445c86651e021412349c84b13ee26444ed89f509a61a4a25ac84b0fda12d444b41ff90961fb40ff88e914a614cc52d48e983fe23a447f42938f6633b418f83cd0e36155c2aa86990d1a0a4c0d783950dee1f4c35e81c091ff212c47f8a4d13f214e41bc871b1a1228ba47fc84b0a6614fc4fd8a3106f235aa474c103109615ec4748a4d1b0e20c429f88b91462141437c8d47136d23a6474884a91db212c52a853314b907fe42587e70fda040c2bd8415082e07fc53885911b8244640aa867d148617ce4ec80ad0be613ea0ffc25b10961fb452d84b3141a01f450188ed03fe0e044df48ed9096221c0fe89ab13da292c2e1880e83ff1cd44248495033a26aa03ec37900fa07fc39086210f4e34243d681af074e199c35c86970b9517ce2f98832913b212c47682a7038a0e2c1fe84b50faa26844f48c31148a227451d48ed94aa29c46e085030d321a3446ec7550e96035a099c22f02651276056849c8f83040c0ab8419082e1f0245dc505117620dc6c348658cea406a140c2cf06a60a0240dc6b909111f2e35387ca8a0b040c20a841901ea1412406c08710ca020c01341038206212a401c22d0456204a081c1031265149608c8891100614922adc6650f56107c84745458852156a081c8dd0fce25f440681030a8a206c47648fd948e14cc522481b87a616640ad85b723fe206c21f868d038215ac06c84f1214214c412088fc903747fc2db868d0d3215ac18a83070c7a046c22486ef103523f609f80e891f3185c39748f391e6268246aca230a8228622a2ca7114a61504299854514d1040e4068103248225e22a2ca5b096a232a081c80d0206151440687e3020515160c987e71445040e0818975032614ec46a442394b614ec5344103884618e42178193020604bc09380270a8a29b43f78a2a8a8b13ac08481930b26056c3da85b70ae202740748a690fde289a211c6390656187408488f90a8a29a42118a6c91f318e4195861d021228d451b842381d2108c4ac410392fa18e4195861d02b61ed42db906d22561d6c18a84410902040c46c872a91ef0ffc1538a4691eb3de44f048f38a8226a2478c8f114b2150452648f18a7614cc52840b389be02ca476c96b11d314cc4b248e5934a14cc4d048e3943a14cc50c48dd8326254246dc2710eaa335246cd1ff0ad61a340d188d78d7a1182211c7b30846042407448d58fde2872465ca5b01d6289a25ac7510b6e12d45318417243a083c4438a4b13da1bcc35689ab0b3e03342668fed030122f620b859f098522c635e820e913b134c407489986fe2042406c1931019225e3f687e714e122564bc87df12f920363f6895084930f4c2cc824901d2013c070843d0c32203206fc36101bd212e4b784b5833212d44a848179fda130a407c3e70d251f2619388ec88fb11f406b47c199b2161c8e44795a1fa111a343c5b1225512d634384b5001a1f944be427784ee009c21985128eff1a7c6e891cf0dc61c1e38682d889bb012c46b44b592ea1374343858b09c2003425685610e0e1a7c88c8dd1096a175a343c68712b912d687184b48edb111422385e3002610e2343c18f0d0d1c5621c87f48d0f1a1c2d9921d09ba1c523a2c4451e9e1ba238ac9570de624dc4b0894509a21a4a354c6a91339176e2c485c90abe1c646e091550bb61452385c64106351c1e383897c842f10dc21a8013042d1a1e0c7897d126e05642d787b10d0e1c1e3f089788de70f6c1ee898e8dd31af40f846b78bca120a225c437086a004c22546a993ca28b4349c0cd0d251a6e1cc8391050d1a2e2c685c88bef0b5c1af86e889bb13740c789368be7229c24e44dd8be6105c3458075099e13744ae89610b5a17dc4a283fd24560a1c35683d307a2130c499894120d222b2349c4170b5a40ec0c0468b92fa1a2c34984dd12b91a4e2f9858d0b92158434585af0f62056420c841712ba30c434f83d3079a2ed4499894912ca361c2c091c88d1717cc2d787b102b21a1e20c84170d161614442882d209613ec4a046478b5e1f422f9c9790c8e25842f985491289191e4bc86870c8d17562c585d48d17065449946878fc225f2325c47f04ed191e0cc89508bfb0fe414345f389c6105c0ac85f30b5a10643d788830b06161c2b98363019a17242af85610b663de441f8805099a1acc521898b0c8e29522fbc5ad019a105c26785f5898a22c44218f788be720ec7bc41b9858a06e433082228bd322642f487ed0fde1f9c65f45e9913217a464987e3192d17be5aa84d316c117a63ef87e91929) (q (ReplayFast.packedGroup 6 0x2dbc1778b7301ce2dd408f8a890356094c59887ef16e2096c149849d02da2d945858741163d094e1778b730356039c5ba83f301f20b1c0b6855503921f5c81c863b06ca4402126c2c71c3506ae08f8a8901ce2dd41778b7316de2b741dd81ab16621fbc5b8825b052612745b28b0b163e361c1ec8351105e223420382ad18662bd20d5cb6f023e2a241778b7303562dc48748b4f16b6200433e92210b2240da0d5c2ef16e60f1c0738b7507e600d4561411f85de2dcc08f87db15b9047e1778b7323fe15ac30b80e716ea32345538b6f03262cc41ee87ef075e2dc461b849d0d1a2c2c58f81af06a207f45ad833b15e9039e5b787e71662063420c8a8905de2dcc5b787e716621f8c5b88f7116ca0f1c0738add175a0b1c350816d16163e8c70d86f9076e149407a8b1f072e20c4167826b10de0bfa073caa707d61064544815716de1f9c59882ef16e643a45a783c70fc62dc43d883bb015a13ec4168833107221846b088e106fe039c8218af481cf03541bf805d12ce089c0648291059a039c0d58b0b059e2c7c08f8fa3104a0aac3fb81ad049906ae1e3831f0e3619f418981ab04a510665b787e703262cc220ac5a109a611ec7bc80cd0d663dda177cb6f0fbe1fb43f48b7516622dc4177841915b90bbe5b787ed166206345b787df16ea1fb459887e916e2064c5448415169e15e4553859d15ea0f9c177459d87e61b0416081fd21ea386c3a78749071e06a44e2866721010bbe55383bf02ae2d6c1f987af04ea3de4066822701ba20ec3fd8ac3105e2464164803506fa33641e08b0b05d30ba41778efb03a21efa2bdc2d90549154e44588391ef22d6a292c6a101f247fc2c88a890a27361c5b24505878e386a211c2c71bd9106616383c3082f0dfc67e44158d0a20045ad417d8c8205f21ffc5b707160e4481c924f09ad0e162db84eb0b221ecc3e1901b0e460e2c1c884d7249a40e2101c61d0869040e3d387ab0dc61c3432a81c081ab040c06a8415082e29b42ce8837070a080c8748a4109f6275407c859107fd105642587e304060e1420b90e90829105e1c283f3082e141420c86b909ad1066425841704060e1406a86bd0d721704478441784060e1406a884b020643a420b90870aaa03e4910867d08322904524880113a910661c284170846080c8438555244219f407c850507e6135c874884b0a76212c08189cf147a20045234417870a080c874884b082e1f8c20aca43082a48842c88418882f0354536859d106e0e1410190e901aa29042118103109613ec4ea80f902da33742c88a510a2614fc32b8a32882b040c425857b082a105c33e86a10be5108e2f585f104060e140e092210b2203541ff441990961f8c2a08a5487ff212c4b2854112e9080e42580d504061fa44ba420387fe0e1410186b9210e16dc06a84231095080e42585c304060ffe06a884b07fe29a43f18a7087ff035442587e90fbe29b2101c84b07fe167c282838508060354081857b02ae106420b83f309ae108c3d787e91192154c52c88051086080c26189a90d5a22442388a0a8a0b0e1406a884b0bc617942e185050fc61fa429285c114e2108c1ff85b7031a48744d5880f13d917061e384b08a4b212c28285410fc6170c1c280d511e229540c685b7243a23cc522880f13d1141642585c30bca178c1c280d5020615ec20a84170a0a0f1c2588a510a2641bc33e86a70d4a27542928a408a27040c425857b0df2069c45d89fe8a0b212c2e185c10bca178c1c280d5020615ec0ab8419082e29a41ff87af0fbe1f044648a6d01de201426186ad210e07942af85550b6e23c428981a50a290ffe52580d510961fa4524438581aa212c1c283ff14461f8c5158505207216dc29d8a1c8a0b0ffc06a884b14461f8c5158a150fd2289c08186bd0d7214142c881a3092e0554362867d13922004508450581aa212c1ff88d4892f16440d187c287ff212c06a87ef12e90e1606a884b071625443f787ed0fce29a45368c3107fe0ff452089a913d60e142698a48870b035442587ef101e292206ac0d510960e1444a40d581aa3dc41c28497106e167441888b911da14144748a048a0b2954081884b0af6141429f86f9229a28da2cec103109615ec0ab8419082e1ec42d08552892f03547b88965070a040c6c38497140a0c7c6768595148613ec35089d8892f040c425857b082e10642d081570f6222144508d8701aa3dc420a90e90b8623fc2ce84970cfa0c7c4a4459d91d227d206ac38501aa040c425857b02ae106420b8a2b0f6216843ef8885144e20b42ce88e30206164488c8155142213ec4e4459d8206212c2bd84170832055c442882d0b3a040c425857b0e4e15b44f980ef1a99167650c8d8711d227ca292d193092d0e1606a884b070a16742d1859f11ee266407589a4870b1bcc06a8897113a14941c287af01aa147407588cb04b61a4c50c45258ee203543e686f3112e22743d787f1125223ec42588ad12d614944cc89ab1ee22392292c84b0bba224429285c3107e203c402862b117922b64258a1514963dc447e489d8206212c2bd81570832105c2a98843113a03ac1538999142a0ff447a489d8206055c425857b082e10642a9884312d6224449b4897838a221c3a7817c8407040c0ab884b0af6080c45680c50d5a170c45e818d142905f6226907900da05f2292c84b0b3a) (ReplayFast.packedGroup 6 0x2a7420a8b3882771f9c57e8b6d16c62abc1ac885a825707ec61f816d0e1a23940aa85570fb613bc2bc813b16022bac5968b2f14fe2ce41f4859f0d66361c41689210fa21cd4095413b83f630fc0b6870d11ca1be42bc87db0fce2c4c5488b5716da2d8c42d845b0b3e134c4168b270a7e22ac09d8b4883f717742db921d038a1d4447a87ed16562bac5968a9d09a607ea47acb550bde2bec5b081fb155923ce40d831501ae1af418348f1858a271a379c66707021b7c20787aa85ff199c1c082fe856f1a742f285e3058a0adc37948ed88c6115c74748e59162206c06b48cf86ee165a44ac4a1112919ce05c88cf029a19ca471c65d0e3e1e8a0fdc47b019a07ea46ac8b1116a035a466c5b724391a5e35186970dbe195406b48cb8dca1b8c32a83a890d7155c43548c982da206c46b81a6917b0b1468148bb87b20f6c57448b9882a2d7a45ac22d19310ad61e482b4915b2d5c2698b62915302f413748a5862a0c1a450c071225522563a887a30cca225244ec3df07b22e92432c59f08f6134c26247cb90ca0362292c5b71a7104ee3ac83f70b7204ec92980c724860994278843f06061f2c265852501ae0e74356867a912b1d442b48895060d225e2988895825e4682447c449202a054a437c7050cce1e1a385c70b0255218e39887a290b72d5c5488b1301ea0592425c04921ad1dfe85f877f16d11f2e1e887170f95189e1a8862690632d847bc8afa901f168c2cf8aa2901b2bac7bc8b2c8ee71ed4114877290130f3c01380b1020a05ca3fec1470f55170e2e18ab485c71ff4171910a8ffb17b42f8910a8c5718ac5d347f7836a0b147f247d78fae317c6498703190d1f5e6448c610dfa31723ead12d0a351f062cf8b628f4b2dfc2a08b6c84cb155c132477f96fa1c0c58747418cf6035a391ca9d15561fac55646f7954a150455546f38d8e1b7a1f2c3df07d20f92353c4f10a611a966c0885b0a210b8e1718bd88bfb13c437b41f3826207ca2a7c12f0bf902c6058854e8d2b1a844104693856e0b62325c229057609a2321c4eb0b1e0fea315c7030dfa2e822fec127004d17ce2f98b7f0fd22e022f9c7df0fc62df22eec5dd0fda223a2eecb390fbe2cda2e1c351156d17061f68fcc8b3b090443144098e6a07f2182c40906de0c122bfc40d03f907960d786bd03c915e61e887d489df0f44350816d187e1c3427741df857e077c1c0821a89131b04244921d0aaa07f43a787490aa607046e6424b987e06ba00fcb9b0496007c87e864a8aa706bc872454f816e009a292c6a70d2a035a283c5070d820ff433388b5201a1d241d445138c861dba0eec1dd010638ba0dbc667070206da264c3810cce1eac2cb87ad213637d465544a9876e059a211c19d083319741bc8b828677138460d43138cc20afc406925886130ae41b88d4281ab0a0c06a42ff858a38da17dc6670f49035606a88cc850703543fe425381aa1fda0d5c4e3224d05de1638176832f0f0c21141918afe1c0c726418b8c82254a08fc3bd023d05de351908e823f089c0bb411d8b3203e2073c0e70316094c5b8854915ea0474155811f16621fac1ed819716e62b741d7819105062a220c8c11f1662065c56e83af04a62dc43f58b730316039c2a48af507b604741558191079a1f6458586cd0d7a1ae41ab8497080e37f45b2411d823a2b740d5819784a62dc407387eb20962dca08ec25316e2062c073811d1512065c59887eb07b60ebc1568b73050732341e98aa70bfa2c7c1aa8282823b094c5b8818b01ce0eec08e8b310fd60f6c1568b7303220f343ec8b0b0d7a1ae41ab84db080e2d3c446869f105e125c289419181ce094c5b887eb16e61634618901b169e19f4012411d84a62dc4073818b211205ec3568b7316b60bec58586ff0322161c1138f79023a20ec417891903a2393217dc18b07e60f04209836f15850bbe3a781f084c720ec41e87fb10ea3b12129c253032a039a129c2ef15ea094c1318b0a85df039c2a4818a8507154c20342538316039c08f8b31031e2a9c13c8b1f06a20b3c1298a890762055c1ec85b3209600345b98b4f0f5e36445b28589224e2d6c2678f79019a16b423d883b107e20f40fd87fb100a21d439a82830991098e12980e7031609e42d9921d06f2165c561425395ba2a24073818b04a62c2c131854915e9098e08f8b3101ce062c13c8b1f06a20b3c1d8815707b20ab411384db080e2d3c445888d052220bc3d7854f1b0e35345b98b6501de12a403a42539512047c59880e7031616cc8af8b73243a2bd40068b4f03cf1a14012418b96ea094c5b980e720962dd41298b730f62039c56e811f16621f941ef8b7122be2c2c0c58a8903ce2bd418982ef04c62d3c58f8351059e136c3d48ac316ca199c38c8e4e84c7039c1318ac285df13843bf42638cce457c0ed836b04360e1c43d91cf0d3207320f3cb31055a079c1778aa683cf063c073418b96ea094c5b980e715ba047c59887e516e2457c58583df0f62062c2b591ff248209c40b78aa70df219f45b28655169e056417f8af50d7e079c58f8351059e098c18982fb08f62d6a17dc57d01ce1b9432684cf06122d02131c3af11422294454829110de202417d840683cf1afc3f28b7101ce079c1318313857e2b0a131c2a30c9a098a17fc2ad05df00645ad419183222a9a129c7e103572cc408fc19901cf)))) (q (q (ReplayFast.packedGroup 6 0x1ecc08e80f90d421a540b690430aba01e44778e051ae60cc4182498b907620fc4178919100a12a47268493098907e60568d0109f5030e1ed8351059e07e406141698b0a02b40b484da86b30d6427d4989855a00624c2c58521bd260e7e084591d2d260631e897fa25a0a8a12cc25903ed1dce0ad83cf0ee525f63a881f081a7182c06946f390361bcc4bdc5e312f50c263ae840d03820c224bdc6bd08e1070e16086c1038525ce5d682e28497206c0aa816d187e092c2aa8972875f3f9c061c3af07b6030a4bcc6ad036125de34283bd10c124361df8685044e218245ecb110fd22c3a319c3c3196d0bee5af80cf16350bde1e3921d0aaa15fa0e1c0f3121a070a171c3cd0e360c7c1b082d70d321a345c2829905f508b60cb82c702da1c342778bad02aa15742aa83d10d421ecc17b88bd0dce31fc70b822d0c660e5c00b82e292eb210449388808aff206c2bf8699203525ce38687d30d7a035a283c6c10a0e43d4613496f950e13ec56d487ba3fe16646ea861703ca09c223ac16d1036221c062863b034d0dae0b680f91036069c2aa86bd210d04ce57d8c3715f1003e1b582bf03b621ec0078475026636c24b6cad309f629fa06fc71b01bd1c966e085030d321a3414c406f8f560d1c1a286670caa01ba095c725025525ae2c89255070925a66ee880092cf1ab435d87d109423d4a4b2c4f11369258e55787e71539258655787df1559257e557895d8fc62aaa4adc7e714fd256656987e715c9255e58987df1621254659387df1649253e1fa90c8929b29cc0568a9492131afc484494b83b6443423a49499522251e3ef8a8e928b2d341408a8292872a3c3f48a8c92832b843f48ae2927f20e4489486189f602b45e242ed877a1a143d784fb015a20b4419891f0522218417641b18b4606c249dc735102124de34e898286e70f1c38d831f175a06f41b983951709242632b86e4915b2eec53c4827952202b457240a1a19a02822cfc7af104d05de164817689a7134c2cf41e58bd607920fac3c92311077615f81dc836f0b140db406583ea019244ec3dd11391a561e8869489df2eb4277432380ae039a0ffc74d03fd0c063cd8322851b0fd4146423d877608f2130c61d04c105e61d7817883a7074c18043df87b60f7c57e489580ae2b5a3e2c81b079a1bcc0d385570f8a1a640e0831517111c963f388ac8cc7198c10746f3879a069c3e3466391621ae444a4481859e33d2184c3cd0e4a1f1215cc3bb02ae0b3c3314233855a2bea095cb2b09a62cb2052ccd30e3e035a026c481046501260e6804d009203a202bc12b078602940c68309057a0ae402b46799fde34fa209c1f502a5029609580a5082604042f983f30cd70b0c42942b7926203343f48b6082ef02343348908814b04ac209810101d6239409583c303260b1c70d8397032e0dfc07586670de60adc84d8679011a05dc052866a8cf304ac20980eb078616fc1638e1b0de60dfc33387ab081e22f415b88dd0cf20e6c1cc84e50b1e07ba49acb490fbe2d1a499cafb155a24a60668b6091e32bf455780cd16c523964728aca845b1b9c37186551b4e08b436348b996461fa4592459795f21fa457d44c995661acc55f441382560b1c1e18929031a13241b88413072e165c10086a1175a1fdc56587e310b72be455588b916a5165e49485f3025613241b883c3058e17042cb885b11cb1f7c564485b825613241b883c3058e17042cb892915951326494812b07860b1c2e085bf0992047407c86a102da216c4858fdd1b6e239449983971c2e23c43f18b690a7e2d12499c413028e0992472cb7f16da2c4c5488281164d216e0b686a1040204741e182c70b820dfc61f8e1b0e1a0e5c70b88bd0de6239427244c9925217cc09583c3058e17040c689290326132456587df10b523c636388f09227244c57e492982560b1c1e180eb19fa3d9c1bd819306e224a2498caf9019a2d7a494cac1156e2b1c53a82811569214e4298ac692472be47bc8b5e92372aac3f48aac922b2d7c5ac8b1b150a0a04583491396c63de455748e5814a2392488c0b102d6488a46aca991b0e29ca15cc06d1fe6433c46a405785720f0c02b85c122f922a635c80d68b3f167c7de463f8cc2035a052c63f014a22a481848ef83a60f0c1808412845b08b4477490f8a5e054a029c13f028a014c2a7490ba0361f142c8924692130dec1104079857208a41e1807892071c045d440378f6a00da053c4eb014d24062aa913a81db0e7407690cc828713c40a148ff8bce400a47ec767069123ee0da81f71fe923de3208de08ef713c43bd48f5a25a31cc1a4487798e60992425c0b102d604de09b88768ef71d7c3bd4099a19a026203cc079109609aa472c08d0cd5238e46e84a10f4d23263d588c90f59235615c822907863f5c03c4069a13601a2464c61f11b922d646e87aa8ce709bc30d82688143009c05880a0825716fc0958bb71ece07ec350816d0fb60e1437c88c90ce622ae59a8a7f162a2cbc1408b008ce71fbc5b48b23151a116c58741fb8bc204ee3f787ed16f904ae0958cd3175a17740fd875111c62352095c12b040217742db921d116207143a882a7116a0e5c44a867310b61fb45808aeb165a2a74597813b14fd216e5888afb16c22dac5568a8f02770d646c3412b83f61f6c2bc8c3f02da13bc38688e5025604ec5958aeb165a) (ReplayFast.packedGroup 6 0x311c1f08c6a89af332c36184d688ff1d4444b820e84ef1ed42db84eb0ad2049c097847f04ed263632e898c8867163c2194871876e21c20fcc3bb03f10a5e2d682968bb744642ed48558b1221524bdc3c72085190e28e864292cb17ac4bd4079a1d201e2357c74b12c907962f181e484570b9435740b5816a08aa33cc39d0cf1098e1f0826290a30f4470b47cb8ab21f2a069c03901a513b62148d4d095203bc05184ed10a2185c4cd49a596ae20045b1472b90022d7a276c8511aaa13b43954881857e22024d1c6170e5526860a680e88adb1ec459c4125821215b2065c1250195267e5b587eb16d126761678d33112111fe0b0847e93330dfc4cc499b985a40aa4ccc8490339265e34f88d688ff163c2b8847f04ed26564138b5693272a4453f87e51519264629b8b7e92eb129c33d4373863e1c6c3d686670dae0dca079c379020e077415f83cb01e648748678bbc92df3dd43d5493f879a24fa2f0cadb0bc22b4c29980eb01cd03ce07981fd073a0e3c1188d37035d25b61e0893f86e2410a0f9c75903e51c7e2df80e70e2314ec8f8457b857e15ea175c96f16990b5e4b68b2a851b0b6416b8361051a0bac0d484a704b904e6146871f0e2204e425381a905b2097249dc5130f5523c614e910715c50bbe17781828d5f039c321c6af0c8604ec0998057127624fc0c988f115c61f7c57248f191e224ec49f83e70b46252427d882d10723de40c08b630fbe24a24aec53f1691251e41684fb128d24fe075898e927723c40c986f3127610543f188e916bd24ee02b8a9115ca13ec49f882c91e323c44b088e912ba2abc478c0eb0de6246a321c9750d5e04cc09d89910c8623c45ab87df16a923c64748b570fc62d4a321c37121d217cc32188f10fbe2dac5b0853f1a4624ec5a348f18326015c87485f30c86264c5c883e70b4623c40c0883b105e24645c083bf19b22b945b68b630a7e14045a487bf0cca137c33e8c850245264e8748948932303ac379898f85c6214a4bac6af027625d24c6c6550da21b5c4c1c25d01ad25d64ba8aa101d6038c4b04975954243a448d42e387820b8a357c0e712ea0294357497593ce1bcc0fd45e195b6150457041d18cba1e8a091cf79107620bc0e8812282672b9c2f0813312ea260c3ef8afc93072bec38d914d04ce14fc576497582661784075807d15e625ae29980e684cf2bec7b88af2826704cc3f68aea814b0de44588267041e1ae40524133827616fc099819a8e9b1d3457541338bc21dc409948738ea220422f0caf90fd22bec2f087c195f21f8c57e45e18e4e1bcc57c80e706df14dc57942e386de0b2467e413b85c604ec0c68aea884717b46c142e385c604ec0c68b008087086c0218ff685c7063409d82e30bc2108c641872705c6108c0fd45e1838a063437985e08d7b197c5c942e385c606344f344c38e762c9a171c18d02762ce409d82e3175a1772171c6af01ce0de459685dd0d6632a438d82e31656342458a84c316511abe47485dc88eb14cc29d8b8e85a71cdc39e8b22845708ac892413b85a604ec0d3c7ef161d04ee16984030b7e04ec1e68bb70fde30c40628c8d151a2d4c23a881b0d7a2b845af81a7189220022d0c5a10f8104ee09d82d385a61abc5d6824b0edf1f9c58946af85a61abc57382930e9b1f9c57e46af85a61abc3f38b13038a096c390c0e70d6314cc58446af83121abc14991208d5f100c14980e3063e19f43f38959004a2d5a251c74d1b490b9e1bc872105ce44fc3d387ad05b619543b742d385a61fb458842d386f2100c2ee8bf503390b4607780b8859b1b04251427f859e0f8473f8872819316bc3d883e7044e0ed427d882d107224841488d6111c20b3416982d102260d1c39a87d10d621abc13f80c8929712ac2f4418387ce060a492c3f50d82416425382a084ef163c13b48ed8cfa306a23ec36d02a50d3625c8fd1086211f209ec38d0699005e00b801302791b3636680c490c32184476898290c3114422e845f1d211a0e02784388b2b2734882450d98de087a16ec14d1c4e1ce20d6c63b01ad03fe2ca869f0f861c34618838b1ba2206c0d78cfb01ad03561c6850c81970b7407f8fde8193089c1da886103f2238434181ad0196032406a48ef844e0eec43048d79036221c062863b092d22be3468699038223744b2440d903625ec206488187d620e449088e11ac2031c089923f18a22202197c119065e2242145c28b124910ce25c84bb086611fc013488187ea252a024c3d30b32484402444c3910222bc2614453872a0e7416d84528f8b206c0fe921d0aaa03623b1c81b0ff623cc26b83150e2642aa206c81b092e068c34c840d03810ebe1d78f788de7235c3e2430990361bcc87b87630611217e05189848e7f1cfc8078dbc909b099408d901a8e7f03d4380873e8ff713ac4b5474fa04613ea206c40d23c51a5669387cf1a5d16962d2922e850f0f34143464f8d8207f43a789c48987169423d84d1098501ee274807a8c7f162428a460b92ea2242257c65d0d3a1b9a198c3f9095e40e41f8875d0ec61ae431f86e685df210c2cf42d58b5a134414b42838d220c52128c2cf0c9d093e0e0901a83671af417740ab8f5e05640618685055a089c1d983db1076210442f89190ff605e4128824f0ba60b5406580c90156182c141884d03650c1639e849480f308a41f782c70786)) (q (ReplayFast.packedGroup 6 0x1fc15082b701f23dc417483c71f4607ac1558abd14ea065c1f6837f0812056411380c9033e07e2174c53316d90ade0c982a100fe0adc3d287e305d10ade2ba80f9054201fc3e0895f056e0c8c0ac83c70b22488433e82f7059a1ec43f18a8d1646255457083b70952089c70f42b783260f1c03f8329056e0bec3f18a8d16d2409c59142b780fe0fb41b285c1058e0adc4c88b6c86530f1c08085911bba01fc1f382f705f61ec43f18ae11646089c1da80c485f72dfc0678b2685ef01fc1f683650b820adc1558b57152223bc57242ed8a760ba642d8b7e859b2b944d28a90856f05643f18b5312e22a340648ae0854301fc07c85bf02de43a434f8bb712c637040f2822f1b0e20b441c89130fce2032117c95b1521079659787e716d9073659387e7162906c62ba807f129220b40d884a882fb1a3c1e28cd5096903e60be80f883171994214818b102105f603f818d0bb903e607c807f0326177207cc07f01f220ec41788390be617742df89490aea12a41bf817d0362015c163819711ca199c3d5909b226e144c372817709c906c64ca87df16aa251c571417d80fe03e441d882f129215d425480a31a9a03bc0d8817d0645070e5b587df16d906c603f80f9107620bc4a485750952028c6a680ef00fe17cc2ee837f02fa039c43781b10f56199c47241b180fe17cc2ee82e5083e1d2c47282c90cce32ac3d6850f0c3e266c398417d80fe17742f9837f05ca147429c89350cca453426f86bd2136365439840f992c2244c3ef88e112522bea062c159133901fe03f818d018901fe06283f300fe0f1c0be80f901d63dc443d80351526039c53a83f1204e2b0207cc0c502fa01fc874819301f22a8c54d8aab154229cc1408aa5020216444b48a9481f303140c980f9039a039c0d8807903850736466876315d22be453c828115e5070e06290e9078e0b9417d81b103fa25ec3e28735069e242c7df867d16322b444008a7c83632ba40678af881f3031487482e50362039c0e180f90c6506c606290e905ca486c3b186ad122a06c458c894516a5070e17d81c30a762a320e1c5751ef220ec41784a90a7625520bec0c51ece039c03f83c703d60bdc206849d21d20d940c98633038605f437b41c386de2be20bec47502fa060457081a38a6e2b6a0c0c4fb105a20e47bc8abe82fb2d4c29b8b4c80ff0314172817d039a06040e1822f1fe625040e182c11ece039c0c985c1128643b41c782a103ca1fa45af807f16a506060e6891b02b205f4407859701ba068c1f381811076246441780c51ece039c1b281930c66250c2ba8941076e353442982c903ca1ebc1748e7e83cb14ec5be41cd8d5205f6062817d1172246c0e681fd119a1cd40738fbf04960d3c0e782cc839b05f448d815911720b3c062880f07e6165c06e83e10346060441d866b128239fc42987af06f62df41a98d4083470adc2cb417d818a0fcc0be82c1082e0e3c0ee864e82fb03141f9817d049a15d40f282e506fe07340d18abf156605641f38f79108229d45588ab715920edc19441cd86fe0b945568a9b152e2a5453987af07720f8411381571c460bb44168aa1152623c46c38d4d0592199c0518aa501de34640e6850f133509361e1824c8653089c16787af07110a8690e85610aaa07f43ae86c112ca06a464c9081097a184c238424b859e0f8c19741a38592199c0e68d190dbe1ae43d587ad0c3e06ba0bec193018b0a840d18c8d018a05f459a8b2d14fe092c5978591132e235c0aa8b2b0cfa2004569424b8a6e0a040738f671629068e1258f6703460314150840d1905092e0628a9d162a068c59a82a1019e092c073427b85022cba125c5bf033623642a08b2e83470314150817d85e6096c0738533165d031615087ef049612ac44380c5191a18ec0be8af9151a0ca440d82cf06a209ec37c81a31af62da213dc3db0d8a05b45a986fb15c105f612582a105e605f2125c7ef0542092c13d832996463d9c206871e84f70d443f7824b15562d7c13d80e70646233457083af15f109ee12587ef16be0d441678aab07ba16fc44880bf092a046441f883d0e6a201443a81fd0652037457c893104f6098c1d784d31a822b845a988b70335092e15082f30912092c12d849d01ce0d742998af286bb0fc41ae82ad081314cc56d43f18a662c721aec0bf0a662a92189c40909290a862a981fa83b725940ed422f8d8207f41fe82bb0452261c1f8822f02923fcc36f835d04d908be15d900483b7076c1b482a1124a08bc18945538aee154c0eec3810cce1abc19281dd0899154e2bb83810cce1abc0be85528d5f1d443d545538aa6039c29c8b290aa62bac2bb808d0aa6039c2998a9d165a2cbc35785451655154e35480e70aee0e0433387ed0f561cd42a9849515591af62f184df0d7915de2bb8ab88d5f3de441f88050d8515de3f68ac8875b0eb46ad4553964a1fb458a44f9864a25d42a943bb877615dc05681671066229c41b815709f1083e15383950d5e0e2c3a8820f109a099438b87c689f313e423542f985f23532179c8b1054e0e541c586af115e0bcc479478f859e089c41a8d86805f157c01746c3819a21920e6cd1900861e3c0e680132061098e448811902b20eb405f8351059e098a2b4c38f138905f60be888683ab06a460d40f987e60f1c07c86a102da155448581d489f313e444943e587ca) (q (ReplayFast.packedGroup 6 0x8458641c3804214dc5bb407f831201fa0d3d0a1038101fe0ca802100fe2aa204dc0cd16b901fe0ca8021034e026c03f81b18fc22dea0d3c09b034e01fc0ca802115ee1ebc13186a91641069e0ca802100fe16ec04d418b85a607e20bbc08303c238ba09dc021166504ae0108193166501fe010807f032a2bda03fc19500422de4010809b155205640958b7b0f621f945bb856b23fe09c43ed87170d1a2b7c03f8b2102321cf41a8827e80ff008403f8ac4825700843ed8adf055a04ec24e812a8277008456f8b7706ae00841d78b5c826715f411a412b817e2c82064cf7916b9026e0c98021032a2cca03ec809002a028201ad03d153900ae1e780b11ff9008601a802b0b7e17745db80210e4e0794474896a804300ac010876f1601015e0ac82ee806b00d402b829300fa0294073853300562dac3f68b2e80af00d4015802116021fb4588825b05e61c8201ac03500ae1bcc393871e80af00ac01081a7160100d60fd802b8056026c1b8837300ae026c010896d027600d44af409b80ae00840c68a9880af00ac02b837106e6015c4b6802b045605d4874803505d9015e01590e9006a00842df8b130fc62c3c04d80570191026e0c98021005600d458987e3161e2b3c7b88b090f6243a458285a314f60eec583402b813600d42f9802b04560f04010864305ce14cc0e1409b806a00844ab40358326026c09980e7078e0fcc095825b006a05da095c09b026604ac0734133a1d2062c01086f3119a486c5838a99160a25e4099412b813604ac28e85bf0e2104ae01087270ec62c3c29d80e68137026c1f9824d080600840958acf00fa17820c5c021095604ea095c09b01d6039c095802102ee0b8c35841778a662b02095c37f01d60084259807d13322bfc53d8a99112220ec41784fb160a05dc29c8b028137263c01088bc80ff196c15b40218136062c11684ef00fe06c44ac807f0136062c0d8822d039a0624277924103ca05bc86991ff0ad61c34138859902b61ecc2df822f004204ac3f3895d087e07a2095c0a30256258c33e85bf16722cb459587b1046a14fc2738b29087e1672117c9a111b625aa0e6c07f036208bc15081e51b0e20bc44680f50522026c0c5822d09de168411d86650a66039c3c381cd05721ec43f38b2d07762caa15cc2cf0aea0ed459c82cd01f20d4412282f8854301fc0d8822f0522026c0c5822d09de370433e82cd0fce2cb44008b2a8523026c0c5822d03621a7c36291191ba21c3416c834101ae195436e84df047508fe1b68299105508ee03f81e50a7e2ca43f38b48845b06c403f89e683d313d42ce41b18136062c03c90e903260f1c4bd814706ca075c0f484f700fe0b940d8867d244241bc2ab85551b6e14c44b541e98316026c0c983c703ae01e4874807f036219f491085910f4a1f8c5b441b1859a1f8c5a98a8d0e562b820c5c22d03620a84333837d031601fc17281c300d21eb430f81e9011a14fc49a41b180fe23920c5c07f0bba064c0c581b1045b01fc2ee41b181360f0c03f81d70be5062e03f85dd031606c2100c37d0cce08020d8c07f129201fc04d80e7045a063416083ef0542075c1bf838d071e0c0c15c87df0bde1ec41db81570182026c03f81b116aa2b8c4b08b6112a220e405683eb10020b3c4708291018e08ec11f82a51da23b0435d86cf11910ae603f8b5717022b9434282cc854301fc2f9422d8be60b041f781d706fe156c1c787d504021974333865511c61aec4e242018f5a1eac84d871d083e0b64840418b8316080404d82c107de01fc2f981b103ae0dfc41c838f031a25844708d611122031c0898951054a21a442482d8831701fc1008a9100fe17cc5ab8b81132a2b94342891f0df245340c5420180fe17cc1bf807f0be614740bb818b8a7224d20bbc4df031503e61a883ac8193065c11682c7049a0e5c42884e5113245341ad81768137026c0c4807f019203e404d818d0e9a16fc5db822f02ae0edc10081e51b0e20b415087b10a66039c191886f12b207341138e22854301fc07c809b01920634117874d0b7e2edc5ab8b3907be0a84073832310de256485e863103990a8603f82010a660792100c07f045e0edc0ab85bf176e15e46e0872512b219f40e6822704021ec43f38e23105a0b5a100cb57004a2ce20fcc4c316fd032607c807f0b7e05bc8748c310d3e1b14100822f176e1d341d58dc10df225640f28533044e039c064886f039903266c3882d02ae116c2b68e22813703e43d9807f05ca16fc15080c9176e07e40ad827124820f4c8ff87db0bda178c2f5865503ca0adc200853301ce236c4d0802101363f8a15bc36d04cf0a643d541f9a0d603260c980f9056e3dc403f910305ca03245578a97154a0fa446a853f105a2a7c49088990e6a1f443598aa281930adc150807f220603e43dd80c915fa2bbc53c82670f6214cc1918acd07762bc2064c2a1056e03e47b884030f760f9c06480e7064621bc0fc82b91506105454242b98f620f9c0ac83b7057210541748d87105a2c6c711822715b10ba658e8adb09020baa15cc3b7112a2c643c78b4c83f303043b8807f16ae2a445b687f115ca2654593853f1256089c5a488e7057219943298d1e819303e415b8f7100fe0ba406481f90a662a1a0fcc7b11ee20edc2998b1d158207e430586670d5a33720fcc3e715b62c7411380c48193) (ReplayFast.packedGroup 6 0x1e64120424988ae2224808822c848f13ac2c687b30b621a6c1c287fb0ae219d41ff83150dd212c2010c02108a9091601084b6848300843b2423b80422c8211ac02115ed08be0108b50845b00842a3422b8042152a112c02109b1086e010854c842300845b341fb80422aa20fcc02115bd07d60108bcc83cb008454541e180422d720efc02116ed06e60108b7a836300845a14189951e1fac54641818e5a17f20b9c69d1c7505be3db87b901ad05ae53a8abd1562060455940db80422ccc59083511619026616283d109de036c04c415b87160842099c2c50fee2fec7fa4125855619bc12282471d85041623d80cd0b52161c4c58f7881db0ab4284407d8d3e1b1448084dd183500ae0108037005601fc0738195031203b45868b3315be2aa45bc8159020a00843d792330a4a01f2084c0210fc22de2076c16f019300840c48195006e00ac03f80e701920cac09286f916ba2b7c5548b7916a2174c0848917055e2bda064c0210312065401580ed161a2b7c5548b7916ce2d4438185d3122e20e408480c915ed042601b807f01ce48cc0d840ed80420924076819500fe039c01b856b11b61e841c0815109ca21845f940ed80fe039c01b843f04e103a60748b9f0dfa2e8a074c6ff1205034606880e8806f065401b40e98b9a3ee43c28fda81a31be43bb85cd0f223eea024c7b1026500de0c1804900fe039c0ad8599134247fc06884eb048200da068c5990ad6491c1e98fdd01b201fc0738049028e47fc30b872f09e2056c9218037806e2eda024c18300fe039c024814b01a1012603f80e702d603a48ff868d02de15ac30b802b00920f4c2cc807f01ce056c0a9810920c6491c39780d909e2490c01b912d09ca03b4399910e81db2184076416b80fe039c8ff816b0cae16641e9868d01b21b241838bb682d701fc073816b01d304fc068c0e9176e16dc46c80d082d700848ff868d02de15ac015804907a6166403f80e702a60424070924708ee036436c86cb04460c1c5df41279f263e4422b812682930084562412780423e4c7c88f1d111213fc80f40f3863625fa076c02118fa008464f87e5194102de0108b3315be0ab457b40a180422c34599835716ed01f657b80c3164100ae0c9807f01ce03cc1e7818900fa0284015840f104202c603690ce80570284114807d031201fc07380f3079e01b415d80ed028e049c058802b0c9619cc3488ff3016e3f4a076c2bb031201fc073806d04520f3c1328ff320ca433c015864b0ce605cc3488fd3029a02de33388b4814301f40c480dc80fb1f6c0d880a100fe039c079807d1162112203ec07f01ce03cc03e87510b6e1f6c0c48195025e228429884e70dea1dcc0108b0d15ee2ccc5bc8aa916422d9c5ae87af02b20d4416787030b5a3de441d884310da11ac17e82d116a101f63a885b70262146c039807c814303cc1e7807f01ce03b411480a10eb21d2c22082bb081e2084015826b016e05ac0a481272445052615d8229072a19e41c0808d037215ea050c0f303b601fc073844101da08a40c483cf2486099421f80a102e6212c48880b1072a0b8415d83a902921a4c69f41b1804206540d840ed80fe039c076852f01da03cc0edc147102103b60c481db032a03b40eec73501f7008457b8b7b1552348c5ae40ed80fe039c1e780f30fb6076c220819500fa490c132855f087e02840b980b71096244405880ed1eb60b841d480fb0cf6035c17f848c81f701fc07380f3087e065436385e501f618e42348153070212320d8cb33020b06c45bc40fb8cca218a050c10501f602820edc07f01ce03cc2db8751088201f40a3887280fb14c4921826509e601f20d3c89f01ad03ce0ca80f2830b18ac5d741838042177a079c02116662ddc3ed87eb16f101fe0c98057831200840c28195166606c4010807f032a015c0c180f3158906160c2819503d1061603f8c37030700840c181950bbd060e010807f032a070c0f24179857e0e0433380df070e426c49d407f832a01fa087c10f0fba1f945f4410f982e1fac5f5407f80422c340c98021027601fc3f0810f00ae2dec0ee8ac4821f04ec03f8057021e00843dd85e90fd6252c0fe8c750e862eaa087c021027601fc3dd80570bd21fac04d8c0c81bf0e0464d40698cca1af4034409b8d820ff415f81da80ff00845bc8021013601fc02b80df021e062402482710caa060c5cb802102f22f720c1c65503bd05e6010873d04a2092c1a78bd7039e0afc10d410f80fe13bc02b40df80fe15ac8ff82710e2e1a3432a82b68137008403f80570136037c65e8185004247f41898c7681bf008402b848916f5026e0108c8f0912324203fc07f013604ea068c59902b615ac8ff92470482069a04dc0210fca2dda03fc18900422aa45bc8b7716f601fc0678b2080ff0f4c2cc857f00af06540108af703260624010807f03c2015c0e680d115522c8406f8adf0042056459987af1122210404d817881bf00841bc810707962b140da81f5058a199c0fb82691f1a02c2068cc3703d1015e0c9818903c201fc0e6810701be07a402b80b9804206c459940578796041c1b6810f02b60fe4827875301a2089408980210f5e2aa45998b6716ba05642d483e7076613a4066818300ae0a245a882ad01722b7a0f4c02116f1078603f81c3032600840f08021039a2de40f2c72716cd07862dd813a839b))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc6c38a9f167e02fc15980e681f711ec14b40cb8e2e473a062c439233610da05cd11d239502de3d7811e8137028c0ad40578326003e00781df016e015c3ee81b880af026c02b40b7817201e202bc0b900f207940078057016e026405c81df018a1f740dc83f305860522062c1f903be08ec0e682cf03f60f8c0ab802103d21ebc3ee81b9119a078411a8ea71ef102e604c8f67037202dc00780c503bd026605b800f03be02640dc80b9018b1f740f483c703d6052205cc7dd00f1026604c81cd013703ec05b409981ce015c00781e5013207ec07381df019e08ec4b280b9046a026c0a440b983c2077c0f486ff0b0e039c29b821105ca07ec7bc8105107608bc41784ed0889026600781df00ae07ec0678099047502de0cd8057801e063405b8057030502de00781df01723d9c07380b70a6e103410840b9831a003c5db40b7831a04ec00781df0fd607a204cc40d1ece0844035c53701cd003e062818d018a003c04c806b017206e2035c507033a01ac17f81488133031409480b7001e0f441fb86a1203615540c38149036e05dc04c40b7816e04ec0f48101120a031205bc18d0189003e0f281f9018a055c00784ab033a241411a823b00f21ebc0c6813b018610640e6400f818a02dc065800f0291032e0dc80c5031a02e6084813a816f031405c822f031a06e411a81f9027602dc06581098fc201e2065c1b901960e34618810881970db409483f7044e06e41748339068e073c39a80cb0d660782065c3e905161f4205cc0c503ca12140dc823507d2063405c40c5818a08bc065819b022607ec0dc827503ba22640d881e108f61acc16a411383360dfc062822f03ca08d40fa83ef0a0a07a440581f9015a1a1448f86f901be052205cc275027606e43d8822f03f202dc0128227017219f40b481e9063e0732065c0c5045e07ec0f280cb03360dfc0b6863303f1032e062822f03f6079411a92330a0e47f407381f90e9e08ea062c0cb018a08d490e86c103fa0c942b08749035213e432e9081033503160f280cb01fe07a41df87af03f6044c0e680c5027607847bc883b105e361c10882770966039c131823a818b0f9c1bf80eb0c66039c0f081f91ef2089c41d80c5105e08ec6c384b30421044e065819b01f70b8c0a440e39b0e40040c840cb81c60734065823503360dfc0dc81fb03ca43a40f4858703c203ec7bc86b30e6a20ec4178919053a361c05182110f4e1eac37c870f0e3a195472681a902460d340fc86db0d9e1a5a071c19b03f6032c11a81b901c60aac163826b03f1038e0cd81e503f6032c11a80e303d20efc2c381bd022607e435181e102b63de4051909e8227066c0f281fb019608d40dc80e303d20efc2c3837f03c203ec7bc86b30e6a20ec09182250f4d032e0cd827507de07d40de819b03ca05e413a81f51f4607a42c381b903f636d40e683ef06fe075c0cb838d07220e4c0fc8303025a044c416891719b20a746c380ef014608442c780cb0a3205f4092899b08660bd42de849f1c9a098433f4113871e0e341f785af07d620e4490817f11c2044c063834718a23bb20bcc19b04ea07d41f7837f03f606e40f2823b03ae0e3c0bc883911c2224406380e7053e156c896417983ae0f0c0e6882d1b0e08440c08179029106061008148823b04c43af82df22560602080c7e1037103b60c9802a81b7056c14f40a1895e0b64465407983d2008605080db031a0474080807903f607941088235004207340768d86804301e40c68bad06d6008206dc1f901b624fc0c981e5031a07ec11a90e9045e05b627d80ed905a20e47bc81e081b707e411d81cd032607940a48157076a43a411783c706f60af416482350392089c0dc84fb0f62387a050c0db00af0284015805701ce1bcc5db40a181422edc0aa8591042205b437c81e50276070c11d40a183be028411d823d04221c9c0e682cf176e07e409d81e50762055c1ec876301ce1cec19681fb0956265c46b8235016e0304170867d0d9a342c076423d83ca04ec11d823d0df22edc0e1c45b0386073211ec1f9027607940ef823b0d8a0304170873f039a05240ef80a106ea1e2477040db827608ec17581e5047a0d3c06d8bad0e361c9c071831f029207e46848211218e08bc06082e10cfa06c420e84051d9e009415f8234847b04ec175823d03c90bae61b802a847b058c17581cd047a05b42bc86f908b6084211ec2cf05da08f41c0814885db446436285d1042108f60fc816307b203041708d11029208f43338dc504210bae5d681f90e361c9c07183791a12084411780c105c2431c0d8841d1db10ba62d581e08043008407d41c38e4e1bcc10881c301cd0b9e4c08f14824b04946a442e1845e02b40f242d38cca1eac84d8c8085a341dc86142cd837e1c5215cc7eb151d06fe3fa804f229d011e02381bf1031092627f8248856301148a242af8ac2172212dc29b0632186412d42a19f563ed42488ede85270e8c401423d86a20b3c43885810f5208f407c42918b1a0ac2144c3770f5509fe0c78a9483eb0b040fa42258df228e20fac2c903e9061626088b3044903a6074818484e70e84000831084d700640f04177858a05da134c6550cba1a4414c84b4814309a45db80a10612060a134c13b03be0d5411d425b809e10f2126c40f0d4e0ea20f9c3790262146c0f984130e09092e32282728483) (ReplayFast.packedGroup 6 0x8620e8052801f003c02b8bb70042016418480570306003e02c802106c2003c1e58099020e07cc8f3402181ea016401080a501310086010800f0326060a07ac1b9001e00840f487e10255026604c80ed80fe039a02cc0ed001d014e02980591651029e2d884eb0082142c05340cb907620bc48c829d0f7e01be05188ec80b306640d8405380a606c400681b1020201645a2806f0fd62d1a037c06f15da0f6c0d88b3b02c601645a284030b1a412c56a811f055a136c33e835720360f34581405980a601640d8806f031e03fa064c667051101f634886b90dc501e62d9833080a7014c5a4406f80a62d242a481b080a71f840298b4680b306540d8405380321f945a2404d8f121e4c3be8fda805f155c8db401d8b621a0200cc7bb00de01e42c6805900320e0400e86550f3e444c8e787c70daa070401785c8803b00641c0807d00b21eec03780792096457c0ca8151029a030400e851d05660134029812901022b0453a80f5047102060408ee308b2398a040c24908c63982029c7bb00de01e402c807d003a0acc02680810a3a412c0ca80c10032051c0a681510702063c3b88b17186a014c5ca40bf8382473a029c22b118a23ac0298eb11d6a3acc2ff86250c91014e11588c7102a014c08b80bf230a398a05fc22b118a0cd2029cebf04923af200ec06f0f7601e48af801906fe039c0c78059032a007405f8381019100763dd806f00f2163400c837f070201f482581950182014c0a88059003a3d3c281401d8b1a1ecc02688610b8a11142f685eb0039014e1c8887f2035013621a905d0195006603e80590f7601bc03c904b22be02040ca81210cba1954333827d018200642e786d5086a473c096870d0f36035c026812500a6490a00cc07d00321eec0378079032a412c06081210cce195432e819900b216340c7915f010201542e485db01ce158421a812d03821b5c38681030f8e1cd41c5838f138a40a40a480970a6a048a0a4ced108a23b3a096c58d025901f602c87bb00de01e488c84e100fa12b2096d1cf20361c341c787408033048400c812580b2195422240198f7601bc03c8059032a02fc0908667209606640c78055024a40a400c412180b21eac7ba87bb00de01e43d580591b8a06540908f4e8247081458e8495165d048602c87bb00de01e48af87551e2a223a04bc94d154101663dd806f00f21634825808109c619940d5864d00aa048c36e869905a60654060819900aa039c0c7915f0ee205440a68381028e11dc0e382cb04ea016421e871910a90166637844f005227347f986230c8204b402c80970a423a847548e9d030a39ba04bce7d1cee39ac0c28e7880b3025c090814900b214847c38f8f13c63d520a4cf3d1de206147a041219f16148479f4097824205242908fd9012e3c220a4cf4d012e3bca090d1c1024104b6096813b00b6052425f913d1d5d052675f85211dd504ee73485211cb504b676585211d7104a6094846308b23caa094ce7308ae39c200ec4470036007434441258f7601bc03c858d01021b5432a86670db6406c1c585688247020434f81230db9032658b8be117f22f4c1828b948033091454f8bef177200645e1406f80de1a3434c82b70192163403786d50caa07048db81fe823f2a045948ad51676009457640c981920d9c03786990d1a0a646cc8fa28193003c037869f12e60322037c36d010201bc61f812d02aa156444f80d70caa099a037c12d023e020403790e91ba230c41c6838b071e097409d80d680df0494094871700de0ada09dc29906da08fc1a281e3059504a6040806f0dba473c1b68d0909c9049609291ff0b1a003a092c081009a17ac03786dd23fe37044b9901b24420e3c33d8567024a139409d819b029604a48d98084827704ec0cd812908f904ee80a878708990496040901b00de1b74271836d0f561d648ad406f825a047c8ff80810cba1b6c32a866701ae01bc1658125094e1634157867a80df197432a812d01ae047c040922120de0b0420583670ab21e6c037839d0cf504b638681ff0aae1f0a092c2cb07ea08c433d85590f86406c3d0879b071a310a08fd1ff023e003a091c6550cba02043628c310e1a0e3c4c1411f81021b7c32a865d0b1a473c80d870d0f421e6c1c6838b071e035c1a3806f054a013483a40818102047c32a8271001d047e3dd808100f2047c34c868d056d047e8ff8081001d044e2ca89528103044c02a9085023e048c040870d0c7a0702091c11f0d32048c089805508ee473408d80130e1a426c42a90ba823f048c089858d0b9201d402a904b0dce473c2b7901b0e1a047c1c6838b05960e043d58c6f08220d0c63f412382260154332908482271b2c8ff87bb024601e4270904b09c6163480d838b0226047c18f86cf0da64214896860923421fcc2d8801300e2061c91c821d02d62a4a091c113023e048c271886f2109048e36591ff001d044e36587bb239e01e41b68d090225047e38b870682271b148e784e482130aec27186650c9a242425786e712ce254c4e686a3087904060ca8a8081ff2a0405f8b47153e161c3d78279162e00342d9815716762cf4576847b1ef216b41ac883b15aa220c2738abb119e2c0c131847f01cd02fe54080bf0a922bb205fc17b165203fc825818f22be04043ce80be82032e746108c6506b2318a05fc18f04f22c5c1a883ad111a)) (q (ReplayFast.packedGroup 6 0x20140754211915a02b407d8ad8841f2a0c53c80fb150908165a580cd15dd080636786d51f9504d623d813483ff065400741fd80a63a920fdcfa700a63a320fac1f51f8907ce0f98f04838f18bc0e341f983de3d3a0fac0531d3507ce0298e6c83371a0c86d85e30336006c22441eb8cfa40720f4c161004d07960f28e93030a3a7a0f2c05302ee3f1a0f1c29b08ce087a081c2a10206015a0cdc5e50862120a01bc19b006e1d6409882648337155c2c4859303c6066a01bcf6703c2155c01b813103c6066c2c6884f202a054c1b4809883c71c2c2dc41e1801e155c09885550a6204043ac81990bee03d2084c58509f6392c08441df83ba13920d3c3a9034d0776271800e83b741b481941d797ee1b3c15141d180a605dc77140db8e1208a406d41cf9d56061475641cd963a2db41288b08839307240bf81251d09072674380531f3102e68b48196800b001423480b91eb1061e46288eb030d02e6002846f1eba052c0a88f1104823d5a057c5b11895001678a80af000a18dc32086451eba3d8c7a88185028a1e047ac8f3708e63d7c2fd80b902a23d5a057c12502e63d640578f5c831b13f42ec90110319071e03b832722b1070e8968218837b2b5c007904b03731fac5aa41b789c601520d6c199001d05f63d58641022505e65ab8ae515222bf44868b8082732d4c570868516f904ae5be8b53151a2da490b8ae0819f1eb43d581ad0dc901fe1df83bd14ed01be86c912680d7003c2d880e700fe003c2d980f500d62cbc00785b101ce01bc2708b350ac21a7c5da817a80d72cd400785b100d501be00785b101ce06f403780ce821302b4342849a819f2cac0848a7f0b0a003c2d880e70b662ce4596847b0b6a2a743d88159019e2cbc2d2882d01ea412c16b40cf801e16cc07a800f021229fc2c28b350e4e412c56980ad001e2c042d880e70b662ce439b85b5153a2cb42548d23019e20b45758b1502562ae2084c00f0b6203b203fc1bd00df003c2da8a9d0b62039c0378b2f00fe046458a84a306da0424270817d22a60cec0db86dd08621b8c32a898d04aa129c5f84109801e2cb4595847b00fe006459b85870b6a2a742d98b390f6205642d880e70b36042414e882d0a3e2212084cb2b00322cdc2c3800f0b6a2a742d880e700fe046458a836d00de2cbc2aa855f015a2b4c084925504d21a4415b4109801e2cb40378b2f094616cc59c85b5153a04e408482750d66033406e8f0b0b8a06da084cad30212003a09ccad3001e2cb4595847b00de2cbc25185b101ce16cc59c85b5153a124c291810995d61714050407f80322cdc03f8b01077e161c0b1800f00de2cbc2da8a9d0b662ce41f585b101ce2cb42cd855f1ac2450c41d884101de20bc4518919124e471c31f829d0df2028c3df867d06762cac16b847b020a124c57582bb0212126203fc06f084e2cba037c00f0b62039c27b807f14fe006459b83bf0b8a160427485b5153a16cc59c83eb0f620564596859b02f204e46b091431076210c280882f123211ac14e87bf00de2caa09cc6650032003c2e285b101ce2cb42d98b390b6a2a7408c8521162a348c1b68aeb1a121eac3ab8113027201a20dbc00f0b62039c35685b3167216d454e860b162a2cb42af81c3094606e439a8d2315d61aec16c81b7038b053442441c3801e16d454e85b3167216c40738b2d166a1cdc6918aeb0d761afc24b80f48373003c2d880e70d5a16cc59c85b5153a182c58a801909462cdc0dc86bb0d7e0b6425081d08373003c2da8a9d0b62039c596859b0ac216243568aeb101a033441d883f105e20140dc8b2b0976028c14e81bd80fe29fa0dcc47b099906de8e381b70c7d06b637681ac836f18ec0d241b18df21c0437e8b0102862cda0afc16102be02120d5c79f04c9001e2c48006833b113c1164197889e08aa0c9c44f0849064622790a8831b113c10d4187889e194a029c45900a5061622b80528307134402941818a86014a0bfc45f00a505ee29e805282f314d4029417788c6014a0b9c45d00a501e61628078817318a405c40478792011a050c2bb014105b61d2829282d70f748a1416980561d12087c591021d0576162817282ab31141f24149872609ca0a1c291001d04b6143800e8167457c007401f8166007a095c5af110104a60958129025a1f943f08c56825b31643f58c5a825704ac65887eb196504ae3f287e1195d04a609487e50fc21acc5d78141187104a609483af17621fac5d9412998761fac61e40a5a2f6463c08340718c261a0a015c02b032a01c2040c0bd234101c6015897d0b6e01c42e486cf0ea21eac0a3812b00a60294331802b0ea21eac0a687a30b6e01c42e482a707320e5c1c581c5246625f413c851d0f6a083c08f924304c236bc7ad87f3234219c43698e2f025202f46b9808102d6025a095c02b035601c6015897d0ea2099403881db2341049622880528057071401540eb89961544263402b81d6066c05280eb0055048e8b9912a8243406c0ae87c2823f1d2c35340238c4201448968465001e43642e4864500e6008a08bc9311555043e38988de820f218423b80528207124c61141018b1a003a000c00120a60a3c24f8c4a81ff050c0d440f581ea2e045be87e5166d03d607a8b7f0fc22cd207ac7dd0fd62ce204cc10f182a2f9c3f08c1280b32b1c3f28aca80af0a8476c848f1db5) (q (ReplayFast.packedGroup 6 0x2fe27581a907524954853816f0cea07ba055cfaf1f72092479440a7a052072201bc0d503e9000605f800f1ece00dc05587d5026216c434381bf0fea06648968c73014e0a141cf91cf000212b489687f5037e469c06c40bf8262003c07180bf033202ac3ea813102820da48968f6708921d9c09e915701310506098912d11fa112205fc19903fe3d9c05587d5017e40540a180f4825b074473340bf9ece02ac3bd87d50262054c1b48199088602fc04c4037826206b400785b1032a010400e85c90ece31cc2c581e1089200dc0099015018a041a06ac17f024a3a52064c0b3034604e4342818116d502ae0078f670faa04c42d8812d019244ac0cc875f0ece44b42248013014e054c08680d50156401c6bf80d9843e0262053c4eb0b6204c4895858906be0b740a680a7000d03263ea813101920d7c396858d248e3f742d8912d01b214c409e84f111f2406a06cc449003616343d985b101b20e440f784ad090503260968f670faa04c40a981950332418c0648107225a171c1a4876708924054186830f198e087c1cc839b03de1f2c04c40c9a25a213c31b8349202a1d7c0648300825b04c4071c15111e903261e680aa816f2c7457f80e3164902ce05981ad165502ce05b8b0501921f843f280b2819302dc582800f16ae032413c83f916a604b40dc40c996ae07fc06440b7816e07fc54140b7835a2cac0a080b7169a1f9429b828116ae039c7b38b18816f05040d68b2b0fd62d543f28b57016e103458c414196a6050400c8b5482832d4c0a08b57035a47ca0a0c00f04f20654064cb19150602de0f58aa10212003c05b807516a902de0d68b2b03d6003c2a48aef15421ebc3f58b530056039c1318b05016e032455e40b783d62a84007854915de0f9c0d68163063a05041c58397016d05060d68b2b03d62a84007854915de16cc81c86ad0d722d2c0a08f7915ae20ec55e882f053a1fac0518b5302ba06ba067cabd00422b02063c4d5019d030e0d1800f01860d541ec85b10fd612b40638b8116aa152411984da818f003c2d884ad0346100c0ca80c306aa0f640db8055031e07b44ca8b57155e2d8c303898509b616b441682ab217a20e446980c712fd07b60078055048e1bcc0848aa505022a62061c00f164e1fac59288cd00aa030c0c78a9a834706b45698ae103da06b40d180e715c2003c2c68ad30b62063c2e48a950fca042457241a3834606b456941a395c2068c0f6c7eb15c507ae0c7800e834707ac5678ae10e4e068a0f5cae1001e0d5c0f58ad10e760b3c196827e83d72b843f587e50a6e2b8c572840d15b5077e00781df0212063c04b41df932a06b456981bd801e1f940b587e1026906ce08481ad03be077417386d90db605448bd8c731e2a16c42f685e30f56171c0a2912b024203d20bacb2d0fc21f945b0801916bd05ae825801912a9033658d80cd15d103ee55e8abf15962acc26480fa826b2d5454780ad15c5042606180f98a92003a061c00f032a026a055c58d049d026e0d6800f0b66138426780c30d5a40e43e981ed07160e5c1eb80b70212026c4068b2d107e16b4066847b01f1026e084800f0b66030c35687d303da40e41c584e1035a0e5c1eb80b70156412c267809b16c22a3c7bc883b107e2b244178805058a261409a80a301ce0574141815a8137042400785b301861ab43e981ed20720e2c27081ad072e0f5c05b84cf01362c6c7bc883f100a04d4073802b0fd62c8a04dc00f0b661f4c0f69039071613840d6839707ae02dc05584cf02d605d407384610eb60ea41128f79107620bc3f58a8d158e2614162809a82eb224441f8805026a086a0b5c735001e133c0d9802b0e92039c1d48891092a20fc4028135160e1fdc55f41358b52033423d84c48213003c2d980c30d5a1f4c0f69039071613840d6839707ae02dc055904b02b205d40ee8a7915d62bc457d85850b5a11ec3d7813502ca261407780a30de2414c084883b1106139c3f58af90056471c07384e915e504260ba8108826b20b441c8109845a42ca055c1ad001e138426780eb015629e457888ad159a161423d90df021220cc57d88a70b1a3cea075c80d067e0b5a055c0eb125e2a1453b8a7d1ef20ebc0558355151e006454640eb899e03ac09a8ad903ce2d8209ac5ad019a11ec2fa40f9900a1312075c00f099e163440d901b01b219f43b0802501ce2b645688119019a04d205bc15916962cac5778a83040a2c647bc83b1107620e455e882f111603ac8228ad701f2101c58280b706aa02ce5aa80b316a503ae595904b058a2d543d7829d014605741378ff50d222c1418a826301cd030e0d6800f0b661384061827903da03ac5a58b2b15de2d4c0a081bc81d7133c075904b02d603ec5758af90fd62bea0b5cb2d16be1fac5b040eb899e138410782110c0d030e267800f09c2083c0d6815901d605ac06082110c0e34a42e3822b01f62cb458d8ad903ce030c0128b6103d62c1a115c00f0b6640e41c587d3099e1384075817515e22b342d6847b021208ac57d8461103603620b5c4cf001e13840758175209605ac5758af115f616b423d822b045b00ac3f58af88457205c859416b801e412c26784e101d603ec5b08b2d16361ebc11280e70b52098c08c8891160e2afc0b5883b058a0dd4077882f10be23ea112c02b04371fac5af40eb96962bbc1028f79107e) (ReplayFast.packedGroup 6 0x9c063814b011a021c06281b102a206b428e872d01fa00cc3bf80ab0db231cc00584051669027e0ca808d0106021c04f801103d207ba07ec033018e0234043814b018a07fc0f587f301931b7c16282bf0182255408b40118ace0042019c14b011a021c062808302a200ca04fc4f3002100ce0d8809e804f031c0a5808d010e05440ff81eb035a009c0198245018a06c407f810901e9027e0b584488067031483f82b50182255410d8033022d009e0598083010e03f40138151029605240638195011a03140d8800103fe07ac0df867d03121b5436c80c90182255408b8aab12aa133c08481b302c2027c2b884e700932da45af804916fd045e06e8117039d062605980c70296023404380c5036200040a881ff03d606b436a86d90192030407f8109026626540ef8135815a06f453f41338f2e359a07fc1811549032634e8259036a0f240998bc90622114c7ad40c7811a0632054d011032d029e7498f85094a3f2a01bc637008200dc04a90c0806f18dc053866d06ea01540208005037e00dc368820903321564054867b114a03d2054c1f7171a04fc180801c806f41fc31b80a70cda000400280370fee10841148f5a806f41fc31b80a70cda017c00281ff037e02a40dd8037018202ec4358024806f07fc0028637014e19b483f80a906ea036402a8041097245cc0a98c1d0166032401b879112aa2d7c0c18ee681530dd40e140a7814e05440a58d58814f000405388ff0152051c00e40a99ab204fc00e40a78c22184c01b86610c6e015400280f903d6029c06c878b022e0c6c0f987bd1825029e0df81990aba03e433086150c22184c002814d1916416c81c86d103a6029a03fc2c5004501f654682b914fd00960c781611ff500460df8c730151001607f81ad0cfa07fc0df805500fa051400286d70332081400e85730c820044015824d0f5a1be4059802500fe1efc48e80c7100e247c16b87e11329031e53f80b78fc22a42012ca8f166e2b8c0128afb057e2b22008c00500fa051400e8011029604d40d8805501fe06b40ed8317018e01f40a58005002203fc02a81350362051400e81db062e06b433e81ff016e3d9c07a400580fa41fc00240b7835206243bf80b708b6267a0d4cb3514fe09ec58a40c7961e2c443f58b00800b01f407f80c7035202340a28055035a007426a8005062a0262002c05500fa052c09a81b101fe031c0a2801d03b606a404681ad0a3a1a7430d831703da03e48148127000a0bc455a41ed80aa06b403e80ff018e06a4046809883b7185c81040c78f5a185c06341b189d609020d4c07d031b05140df8877033104d603e81bf008a1864075c1ed033101f603e80eb00820992075c07d08ce03aa011c2210046088a075c0eb00fa015407f81ad037e01040cc8205049e0a6c0a98131023604ae5648ac7023b1fac55c411b843e088c15f8f5a81d701f407f81bf040a01040cc905d049e199448787aa80fb03fc0d681070dae01f43328667039203642028ab881b307ec092817f1d1501f608380410d921b5c3078055035a07fc07586690002072407a81f1114a01f406c9021006e046c59a81b1165d046e0d181ad01ea1f340c482ad01862be2075c1bf020e081402086c90dae183c02a81eb035a07fc07a81f1114a01f406c8461204240a4075866c81ff07ac0d681ff037e05440a3805504c610fc13480ff0c1e1b5c334814f04720074810914704aa0ea407a80d9205203ae06080eb02363b5a075c955026a025c3f580ea82373b3c72f8789031903fe0a88263087e06fc0838619088205bc08d842d0352211407f411b82a2051c131843f020e18640b7826900aa05340f581ad03fe06fc08e837506be45f409580c110f21aac2e5887f023619d433b81db0422416c21e8ff305520b2c26a412b837e0ea41e484f104ba0b6c2988de10422096a08ec15104c609a40a3843f00aa05340f581ad03fe04741b4812b0752095612e80f48257041c30c805510f2268c108843d1fe609ac06c812b04aa24cc3f580eb153904ae0958b0e84d7015443c876b003904760a8814704c610fc083861902de09a402a81ad03fe06fc1c1811d0752035c06083d50cee21fc199801c84d301540d6802b070224f2133c7e11595098e0a882630082041c132c1bf040a4172131c055028e05440df860f0dae1b24020801d040a0b443cf9021103a0dd4130c77f006d09760df90a484ab1e243c98f06849f013c4834247837e41b20b5c641206a0342007c16b001d091680e800e80df01bc0074007800e003a120d1c7001d02be057800e847f19c4007423da386003a11dc63f001d08e62ea800e80f301e4007402f805e003a062c0c5001d08d6166800e803b0074007416982d2003a02ac055001d08ce345800e83e307c400742318e8a003a117d1cf001d053e0a7800e845b2154007400d801a003a115c5d7001d08963fa800e80eb01d4007421b8c0e003a108d14f001d083e8aa800e840b12b400741f5a096003a0f6d0d9001d0786879800e83ab1f6400741bf8b62003a0dcc589001d06de2d9800e835f138400741998b92003a0cac5c7001d063e2c5800e82c705dc0c28e848083010400740f38c6e03ca0a1c00f0b121a920a0c47b1e1904f6007885d01e9038e00784ad09c2075206cc3fd09ad03567ad821c81170774045400b9f4a3e847cf800b1e3d)))) (q (q (ReplayFast.packedGroup 6 0x10bc028811b0f56012c027872d2222011c60f806182662b1a027c0d1158d00e60ee852f020e18743108d0901a2046c5634031837e0774075402583ba002c294843f020e06fc216842b0a9e05bc012402983ba002c0838031005e00a2018c23f01c23422014c1bf040a04fc0df8531001607740838041009e10fc21e85e500523d9c01880390d8e0a540ee80050dcd00e60ee803880633d9c00281ff00621942014c00b03ba041c0d68041053601740f5805511fe046c07c80dd158e00a477f405d8c3a077432081a50dda408440d80550ed1016e3c487931dd1014e59c87eb170101160228c6f020e112c0d6877103fe01340a680e7220a044c025863d206a491c0f886e503ea08cc1af8375059609d4029805b132a1f94035405b9d9639a477584bf1d6d014e3b8818a808b31bc083844b035a0a6c3b880d103c6441430e80e102260ac412b816b0c7a491c0f581f504661b941e681f7002e15944a782ca805b06bc04b821a8043008401e81ad02e9009e4968aac804300f45b14015802a05dc0298e12802b33a40c28ce08007005420d800303c9002636886670022069c1654003802a000c0ca81250059000e022884f0036463c0df863722e644b400a8009004e133c36786db0166075c010805d000614c42b8805b090608bc00c881b00023782001c015231e13ac293800303e22db402987cf1d45016e00a805d0166008431b884f0026006c8c781bf22e644b420d80090a6215c439a84790906016c0b4879b0eb2144458e8b5915e62db41f086b30b563c3202ec05319dd016e059802108361794336805b000e08943c1830f0616086202dc5e50be22da4394878903f9009e013918e808b08fc8c7404383aa406a016c0531d31005600a8043010601840168045225a3e240c7800902fe3f3c24f805d0006016c0b880e70a423d2a02dc62f001214740df85710a523d2c193807710ae43ec46892790a2e3cc48318fd4808b00b400a8043010600248c7884f00264304057849f008100b600a81af00b6018200ac04301060184004912d002a3f1c7c2884f005a011402dc17f1f85011602d86db04023e7443386b5046e10146b18fab1dca121c1218f6e805b3cb4016817f1f861b3c36d80a71f3900563b681bf008a031400a8013089208542f1843520da08d2041ce391c32184c02f406180863a4c74f86130c6e018404a843880c3063c3098cef0012463c42781bf002610ec057849f0331010e00481771d2633bc0b98e9900863a948318e7500ce063c24f805d225a000c74180610a3a06fc2b885290f9239ea033c61d040610e400a80130eda0854123404382e63a6467780090086000c295805d00cb19047a780450892004c062405d831e127c0fc404382e63a6467780090dd601740c7849f225a3a0c030851d037e15c429480431cf5018607381710a4239ea02ec78d19de00248298e81042e13dc0698e750eda06fc02240438eea010a022c19b0ff1010e37581c6807f058c7cd80531d1100f60c180b280630fd43bc80310221004606b82d912e9002e0058011008a019c9054039800a1b72014c11d12650046005814502a2052c0f5851d007200048be8011007a3c847a28f7f00520c9c6398fb08053018482b8f65033e0394033808f007e3b640149149104a20a4129885901263bf465d860904ea3eb431681d8807b06b40a5800b036200e4000803b00860604563403b80562ae400c803384ce2b22008c067001600e4047803f000245f40a281510296061401d907f007a065400880331ade35c47878f1b03de0c843cb8bde806700e40a5800b000200ec83f81b102a206b427f803300872f8c5ed8355180d00f60d880050972033a01dd07f00720614092800b000245f40a581b1028a05447d98f811c02380c7928f47032a004427f81ef0f563eec3be832718e100e6033800b028a05440a581ff03d61474237808908da001401c804300763c8c7928f27091e0194777805d010600f409387ff0dc202cc78c80b510d646d201ec2371e4a17fc247825f1e26180401e811480cb02c402ec1e10165010e01c846d000a05440f580431dfa02c40f081030165010e01c815108de3ea423680051f5617ec0a58f21028a3d14072800b0a3a01743c981970172231418e88eb22fa32b43148f7e807311bc0a2814b0a3a010c043809d1e92039401c8f83064201843cb80b8807314740a5814508de11b40028043010e002c0af809d1e92039421f917d063a04dc0428091013e3c0c078805d104a02e43c88fc900ca3db40cf803904a5027e236846f0426092c3704087810e3caa021c043013b1474043c799030e065a041c0bb0182027411e40438a3a0514005846f011211b4002803b02963cbc798848f00863c5c300889b1186020a021c14b0a3a0514005846f011211b4002803b1e5e3cc40438f33091e3c3c0af80670c3e010a043c6030f2202a2021cf310c0a10fc28e81a11e360c84030804301071e5c0cb4043918222fc80c8823067a064201dc4ff049200ec0ce88c12032207c0c985f90c1a18147a58f7b23160b940e54027837e0662005c23f011a05440058027006731cc3d540278cce002e046808300161964224400b804e031c0a5808d010e03140d8808302a207fc0f5800b0f6600cc04f8449248e0342019c1f50182003c10d811701920afc89680428017) (q (ReplayFast.packedGroup 6 0xde41c0836d046207ac0024009800e046449c4007962a2c943f08b26800b2a4c55b8ab504a22b2a001c001000600140a8800706961eaa003d07f000b0014000918e800b000c00c8001035a041c7a782310eda1eac10283810009000e0d680010006001c0a88147231e041c2238231088a42143b680130dba08ac8c0822d0846495c04c4007835a002400380010a5a111c222918f22f605c400985e300fe087c0a9843b021a143a004c009001600f455f400b800608ac00680f48013001c0008f4f228e3edc563400780020292002c03300d5000e00080ed0f2a00040768003017a111a001c6a3000242148c786dc800306fc10281ff000e007410b81ad002a01040f580050166068c00080f90ec6026c54b8aad153a079c5394001835a001400a81a30166000409a88268003007400a80c10082000c0028001037e086c00488f72256048c0a38132800700740028007000607ac0208015155603044aa821b0212002400580108007082c10180f7086a4174001822f027205745634015837201042758007003a414c0028001037e05b400a823b046a04fc2f1912b108e112403280bd07221bc200ac1bf09d606e40b6804120a618747f586f107220e4c033400b803a001400088f70e4e0074003800b035a414c0028001037e44ac091814702360262008c007003a418c0059053000a00040df8207002223dc8958123028e046c03386951829004600380050ec60cdc1834009801606b427581b9000e00748298005000206fc11d82350e8e01c409f814d0bce178c36f912b02361dac07c82ca800f001400e81bf0012004426781af0042001c3d9810103ea07fc0f580c100160054896801b004a0aac015800f022e086c15186df00da411c33e857109ce02cc0248aaa8057006c003801d03fe07d40d68009000a00040158181165d009600d801d0042001c005912d002204040f581ff035a07d40d78009000a0004012803f0f86406c12286d3248e0e2c1c7831b05520b2c06481ff115600ae3f280c31521006e003800b020207ac0ff81ad03ea00440d7800901f20424816802d004a010a003c0070012001401581ff206a00440d7801d089204bc05e81ad03d603d4155872d01f20974084902d126e1ca2003c005001200ac81a8021002206bc00e800b032a005401f84490da6006c09780370f6a097418380070e5100de004800500561cb400e90350042002c224812f035a00040df8d3d0a6213c4394861f01320dd408d402b801600740108011006e00fc00281ad03fe1b4c0d78009004a005400081eb032a00e4423864103de112400d84830be200ac3b54039835e07c402680c9013100de00e80210016005400881af000a000401b8003032a00e4423864103de112400d923c8073002c00e8011006e000c36581ad000a07c407a403785560074010867d006e19f41558021002206bc00e803903fe020436f403980720aac0058021003a04b4010801d039e19f4896801103fe07ac36f87bd0436036c49940398cfa0aac00e80210016005400881af000a028c0ff81ad032a1b7c03191a1003641f40f7804d12aa056c09e40378c121b7a010c00b00221b5400281ad03d6008412280f5005704243914021802206540f581ad003a07fc0d79049017a006c36786db01e645cc36a80030012001400081bf202a054c1a78383041a1984136805f004200ac3e1812120363f743778391102500ae396867f0345008636a86f9045e03a43eb8109025100460048005003a0154008800b035a00dc39682608023002c0834009836204340dc84eb0a22001400e8001037e002409187830dda18d43b1876a801306e427585110362001400e8001037e002400587b30ec600542b8813f11ee490a004c1b1021a00140dc84eb0a22108c00e8001037e3c542248015020e006c45081af108e43ac003c6b703dd001600e8001037e00ac11f8019000a06e41d384eb035a002c00480070362144439c801502161c3c38e87ab11ba1d5492780bf0dbe00440a182c51839002600c823f037e197409187830469001e00e823f000a001c0df84490eaa1ff4895400789d6004c00381c50871001600c823f00560074002820301be06b449e4005803a0014004814712dd00260d6801d000a002c0ff80190056000400487ab0f5a054c3aa8449202a0c3c008c11b127900261c081ad00750016002801d0db6199c0f586cf099e08fc01580f301f62a4a002c01d047e02cc0158001037e06b4002802f033207ac0058559020e199c32a865d007203640188cd3001200440e486e302aa101454986ad112e2cb459c85af00421cd40a04039828e06aa018c5c31571009600e800520ba1b5436c803e803b007401581ad03ba00940208f6703fe00c44558375157100c600e802b035a0774012814700aa07ac7b3872303fe001421f825d00620aac03e80f9069e22ec1d88407111620e449187eb106100c60ee86e70dc6197c454401d835a07740128055003a0db407a401d804a051c1a781eb03ba015400281ff037e06b4018823f0cca022c08f83810dba007415586ad0e6a2ae4013889d007202dc547403981660ec4203888b111a20e4490882f130a191c48980a1132900c60ee8055005306b407a4025835a0094334866503ba015409540258016077402a800503fe041c0148153026214bc01280390062) (ReplayFast.packedGroup 5 0x1c33481dd011a041c00080ed035a003c1c0802300fe0aac15f87e115d629fc0358ad3040a089c4bb80b2801f1f3400280288013001c00281ad00122e0407a8003035a2cdc33481dd011a041c1c081eb004601fc55682bf15c62bec4c48b608013000c003866903ba02340838005036e00340a7829b00122df41c086a9023500260028003036e053c29b8b6a800f001456480090fc2003c0f58009000e02cc002800101da000c0ee81ad002222440098a91164e244c07a866506da342484d86f901422b944ca9094802716a44698891002603e43f58922802703e435480cc802307ac549400f83d62a4c2d4815910861ebc00380b3000203b4001800f15222a145cc8012801f000c0ee802f001220ec4178007016600140d684fb02ca03bc007801100262db457281b90a2a03d437c870f07f60284589810515f9004e0db814f158100465b18b59036e053a007c5a902b220ec4178843000613a43f58d870b3e003c5af8b0706f21be46844009800e02cc00080ed000606b453f806b02ae002459c81eb029e2a7459785a909d20044421859f1659004654e80f91019002600181ad00d600040768a7f016600140ee80110cca07ac0a78b2f00120db40be8d08801f0efc0ab8583001d00262748a9d07d6169c3e683bf02ae160c0048035228620ec280800f905e24641b1816709161efa003c1ad001e004c003800303d60034002800101da07740d683b3002a2a44557858707ba03d4332820506f22fd4684909b0df2032c557887d12260a3400440158fc2004e0028ac8800f00145648007000600340ee8013002a1fac5bf8545005e052c6aa40158fc2004e0d6800e80231f7459a4007835a001c007c06b0409001e00181eb001a001400080ed035a03d4034834f06da009c00381cd001e2a445c086271625003e3f082511621001600080ed000600640fa800504561a7c3628ca921fa007c923844c800b000c0d681dd046601ac00c81f5034601d400080ed016603040028727132602b4007850f0022004c6378059043a143415582bf069e0f7c26d4013815a02340a88060802300640fa81a3000602cc0d6800101da077403a8005132603040568467001f1c9c00181dd005e01d408081ad0002083c120810f0e72052c09f9245020e158c334918700e607041a4803100ad001600181ad03ba08cc035859b00ea000407680050fca14dc5b64005816600640078a8d16be2dfc5b4898502ae1ec403d40038002463c000800301da06bc002917b0eda111c7a7823102e202f400581ad02f6004407a800f03a1004609d800f01e9002e00080e6800b00040028f4f0f55001600080e7069e))) (q (ReplayFast.packedGroup 2 0x17402d4017834602b403e401581f2000c334808d03ba01e416280d480270014003800f002200a2006c005000e003c00881ad001a014c5bf4011800619a40ee808d020e000407680df070207ac3d5909b004601fc32082ab057e004407190fd0899004630e80ed01c205e40a986a9002e01ba007c0090006) (q (ReplayFast.packedGroup 1 0x40768005000e023433481070012003c008800d0166004c0db80f9029e0a6c00a81a30182005c00c8b35151a079c57c4019800607740838001008a) (ReplayFast.packedGroup 0 0x2c00181dd035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36111 : (runProg 6 (evenMask 217) (s36111,get4 s36111 0) p36111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h64 h72 h76 h80 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1024,Z4462,Z1024,Z1024⟩,⟨Z1604,(R Z5387 u20 20),Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z6510,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3591,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1160,(R (R Z4758 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z5722,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,Z6801,Z2743,Z2743⟩⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨Z1335,(R (R Z4827 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u44 Z2152 44),Z6038,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2962,Z7125,Z2962,Z2962⟩⟩,⟨⟨(R Z748 u16 16),Z4130,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u76 Z1459 76),(R (R Z4903 u8 8) u72 72),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2336 45),Z6238,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u44 Z3060 44),Z7582,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1040,Z4542,Z1040,Z1040⟩,⟨Z1734,Z5433,Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6560,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1196,(R (R Z4775 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1953,Z5782,Z1953,Z1953⟩,⟨(R u120 Z2775 120),Z6872,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z537 u12 12),Z3880,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1368,(R (R Z4844 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u44 Z2199 44),Z6080,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2988,Z7238,Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4227,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5244,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6288,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3093,Z7675,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,Z4611,Z1106,Z1106⟩,⟨(R u99 Z1800 99),Z5522,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6668,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3726,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 Z1236 120),(R (R (R Z4792 u8 8) u20 20) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1987,Z5935,Z1987,Z1987⟩,⟨(R u120 Z2822 120),Z6947,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z3991 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1406,(R (R Z4862 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u44 Z2254 44),Z6127,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3021,Z7328,Z3021,Z3021⟩⟩,⟨⟨Z927,(R Z4310 u20 20),Z927,Z927⟩,⟨(R u93 Z1527 93),(R Z5328 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6418,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3202,Z7742,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1134,Z4702,Z1134,Z1134⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨(R u120 Z2667 120),Z6721,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3792,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2070 120),Z5990,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2889 120),Z6989,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1443,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z6186,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,Z7509,Z3042,Z3042⟩⟩,⟨⟨Z970,Z4379,Z970,Z970⟩,⟨(R u29 Z1564 29),(R Z5363 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6462,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1028,Z4494,Z1028,Z1028⟩,⟨(R u80 Z1638 80),(R Z5401 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3613,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1169,(R (R Z4762 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨(R Z2756 u56 56),Z6823,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z498 76),Z3850,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1348,(R (R Z4831 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2171,Z6054,Z2171,Z2171⟩,⟨Z2970,Z7161,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4170,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1483 29),Z5105,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z6248,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7618,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3428,Z35,Z35⟩,⟨(R u93 Z1070 93),Z4550,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,Z5445,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6608,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z257,Z3679,Z257,Z257⟩,⟨Z1200,(R (R Z4779 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1962,Z5808,Z1962,Z1962⟩,⟨Z2780,Z6879,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z544 76),Z3887,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1381,(R (R Z4849 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u99 Z2230 99),Z6087,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2993,Z7245,Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4243,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5296,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6362,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3102 u108 108),Z7691,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R Z4639 u103 103),Z1112,Z1112⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5542,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2649 u56 56),Z6680,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z314,Z3733,Z314,Z314⟩,⟨(R u120 Z1245 120),(R (R (R Z4797 u8 8) u20 20) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2001,Z5960,Z2001,Z2001⟩,⟨(R u120 Z2867 120),Z6959,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z3999 u8 8) u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1410,(R (R Z4867 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6146,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3026,Z7356,Z3026,Z3026⟩⟩,⟨⟨Z932,Z4327,Z932,Z932⟩,⟨(R u93 Z1531 93),(R Z5333 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6430,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3208 u128 128),Z7756,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,Z4723,Z1142,Z1142⟩,⟨(R u99 Z1848 99),Z5660,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 Z2673 120),Z6729,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3797,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,(R (R Z4814 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,Z7024,Z2893,Z2893⟩⟩,⟨⟨Z696,(R (R Z4026 u8 8) u72 72),Z696,Z696⟩,⟨(R u76 Z1447 76),(R (R Z4886 u8 8) u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2323 109),Z6196,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,Z7517,Z3046,Z3046⟩⟩,⟨⟨Z984,Z4395,Z984,Z984⟩,⟨(R u29 Z1568 29),(R Z5371 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z6474,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,Z4519,Z1032,Z1032⟩,⟨(R u80 Z1649 80),(R Z5411 u20 20),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3619,Z194,Z194⟩,⟨Z1179,(R (R Z4767 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨(R u120 Z2764 120),Z6842,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,⟨Z1354,(R (R Z4836 u8 8) u72 72),Z1354,Z1354⟩,⟨(R Z2183 u108 108),Z6059,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2976,Z7203,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z813 80),Z4203,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1487 93),Z5176,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6262,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u44 Z3068 44),Z7633,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z4567,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R Z2600 u35 35),Z6616,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z281,Z3688,Z281,Z281⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4784 u8 8) u20 20) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1968,(R Z5836 u103 103),Z1968,Z1968⟩,⟨Z2805,Z6907,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z3978 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1388,(R (R Z4853 u8 8) u72 72),Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z6096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,Z7278,Z2997,Z2997⟩⟩,⟨⟨(R Z906 u20 20),(R Z4258 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1503 29),Z5311,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7695,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z4663,Z1119,Z1119⟩,⟨(R u44 Z1829 44),(R Z5559 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6684,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3741,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1260 29),(R (R Z4801 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2031,Z5968,Z2031,Z2031⟩,⟨(R u120 Z2873 120),Z6974,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4007 u8 8) u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1414,(R (R Z4871 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6154,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3031,Z7489,Z3031,Z3031⟩⟩,⟨⟨(R Z957 u20 20),Z4350,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5339 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z6438,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3237,Z7806,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3572,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1146,Z4731,Z1146,Z1146⟩,⟨Z1856,Z5690,Z1856,Z1856⟩,⟨Z2705,Z6754,Z2705,Z2705⟩⟩,⟨⟨Z465,Z3810,Z465,Z465⟩,⟨Z1321,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6014,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7055,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z715,(R (R Z4037 u8 8) u72 72),Z715,Z715⟩,⟨(R u76 Z1451 76),(R (R Z4891 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2328 109),Z6212,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,Z7540,Z3052,Z3052⟩⟩,⟨⟨Z1016,Z4426,Z1016,Z1016⟩,⟨(R u93 Z1582 93),(R Z5375 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z6482,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1036,Z4527,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5418,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R (R Z4771 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1946,Z5754,Z1946,Z1946⟩,⟨(R u120 Z2771 120),Z6858,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z531,Z3874,Z531,Z531⟩,⟨Z1358,(R (R Z4840 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨Z2984,Z7216,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4211,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1491 93),Z5213,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6274,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u44 Z3072 44),Z7644,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1096,(R Z4590 u103 103),Z1096,Z1096⟩,⟨(R Z1761 u97 97),Z5506,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨Z1229,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1229,Z1229⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨(R u120 Z2815 120),Z6919,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z555,(R (R (R Z3985 u8 8) u20 20) u72 72),Z555,Z555⟩,⟨Z1394,(R (R Z4858 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u44 Z2247 44),Z6118,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3006,Z7309,Z3006,Z3006⟩⟩,⟨⟨Z922,(R Z4294 u20 20),Z922,Z922⟩,⟨(R u29 Z1507 29),(R Z5317 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z6404,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7720,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1128,Z4683,Z1128,Z1128⟩,⟨(R u44 Z1833 44),Z5585,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2661 120),Z6713,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3767,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5982,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2882 120),Z6982,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4013 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z4876 u8 8) u72 72) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2315 109),Z6162,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,Z7502,Z3035,Z3035⟩⟩,⟨⟨Z962,Z4367,Z962,Z962⟩,⟨(R u29 Z1554 29),(R Z5353 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z6450,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3261 u128 128),Z7838,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3582,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1154,(R (R Z4754 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6773,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3816,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1328,(R (R Z4823 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u44 Z2138 44),Z6024,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2946,Z7104,Z2946,Z2946⟩⟩,⟨⟨Z742,(R (R Z4043 u8 8) u72 72),Z742,Z742⟩,⟨(R u76 Z1455 76),(R (R Z4896 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2332 45),Z6220,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,Z7544,Z3056,Z3056⟩⟩,⟨⟨Z1020,Z4443,Z1020,Z1020⟩,⟨(R u93 Z1592 93),(R Z5381 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6494,Z2522,Z2522⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,Z4463,Z1025,Z1025⟩,⟨Z1606,(R (R Z5395 u20 20) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z6512,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3594,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1161,(R (R Z4759 u8 8) u72 72),Z1161,Z1161⟩,⟨(R (R Z1920 u97 97) u103 103),Z5732,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2753,Z6813,Z2753,Z2753⟩⟩,⟨⟨Z495,Z3843,Z495,Z495⟩,⟨Z1344,(R (R Z4828 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨Z2965,Z7131,Z2965,Z2965⟩⟩,⟨⟨Z750,Z4134,Z750,Z750⟩,⟨Z1461,(R Z5073 u20 20),Z1461,Z1461⟩,⟨(R u45 Z2337 45),Z6242,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3061,Z7591,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,Z4543,Z1041,Z1041⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨Z2575,Z6562,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1197,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1197,Z1197⟩,⟨Z1956,Z5786,Z1956,Z1956⟩,⟨(R u120 Z2776 120),Z6874,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,⟨Z1369,(R (R Z4846 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2205,Z6082,Z2205,Z2205⟩,⟨Z2989,Z7240,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6350,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7680,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z4619,Z1107,Z1107⟩,⟨(R u99 Z1811 99),(R Z5524 u103 103),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2616 113),Z6674,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z3729,Z298,Z298⟩,⟨Z1238,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1238,Z1238⟩,⟨(R Z1998 u35 35),Z5954,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2828,Z6948,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z3994 u8 8) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1407,(R (R Z4863 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u44 Z2256 44),Z6130,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3022,Z7332,Z3022,Z3022⟩⟩,⟨⟨Z928,(R Z4311 u20 20),Z928,Z928⟩,⟨(R u93 Z1528 93),(R Z5330 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6420,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R Z3205 u128 128),Z7743,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,Z4703,Z1135,Z1135⟩,⟨(R u44 Z1838 44),Z5608,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2669,Z6725,Z2669,Z2669⟩⟩,⟨⟨Z406,Z3793,Z406,Z406⟩,⟨Z1304,(R (R Z4811 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u120 Z2073 120),Z5992,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6995,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z671,(R (R Z4022 u8 8) u72 72),Z671,Z671⟩,⟨Z1444,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1444,Z1444⟩,⟨(R u109 Z2320 109),Z6190,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,Z7510,Z3043,Z3043⟩⟩,⟨⟨Z971,Z4382,Z971,Z971⟩,⟨(R u29 Z1565 29),(R Z5366 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6464,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z4503,Z1029,Z1029⟩,⟨(R u80 Z1640 80),(R Z5402 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z183,Z3614,Z183,Z183⟩,⟨Z1170,(R (R Z4763 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1934,Z5740,Z1934,Z1934⟩,⟨(R Z2757 u56 56),Z6829,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z500 76),Z3854,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1349,(R (R Z4832 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2179,Z6055,Z2179,Z2179⟩,⟨Z2972,Z7163,Z2972,Z2972⟩⟩,⟨⟨(R u80 Z807 80),Z4187,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1484 93),Z5120,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6252,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3065 64),Z7621,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3430,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z4551,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,Z5451,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6610,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z266,Z3680,Z266,Z266⟩,⟨Z1201,(R (R Z4781 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1963,Z5809,Z1963,Z1963⟩,⟨Z2785,Z6891,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z545 76),Z3889,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1382,(R (R Z4850 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u99 Z2232 99),Z6088,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2994,Z7251,Z2994,Z2994⟩⟩,⟨⟨Z883,Z4247,Z883,Z883⟩,⟨Z1500,Z5304,Z1500,Z1500⟩,⟨(R u45 Z2396 45),Z6370,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7692,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z4643 u103 103),Z1114,Z1114⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5543 u103 103),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6681,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z317,Z3735,Z317,Z317⟩,⟨(R Z1248 u72 72),(R (R (R Z4798 u8 8) u20 20) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2002 u35 35),Z5962,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u120 Z2869 120),Z6969,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4002 u8 8) u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1411,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1411,Z1411⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6148,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3028,Z7383,Z3028,Z3028⟩⟩,⟨⟨Z933,Z4334,Z933,Z933⟩,⟨(R u93 Z1532 93),(R Z5334 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6432,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z7759,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,Z4726,Z1143,Z1143⟩,⟨(R u99 Z1850 99),Z5662,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2674,Z6732,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R (R Z4815 u8 8) u72 72),Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z7025,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4027 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1448,(R (R Z4887 u8 8) u72 72),Z1448,Z1448⟩,⟨(R u109 Z2324 109),Z6202,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,Z7523,Z3047,Z3047⟩⟩,⟨⟨Z985,Z4411,Z985,Z985⟩,⟨(R u29 Z1569 29),(R Z5372 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z6476,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1033,(R Z4522 u103 103),Z1033,Z1033⟩,⟨(R Z1654 u128 128),(R Z5415 u20 20),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1180,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1180,Z1180⟩,⟨Z1940,Z5750,Z1940,Z1940⟩,⟨Z2768,Z6843,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1355,(R (R Z4837 u8 8) u72 72),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6060,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,Z7204,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4206,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1488 93),(R Z5194 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6264,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7637,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),Z4579,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6620,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3689,Z282,Z282⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z4785 u8 8) u20 20) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1969,(R Z5837 u103 103),Z1969,Z1969⟩,⟨Z2807,Z6911,Z2807,Z2807⟩⟩,⟨⟨Z550,(R (R Z3979 u8 8) u72 72),Z550,Z550⟩,⟨Z1390,(R (R Z4854 u8 8) u72 72),Z1390,Z1390⟩,⟨(R u44 Z2243 44),Z6106,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2998,Z7280,Z2998,Z2998⟩⟩,⟨⟨(R Z907 u20 20),(R Z4270 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1504 29),Z5312,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z6386,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7706,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,⟨Z1120,Z4667,Z1120,Z1120⟩,⟨Z1830,(R Z5560 u103 103),Z1830,Z1830⟩,⟨(R (R Z2654 u20 20) u56 56),Z6692,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨(R u29 Z1261 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R u120 Z2876 120),Z6976,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4009 u8 8) u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1417,(R (R Z4873 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u45 Z2312 45),Z6156,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3032,Z7493,Z3032,Z3032⟩⟩,⟨⟨(R Z958 u20 20),Z4358,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1536 93),(R Z5342 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2494 49),Z6440,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3258 u128 128),Z7810,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3574,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1147,(R (R Z4751 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1857,Z5695,Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6758,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,Z3811,Z466,Z466⟩,⟨Z1322,(R (R Z4819 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6016,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7062,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z722,(R (R Z4038 u8 8) u72 72),Z722,Z722⟩,⟨Z1452,(R (R Z4892 u8 8) u72 72),Z1452,Z1452⟩,⟨Z2329,Z6214,Z2329,Z2329⟩,⟨(R u64 Z3053 64),Z7541,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1017,Z4427,Z1017,Z1017⟩,⟨(R u93 Z1583 93),(R Z5377 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6484,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,Z4530,Z1037,Z1037⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6554,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,(R (R Z4772 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1948,Z5756,Z1948,Z1948⟩,⟨(R u120 Z2772 120),Z6860,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z533 u12 12),Z3875,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1359,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z6072,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2985,Z7221,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4214,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1492 93),(R Z5227 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6276,Z2382,Z2382⟩,⟨Z3080,Z7646,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,Z4595,Z1099,Z1099⟩,⟨(R Z1762 u97 97),Z5507,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3715,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1231 120),(R (R (R Z4789 u8 8) u20 20) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1974,Z5867,Z1974,Z1974⟩,⟨(R u120 Z2817 120),Z6921,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z557,(R (R (R Z3986 u8 8) u20 20) u72 72),Z557,Z557⟩,⟨Z1395,(R (R Z4859 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u44 Z2248 44),Z6120,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3009,Z7312,Z3009,Z3009⟩⟩,⟨⟨Z923,(R Z4302 u20 20),Z923,Z923⟩,⟨(R u29 Z1508 29),(R Z5318 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z6408,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3158,Z7721,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,Z4687,Z1131,Z1131⟩,⟨Z1834,Z5586,Z1834,Z1834⟩,⟨Z2663,Z6715,Z2663,Z2663⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3769,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5984,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2885 120),Z6984,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4014 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z4877 u8 8) u72 72) u103 103),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2316 109),Z6178,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z7504,Z3037,Z3037⟩⟩,⟨⟨Z967,Z4371,Z967,Z967⟩,⟨(R u29 Z1555 29),(R Z5356 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z6452,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3263,Z7840,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3585,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1155,(R (R Z4755 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u45 Z1873 45),Z5706,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6774,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z486 76),Z3818,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1329,(R (R Z4824 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨Z2953,Z7107,Z2953,Z2953⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4046 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u76 Z1456 76),(R (R Z4897 u8 8) u72 72),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2333 45),Z6222,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3057 64),Z7552,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1021,Z4447,Z1021,Z1021⟩,⟨(R u93 Z1593 93),(R (R Z5382 u20 20) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,Z4467,Z1026,Z1026⟩,⟨(R u64 Z1624 64),(R Z5398 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2528 49),Z6514,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3595,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1165,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1165,Z1165⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2754,Z6819,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z496 76),Z3847,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1346,(R (R Z4829 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2161,Z6050,Z2161,Z2161⟩,⟨Z2967,Z7132,Z2967,Z2967⟩⟩,⟨⟨(R u80 Z755 80),Z4146,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1476 29),(R (R Z5080 u20 20) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z6244,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u44 Z3062 44),Z7592,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z4546,Z1042,Z1042⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6564,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z3674,Z255,Z255⟩,⟨Z1198,(R (R Z4777 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1957,Z5787,Z1957,Z1957⟩,⟨Z2777,Z6875,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z541 76),Z3884,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1370,(R (R Z4847 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2215 u35 35),Z6084,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2990,Z7242,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4231,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5257,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z6354,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3100 u128 128),Z7685,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R Z4623 u103 103),Z1108,Z1108⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5531,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6676,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3730,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u120 Z1240 120),(R (R (R Z4794 u8 8) u20 20) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z1999 u35 35),Z5956,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2831,Z6951,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z3995 u8 8) u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1408,(R (R Z4865 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u44 Z2259 44),Z6132,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3023,Z7343,Z3023,Z3023⟩⟩,⟨⟨Z930,Z4314,Z930,Z930⟩,⟨(R u93 Z1529 93),(R Z5331 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2470 80),Z6426,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3206 u128 128),Z7745,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z4706,Z1138,Z1138⟩,⟨(R u99 Z1845 99),(R Z5609 u103 103),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u120 Z2671 120),Z6726,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z4812 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z5998,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6996,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4023 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u76 Z1445 76),(R (R Z4883 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2321 109),Z6192,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,Z7512,Z3044,Z3044⟩⟩,⟨⟨Z979,Z4383,Z979,Z979⟩,⟨(R u29 Z1566 29),(R Z5368 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z6470,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1030,Z4507,Z1030,Z1030⟩,⟨(R u80 Z1644 80),(R Z5409 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3615,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1172,(R (R Z4765 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1935,Z5744,Z1935,Z1935⟩,⟨(R u120 Z2762 120),Z6831,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u76 Z501 76),Z3855,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1352,(R (R Z4833 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨Z2973,Z7165,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4190 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1485 93),Z5150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6254,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3066 44),Z7625,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R Z4559 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,Z5464,Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z6612,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3682,Z267,Z267⟩,⟨Z1203,(R (R Z4782 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1966,Z5810,Z1966,Z1966⟩,⟨Z2787,Z6895,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z546 76),(R Z3911 u20 20),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1383,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1383,Z1383⟩,⟨(R u99 Z2233 99),Z6092,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2995,Z7252,Z2995,Z2995⟩⟩,⟨⟨Z900,Z4251,Z900,Z900⟩,⟨(R u29 Z1501 29),Z5305,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),Z6372,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7693,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,Z4651,Z1116,Z1116⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5544,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6682,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z320,Z3738,Z320,Z320⟩,⟨Z1254,(R (R Z4799 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2003 u35 35),Z5964,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u120 Z2870 120),Z6971,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4003 u8 8) u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1412,(R (R Z4869 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6150,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3029,Z7384,Z3029,Z3029⟩⟩,⟨⟨Z934,(R Z4338 u103 103),Z934,Z934⟩,⟨(R u93 Z1533 93),(R Z5335 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6434,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3211,Z7761,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3564,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1144,Z4727,Z1144,Z1144⟩,⟨(R u99 Z1851 99),Z5666,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2678,Z6743,Z2678,Z2678⟩⟩,⟨⟨Z455,Z3800,Z455,Z455⟩,⟨Z1316,(R (R Z4816 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u109 Z2115 109),Z6010,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z7029,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4030 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u76 Z1449 76),(R (R Z4888 u8 8) u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2325 109),Z6204,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3049,Z7525,Z3049,Z3049⟩⟩,⟨⟨Z986,Z4415,Z986,Z986⟩,⟨(R u93 Z1580 93),(R Z5373 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6478,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R Z4523 u103 103),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5416 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6548,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,(R (R Z4769 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1943,Z5751,Z1943,Z1943⟩,⟨Z2769,Z6845,Z2769,Z2769⟩⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,⟨Z1356,(R (R Z4838 u8 8) u72 72),Z1356,Z1356⟩,⟨(R Z2185 u108 108),Z6062,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,Z7207,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4207,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1489 93),(R Z5198 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6270,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3070 64),Z7638,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1091,Z4583,Z1091,Z1091⟩,⟨(R Z1759 u97 97),Z5478,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2603 113),Z6624,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3691,Z283,Z283⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z4786 u8 8) u20 20) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1971,Z5850,Z1971,Z1971⟩,⟨(R Z2809 u56 56),Z6913,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z551,(R (R Z3982 u8 8) u72 72),Z551,Z551⟩,⟨Z1391,(R (R Z4856 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u44 Z2244 44),Z6108,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2999,Z7285,Z2999,Z2999⟩⟩,⟨⟨Z920,(R Z4274 u20 20),Z920,Z920⟩,⟨(R u29 Z1505 29),(R Z5313 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6390,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7707,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z1124,Z4671,Z1124,Z1124⟩,⟨Z1831,Z5574,Z1831,Z1831⟩,⟨(R u120 Z2659 120),Z6696,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z343,Z3763,Z343,Z343⟩,⟨(R u29 Z1266 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5978,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2878 120),Z6977,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z618,(R (R Z4010 u8 8) u72 72),Z618,Z618⟩,⟨Z1420,(R (R Z4874 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u109 Z2313 109),Z6158,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3033,Z7499,Z3033,Z3033⟩⟩,⟨⟨(R Z959 u20 20),Z4359,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1552,(R Z5345 u20 20),Z1552,Z1552⟩,⟨(R u49 Z2495 49),Z6442,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3259 u128 128),Z7834,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z1148,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1148,Z1148⟩,⟨Z1860,Z5699,Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z6759,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z3813,Z478,Z478⟩,⟨Z1323,(R (R Z4820 u8 8) u72 72),Z1323,Z1323⟩,⟨(R Z2133 u97 97),Z6018,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2939 113),Z7087,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,(R (R Z4039 u8 8) u72 72),Z724,Z724⟩,⟨(R u76 Z1453 76),(R (R Z4893 u8 8) u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2330 45),Z6216,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,Z7542,Z3054,Z3054⟩⟩,⟨⟨Z1018,Z4435,Z1018,Z1018⟩,⟨(R u93 Z1590 93),(R Z5379 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6486,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z4531,Z1038,Z1038⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6556,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z4773 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1949,Z5771,Z1949,Z1949⟩,⟨(R u120 Z2773 120),Z6861,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3878,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1360,(R (R Z4842 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨Z2986,Z7227,Z2986,Z2986⟩⟩,⟨⟨Z830,Z4215,Z830,Z830⟩,⟨(R u93 Z1493 93),Z5237,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6280,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3082,Z7647,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z4599,Z1101,Z1101⟩,⟨(R Z1763 u97 97),Z5508,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6660,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3719,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1232,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1232,Z1232⟩,⟨Z1975,Z5868,Z1975,Z1975⟩,⟨(R u120 Z2818 120),Z6922,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z564,(R (R (R Z3987 u8 8) u20 20) u72 72),Z564,Z564⟩,⟨Z1400,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1400,Z1400⟩,⟨(R u44 Z2250 44),Z6122,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3018,Z7324,Z3018,Z3018⟩⟩,⟨⟨Z925,(R Z4306 u20 20),Z925,Z925⟩,⟨(R u29 Z1509 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2433 u103 103),Z6410,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 Z3169 64),Z7725,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3527,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1132,Z4691,Z1132,Z1132⟩,⟨(R u44 Z1835 44),Z5601,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2665 120),Z6718,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3773,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5986,Z2067,Z2067⟩,⟨(R (R u120 Z2887 120) u128 128),Z6986,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4015 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z7506,Z3038,Z3038⟩⟩,⟨⟨Z968,Z4375,Z968,Z968⟩,⟨(R u29 Z1556 29),(R Z5358 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2500 49),Z6454,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3265 64),Z7844,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3586,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1156,(R (R Z4756 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u109 Z1905 109),Z5712,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6775,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z488 76),Z3820,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1330,(R (R Z4825 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u44 Z2150 44),Z6034,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2958,Z7118,Z2958,Z2958⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4047 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1457,(R (R Z4901 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u45 Z2334 45),Z6224,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7559,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z1022,Z4450,Z1022,Z1022⟩,⟨(R u93 Z1594 93),(R Z5383 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6502,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,Z4470,Z1027,Z1027⟩,⟨(R Z1627 u16 16),(R Z5400 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2529 49),Z6516,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3596,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1167,(R (R Z4761 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1925,Z5735,Z1925,Z1925⟩,⟨(R Z2755 u56 56),Z6821,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z497 76),Z3848,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1347,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1347,Z1347⟩,⟨Z2170,Z6052,Z2170,Z2170⟩,⟨Z2969,Z7160,Z2969,Z2969⟩⟩,⟨⟨Z776,(R Z4158 u103 103),Z776,Z776⟩,⟨(R u29 Z1477 29),Z5093,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6246,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3063 64),Z7610,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3427,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1044 29),Z4547,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5442,Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z6606,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨Z1199,(R (R Z4778 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1960,Z5800,Z1960,Z1960⟩,⟨Z2778,Z6876,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z542 76),Z3885,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1380,(R (R Z4848 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u99 Z2229 99),Z6086,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2991,Z7243,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4234,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5295,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),Z6358,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7689,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R Z4627 u103 103),Z1111,Z1111⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5541,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2628,Z6678,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3732,Z300,Z300⟩,⟨(R u120 Z1242 120),(R (R (R Z4796 u8 8) u20 20) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2000 u35 35),Z5958,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R Z2839 u103 103),Z6956,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z3998 u8 8) u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1409,(R (R Z4866 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6138,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3024,Z7347,Z3024,Z3024⟩⟩,⟨⟨Z931,Z4319,Z931,Z931⟩,⟨(R u93 Z1530 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),Z6428,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3207 u128 128),Z7754,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3545,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1140,Z4722,Z1140,Z1140⟩,⟨(R u99 Z1847 99),Z5618,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u120 Z2672 120),Z6728,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3795,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1309,(R (R Z4813 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨(R (R u120 Z2892 120) u128 128),Z7011,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4025 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1446,(R (R Z4884 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u109 Z2322 109),Z6194,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,Z7514,Z3045,Z3045⟩⟩,⟨⟨Z980,Z4386,Z980,Z980⟩,⟨(R u29 Z1567 29),(R Z5370 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6472,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1031,Z4511,Z1031,Z1031⟩,⟨(R u80 Z1646 80),(R Z5410 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3618,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1175,(R (R Z4766 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1936,Z5745,Z1936,Z1936⟩,⟨(R u120 Z2763 120),Z6840,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z504,Z3857,Z504,Z504⟩,⟨Z1353,(R (R Z4835 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2182,Z6058,Z2182,Z2182⟩,⟨Z2975,Z7182,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4199,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1486 93),Z5175,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,Z7628,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z4563,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z5466,Z1753,Z1753⟩,⟨(R u49 Z2590 49),Z6614,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3684,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4783 u8 8) u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1967,(R Z5835 u103 103),Z1967,Z1967⟩,⟨Z2802,Z6903,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z3977 u8 8) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1386,(R (R Z4852 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u99 Z2235 99),Z6094,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2996,Z7266,Z2996,Z2996⟩⟩,⟨⟨(R Z904 u20 20),(R Z4254 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1502 29),Z5310,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z6378,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7694,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1117,Z4654,Z1117,Z1117⟩,⟨Z1818,Z5548,Z1818,Z1818⟩,⟨(R Z2652 u20 20),Z6683,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z321 u8 8),Z3739,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z4800 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u120 Z2872 120),Z6972,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4006 u8 8) u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1413,(R (R Z4870 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z6152,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3030,Z7390,Z3030,Z3030⟩⟩,⟨⟨Z936,Z4347,Z936,Z936⟩,⟨(R u93 Z1534 93),(R Z5338 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6436,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3216 64),Z7803,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,Z4730,Z1145,Z1145⟩,⟨(R u99 Z1854 99),Z5669,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2682 49),Z6746,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3809,Z459,Z459⟩,⟨Z1317,(R (R Z4817 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u109 Z2116 109),Z6012,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z7042,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z714,(R (R Z4031 u8 8) u72 72),Z714,Z714⟩,⟨Z1450,(R (R Z4889 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z6210,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3051,Z7526,Z3051,Z3051⟩⟩,⟨⟨Z988,Z4419,Z988,Z988⟩,⟨(R u93 Z1581 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6480,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,Z4526,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5417 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6550,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1184,(R (R Z4770 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1945,Z5752,Z1945,Z1945⟩,⟨Z2770,Z6857,Z2770,Z2770⟩⟩,⟨⟨Z529,Z3873,Z529,Z529⟩,⟨Z1357,(R (R Z4839 u8 8) u72 72),Z1357,Z1357⟩,⟨(R Z2186 u108 108),Z6064,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2983,Z7209,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z819 80),Z4210,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1490 93),(R Z5203 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6272,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7640,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨(R Z1760 u97 97),Z5479,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6654,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z290,Z3696,Z290,Z290⟩,⟨Z1228,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1228,Z1228⟩,⟨Z1972,Z5861,Z1972,Z1972⟩,⟨(R Z2810 u56 56),Z6915,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z554,(R (R Z3983 u8 8) u72 72),Z554,Z554⟩,⟨Z1393,(R (R Z4857 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u44 Z2245 44),Z6114,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3005,Z7308,Z3005,Z3005⟩⟩,⟨⟨Z921,(R Z4291 u20 20),Z921,Z921⟩,⟨(R u29 Z1506 29),(R Z5314 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z6402,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7710,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,Z4674,Z1127,Z1127⟩,⟨(R u44 Z1832 44),Z5584,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2660 120),Z6704,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3765,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5980,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2879 120),Z6979,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4011 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1426,(R (R Z4875 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u109 Z2314 109),Z6160,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,Z7501,Z3034,Z3034⟩⟩,⟨⟨(R Z960 u20 20),Z4362,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1553,(R Z5347 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6444,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3260 u128 128),Z7835,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3581,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1149,(R (R Z4753 u8 8) u72 72),Z1149,Z1149⟩,⟨(R Z1870 u108 108),Z5700,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z6771,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3814,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1327,(R (R Z4821 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨Z2942,Z7092,Z2942,Z2942⟩⟩,⟨⟨Z741,(R (R Z4042 u8 8) u72 72),Z741,Z741⟩,⟨Z1454,(R (R Z4895 u8 8) u72 72),Z1454,Z1454⟩,⟨(R u45 Z2331 45),Z6218,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u44 Z3055 44),Z7543,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z1019,(R Z4439 u103 103),Z1019,Z1019⟩,⟨(R u93 Z1591 93),(R Z5380 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6488,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,Z4534,Z1039,Z1039⟩,⟨Z1733,Z5424,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6558,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1195,(R (R Z4774 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1951,Z5780,Z1951,Z1951⟩,⟨(R u120 Z2774 120),Z6869,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3879,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1362,(R (R Z4843 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u44 Z2193 44),Z6079,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2987,Z7235,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4226,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5240,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z6284,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3087,Z7649,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z4602,Z1102,Z1102⟩,⟨(R u99 Z1799 99),Z5521,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3725,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u120 Z1234 120),(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1976,Z5872,Z1976,Z1976⟩,⟨(R u120 Z2820 120),Z6926,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z3990 u8 8) u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1403,(R (R Z4861 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u44 Z2253 44),Z6126,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3020,Z7326,Z3020,Z3020⟩⟩,⟨⟨Z926,(R Z4307 u20 20),Z926,Z926⟩,⟨(R u29 Z1510 29),(R Z5320 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6412,Z2435,Z2435⟩,⟨Z3183,Z7730,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,Z4698,Z1133,Z1133⟩,⟨(R u44 Z1836 44),Z5605,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2666 120),Z6719,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3774,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2068 120),Z5988,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6987,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1442 76),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,Z7507,Z3041,Z3041⟩⟩,⟨⟨Z969,Z4378,Z969,Z969⟩,⟨(R u29 Z1557 29),(R Z5360 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),Z6456,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3267 64),Z7846,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3589,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1158,(R (R Z4757 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5720,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6798,Z2742,Z2742⟩⟩,⟨⟨(R u76 Z489 76),Z3823,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1332,(R (R Z4826 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u44 Z2151 44),Z6036,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2959,Z7122,Z2959,Z2959⟩⟩,⟨⟨(R Z747 u16 16),(R Z4126 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u76 Z1458 76),(R (R Z4902 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2335 45),Z6226,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3059 64),Z7578,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1023,Z4459,Z1023,Z1023⟩,⟨(R u93 Z1595 93),(R Z5385 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6504,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36111 ok36111)
