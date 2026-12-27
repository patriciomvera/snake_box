import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s36824 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 958521) (lf 6493992581253686394892) (lf 90117)) (node (lf 86441664369572064459407374) (lf 123158389964846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307581975) (lf 6641611585233067819048) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 1044920335097200652) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 2751537159) (lf 3375389) (lf 9076861011850404134926) (lf 2751537159)) (node (lf 127005338443943) (lf 7379400270195359711248) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074925) (lf 1144024268058198060) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961448981879698046982) (lf 3342663) (lf 9076770944255903072278) (lf 9961448981879698046982)) (node (lf 3154468875) (lf 7822338300747308433424) (lf 3154468875) (lf 3154468875)) (node (lf 57729259987013) (lf 1135019268363616308) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1071957876786708536) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087519248530) (lf 810737553593761820) (lf 9002902917461288992816) (lf 954862087519248530)) (node (lf 1450033) (lf 1144030864054321180) (lf 1450033) (lf 1450033)) (node (lf 16040681671) (lf 1008922878454431820) (lf 16040681671) (lf 16040681671)) (node (lf 1144045712696983726) (lf 5534689829625983565832) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1597587) (lf 139105000128748) (lf 8781478918390379118604) (lf 1597587)) (node (lf 105563720745104) (lf 123157517459510) (lf 105563720745104) (lf 105563720745104)) (node (lf 135801968418983) (lf 123158188589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 972862741193359374) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 900812293645844612) (lf 3326245) (lf 7305703368091958116372) (lf 900812293645844612)) (node (lf 57727112241189) (lf 7895963147455695224848) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325151) (lf 1135006073821233198) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 792724804284579878) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854089) (lf 3514795) (lf 9076590807967389319204) (lf 26939175854089)) (node (lf 90673421238059478307651620) (lf 7895918118056491204636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 139650863120438) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1130537660042870852) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171532435) (lf 105564056305694) (lf 9002902921859335503928) (lf 118208171532435)) (node (lf 97318524493969) (lf 1135001674700914718) (lf 97318524493969) (lf 97318524493969)) (node (lf 123158994157712) (lf 698134917183275016) (lf 123158994157712) (lf 123158994157712)) (node (lf 16443662515) (lf 8707601867903835865096) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 6493929531958414721038) (lf 13221568645)) (node (lf 29140078338053) (lf 16913006755) (lf 29140078338053) (lf 29140078338053)) (node (lf 3825655849) (lf 1135024765116530728) (lf 3825655849) (lf 3825655849)) (node (lf 123159866687700) (lf 882790749048438804) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 15944059559941) (lf 3440943) (lf 9076770943156391444500) (lf 15944059559941)) (node (lf 57728185999369) (lf 7527055287578597376016) (lf 57728185999369) (lf 57728185999369)) (node (lf 55531042086981) (lf 7822320302841473335342) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 1130537658029604902) (lf 1876163) (lf 1876163))) (node (node (lf 9731940489) (lf 3187075) (lf 8707908128071660404772) (lf 9731940489)) (node (lf 1062946280693907596) (lf 7822203199355556839452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128107668906121) (lf 139654889652278) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541313192) (lf 1130533263338471512) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5973155863) (lf 900827139132686376) (lf 8707836088069808390212) (lf 5973155863)) (node (lf 12282388627) (lf 900825489194156062) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 7969822176946659196936) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617434119) (lf 3162383) (lf 7969822180245194080270) (lf 2617434119)) (node (lf 8412526040113757855906) (lf 123159530987604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 499755) (lf 1135006073687015468) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 792718756635082774) (lf 1810587) (lf 1810587))) (node (node (lf 112711552966797) (lf 3506487) (lf 9002803823975835500566) (lf 112711552966797)) (node (lf 101716168319113) (lf 1008906381753237520) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630687899719) (lf 864791196093300788) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 1130534360165761072) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 900799095143686160) (lf 8707908129171172032550) (lf 1220629)) (node (lf 97318524510351) (lf 954868684588482588) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 139652339597398) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1130537662727225452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269907) (lf 123156845584428) (lf 9076843038133824847960) (lf 1269907)) (node (lf 134702322573461) (lf 1008922875367424030) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 698139315498287116) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280234678) (lf 8781623031379431981064) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1138821) (lf 860249) (lf 9002749775282748817420) (lf 1138821)) (node (lf 12819095695) (lf 105565197197364) (lf 12819095695) (lf 12819095695)) (node (lf 93696104730989123407855638) (lf 1008901985317273640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1107970729880502284) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 4899086345) (lf 3490077) (lf 6789077440436839301140) (lf 4899086345)) (node (lf 100617059360903) (lf 6198817656675055681552) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 1135019267826745388) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 792723704772952100) (lf 16980353237) (lf 16980353237))) (node (node (lf 10671497359) (lf 3440973) (lf 6494001601647080685604) (lf 10671497359)) (node (lf 15772000427) (lf 1008922874427899920) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1008923976355463220) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130538758749208632) (lf 7047274567) (lf 7047274567))) (node (node (lf 1237015) (lf 918841536836894748) (lf 9002983982254581809200) (lf 1237015)) (node (lf 26941189333009) (lf 139653010391068) (lf 26941189333009) (lf 26941189333009)) (node (lf 16040648847) (lf 138553499156556) (lf 16040648847) (lf 16040648847)) (node (lf 909417) (lf 8707529810309797806088) (lf 909417) (lf 909417)))) (node (node (node (lf 1409359877) (lf 140204310388959) (lf 7969876222341210996748) (lf 1409359877)) (node (lf 123158188507280) (lf 139651064447030) (lf 123158188507280) (lf 123158188507280)) (node (lf 135802505322647) (lf 7822320299542938452008) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 1062934733740933134) (lf 5973401685) (lf 5973401685))) (node (node (lf 5033287691) (lf 3309863) (lf 7969822183543728963604) (lf 5033287691)) (node (lf 31338833174537) (lf 6420241635954756255760) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953526449) (lf 7896026214343152943150) (lf 12953526449) (lf 12953526449)) (node (lf 17114587295) (lf 1130504672680280102) (lf 17114587295) (lf 17114587295))) (node (node (lf 1225005488064806920) (lf 3342691) (lf 8560118002699601379364) (lf 1225005488064806920)) (node (lf 97318390292645) (lf 6346436651858344083484) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 1144024268729286710) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 1130522267014070342) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145159) (lf 900827138461597726) (lf 9002983986652628320312) (lf 118209782145159)) (node (lf 106114751766673) (lf 864790095105261598) (lf 106114751766673) (lf 106114751766673)) (node (lf 7718232147) (lf 698139315229851656) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 7969741112153366380552) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 7969669057857863204878) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 918844288233209928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 466997) (lf 139654889537576) (lf 466997) (lf 466997)) (node (lf 761939) (lf 972862741596012564) (lf 761939) (lf 761939))) (node (node (lf 42334217707533) (lf 3309873) (lf 9076861015148939018260) (lf 42334217707533)) (node (lf 101716168335525) (lf 1135002773273034768) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 1144024268192415790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130504673351368752) (lf 1892547) (lf 1892547))) (node (node (lf 11879456905) (lf 734172510832263184) (lf 7969786164642314584102) (lf 11879456905)) (node (lf 26941189316623) (lf 1144009973333082140) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925323) (lf 123158725656648) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1130538760896692312) (lf 15906726091) (lf 15906726091))) (node (node (lf 5973155849) (lf 123156577148968) (lf 9003074065242245660740) (lf 5973155849)) (node (lf 31339638464533) (lf 123158188507166) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 1130522262853320712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041811574325428) (lf 9076626821371245559816) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 7305793436785970806798) (lf 10134560903)) (node (lf 1368103) (lf 16913268771) (lf 1368103) (lf 1368103)) (node (lf 94905178124558540946620442) (lf 1135007173198659628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 828744803063103510) (lf 1826971) (lf 1826971))) (node (node (lf 7527046286980976582794) (lf 3506491) (lf 8707691947592964833302) (lf 7527046286980976582794)) (node (lf 128105521225897) (lf 918839886764146704) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736542807803314182) (lf 1144014372990271540) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1130538758212337712) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 123156242235408) (lf 7305739412282139934768) (lf 46731190509587)) (node (lf 131403519221927) (lf 139650862907420) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 7822338331533634011208) (lf 13758931085) (lf 13758931085)) (node (lf 1067481769849749676) (lf 1130538762238869612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10478164980977407000588) (lf 139651064365100) (lf 9076870059731589120088) (lf 10478164980977407000588)) (node (lf 134702322458773) (lf 1135024764445442078) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 738675560435449868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974965) (lf 9003074032256896827400) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1138823) (lf 13872483031964266987576) (lf 7969786150348663422988) (lf 1138823)) (node (lf 15100797085) (lf 123158390014004) (lf 15100797085) (lf 15100797085)) (node (lf 101717107957911) (lf 7822230227550390878248) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 738675560569667598) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 92918464454791) (lf 3440927) (lf 6493992585651732906004) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 7379409277394614468624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 1144030865128063020) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 891802896575283236) (lf 16980353181) (lf 16980353181))) (node (node (lf 96217938911367) (lf 3391829) (lf 8707610890496253411364) (lf 96217938911367)) (node (lf 1417261) (lf 1135024763505917968) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 139653010587700) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1130522266879852612) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080563207) (lf 123158389817372) (lf 7969876246530466807864) (lf 2080563207)) (node (lf 3288703017) (lf 1008898686111252510) (lf 3288703017) (lf 3288703017)) (node (lf 1679505) (lf 1144031967324061780) (lf 1679505) (lf 1679505)) (node (lf 7315726385) (lf 7305586267904576503816) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 2483134469) (lf 1148555360443547838) (lf 8707754992490189996044) (lf 2483134469)) (node (lf 417827) (lf 112163072270412) (lf 417827) (lf 417827)) (node (lf 9076653869361651925142) (lf 1008918477991936040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1130485979774369812) (lf 5973385289) (lf 5973385289))) (node (node (lf 13624500363) (lf 3457321) (lf 7305793440084505690132) (lf 13624500363)) (node (lf 26940786647049) (lf 7379472327789397770256) (lf 26940786647049) (lf 26940786647049)) (node (lf 614467) (lf 900825490267897902) (lf 614467) (lf 614467)) (node (lf 1843417) (lf 1130512369261789222) (lf 1843417) (lf 1843417))) (node (node (lf 97316511015053) (lf 3482023) (lf 8560172045895129923620) (lf 97316511015053)) (node (lf 130303739125925) (lf 6641602571436743295004) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 1008922876978036790) (lf 15638012101) (lf 15638012101)) (node (lf 860201) (lf 1130533262130511942) (lf 860201) (lf 860201))) (node (node (lf 963870385950048390) (lf 139648916766750) (lf 9003074058645175894072) (lf 963870385950048390)) (node (lf 864788446912512144) (lf 1135006072747491358) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295916691) (lf 738675560167014408) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 7231916385199915925512) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1105927) (lf 3178761) (lf 7969741115451901263886) (lf 1105927)) (node (lf 125905692598437) (lf 139651400097864) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288719529) (lf 7895990184446622285868) (lf 106115288719529) (lf 106115288719529)) (node (lf 778315) (lf 1062934734143586324) (lf 778315) (lf 778315))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 6494001593950499291158) (lf 81000834017446539126980612)) (node (lf 97318121824393) (lf 7527082309176361648144) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 1144026467215704110) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1130512369932877872) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 878296495001272336) (lf 7969822193439333613606) (lf 1543675923)) (node (lf 34637770711055) (lf 1008905283046899740) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 123158994092108) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 1130534363923857512) (lf 1941613) (lf 1941613))) (node (node (lf 1261056277933637640) (lf 139649252352040) (lf 9002983994349209714758) (lf 1261056277933637640)) (node (lf 93089501971846011145191444) (lf 7822320294045380313118) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 1130533257969762312) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421719) (lf 8707745983091911983112) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 8560181040999756775438) (lf 11208351879)) (node (lf 30239724199943) (lf 17047486499) (lf 30239724199943) (lf 30239724199943)) (node (lf 2056383) (lf 963875884916981804) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 891797948437413910) (lf 2056395) (lf 2056395))) (node (node (lf 25839664226315) (lf 3195205) (lf 7969876227838769135638) (lf 25839664226315)) (node (lf 8560118009301034123428) (lf 138551351181328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512007) (lf 138551351476276) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1130512370469748792) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465157) (lf 138548129325072) (lf 9002839867066505691184) (lf 29139004465157)) (node (lf 131404458746023) (lf 1135017067729715228) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 1008922878185996360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 10537312397) (lf 900815593925050414) (lf 9076861061328427384936) (lf 10537312397)) (node (lf 1098977826827436180) (lf 139654889455646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 828747552983023628) (lf 1761367) (lf 1761367)) (node (lf 974953) (lf 6051198665889813790732) (lf 974953) (lf 974953))))) (node (node (node (node (lf 1204363) (lf 2089211) (lf 9076590794773249785868) (lf 1204363)) (node (lf 12953297041) (lf 105565330628662) (lf 12953297041) (lf 12953297041)) (node (lf 101717107859607) (lf 7379517376979811090472) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130504671069667342) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110512261177481) (lf 3178789) (lf 6494001592850987663380) (lf 110512261177481)) (node (lf 1384489) (lf 6346436645261274316816) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 138553498894380) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 1062939682415673380) (lf 1843423) (lf 1843423))) (node (node (lf 6420178585566483398790) (lf 3408215) (lf 7969786163542802956324) (lf 6420178585566483398790)) (node (lf 59926672416805) (lf 139654889340944) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532535098123517960) (lf 954868686333313078) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577798375) (lf 1130533261996294212) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327059) (lf 774708756708950046) (lf 7969885253729721565240) (lf 30238650327059)) (node (lf 97318524526761) (lf 7379472335485979164702) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101173961) (lf 139653010866262) (lf 15101173961) (lf 15101173961)) (node (lf 1990771) (lf 6125057697579801018376) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 9076770938758344933388) (lf 4630814725)) (node (lf 1466531) (lf 117660629778499) (lf 1466531) (lf 1466531)) (node (lf 1515577) (lf 1008922876038512680) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 792714906532446228) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 24740152582155) (lf 3457325) (lf 7969885233938512265236) (lf 24740152582155)) (node (lf 57727112224777) (lf 1135001673761390608) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 123158188638254) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11879456911) (lf 3375481) (lf 8560262117887677497380) (lf 11879456911)) (node (lf 130304007577741) (lf 1008900885000323100) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 1135024766056054838) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 1130538759688732742) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3825393685) (lf 783718705078321192) (lf 8707755023276515573828) (lf 3825393685)) (node (lf 92487031301390908245950482) (lf 7896026205547059920926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 1130500272620437512) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 9002803816279254106120) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 7969786151448175050766) (lf 4764803079)) (node (lf 99517413499013) (lf 138552155930691) (lf 99517413499013) (lf 99517413499013)) (node (lf 105565532897448) (lf 7379508371979579588652) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037))) (node (node (lf 112711552868493) (lf 3359031) (lf 6789194535126662774806) (lf 112711552868493)) (node (lf 128104447402121) (lf 1144013271062708240) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 1135024765519183918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1130531061630828592) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 105562780491792) (lf 7969885243834116915238) (lf 14161191059)) (node (lf 91277957880799342247591950) (lf 1008906382558543900) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939107644646129676) (lf 138552693751892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 1130538761970434152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 253979) (lf 900827139401121836) (lf 9003074066341757288518) (lf 253979)) (node (lf 101716973740181) (lf 1144024267118673950) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 1130537656016338952) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310192311) (lf 8707754990291166740488) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 9002983963562884136974) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 17047716003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1044920335768289302) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961376916589078724614) (lf 3162439) (lf 7969885235038023893014) (lf 9961376916589078724614)) (node (lf 8560118009301034107016) (lf 7896107262643771342864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503777927) (lf 1135017069340327988) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1044936279022436408) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626117) (lf 774708756574732316) (lf 8560172052492199690288) (lf 99516339626117)) (node (lf 8781442908838841073806) (lf 1135019266753003548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1827015) (lf 1144031966518755400) (lf 1827015) (lf 1827015)) (node (lf 16040943791) (lf 6493893499862860808200) (lf 16040943791) (lf 16040943791))) (node (node (lf 10551816850382935736334) (lf 954870335063883822) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 65424767508519) (lf 7527046293573482151976) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 891797947766325260) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 7305577262904345001996) (lf 7986815033) (lf 7986815033)))))) (node (node (node (node (node (lf 90119) (lf 7852597337) (lf 6789140486433576091660) (lf 90119)) (node (lf 10671546511) (lf 138550143377454) (lf 10671546511) (lf 10671546511)) (node (lf 65424633159703) (lf 6715398561528040243240) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 1130531059214909452) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 4899020807) (lf 3391773) (lf 6051207677487115059220) (lf 4899020807)) (node (lf 100616656707719) (lf 1008892088101863440) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074909) (lf 7822338316140471222316) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 1130537656955863062) (lf 16980386013) (lf 16980386013))) (node (node (lf 9731956875) (lf 3424585) (lf 9076843001849941131286) (lf 9731956875)) (node (lf 7181033515) (lf 1008918476381323280) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 1144026467618357300) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1130534360702631992) (lf 1892455) (lf 1892455))) (node (node (lf 954862087049461892) (lf 105564056289308) (lf 8560262124484747264048) (lf 954862087049461892)) (node (lf 26941189365801) (lf 1135024764311224348) (lf 26941189365801) (lf 26941189365801)) (node (lf 13624729743) (lf 1135023668020805708) (lf 13624729743) (lf 13624729743)) (node (lf 7449976937) (lf 6493920521460625080328) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 7158066364012550996100) (lf 139105000128732) (lf 9002839847275296391180) (lf 7158066364012550996100)) (node (lf 123155906789520) (lf 123157516673078) (lf 123155906789520) (lf 123155906789520)) (node (lf 135801968418967) (lf 138551351377960) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 1130522263255973902) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 900812294115631238) (lf 3162407) (lf 7969786154746709934100) (lf 900812294115631238)) (node (lf 31339370061863) (lf 1008898685171728400) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691389105) (lf 864791195690647598) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 792724802137096230) (lf 14967038111) (lf 14967038111))) (node (node (lf 26939175837705) (lf 3162467) (lf 7231952429390097743908) (lf 26939175837705)) (node (lf 90673421184014633310388236) (lf 1008893188418813980) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270279) (lf 7896107283534492270646) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 1107993270875504708) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488007) (lf 105563720015902) (lf 8560262128882793775160) (lf 100615985488007)) (node (lf 106114751783057) (lf 1144008873955655710) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 6494001586253917896712) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 6789077437138304417806) (lf 10000375941)) (node (lf 55528894341157) (lf 17047224483) (lf 55528894341157) (lf 55528894341157)) (node (lf 3825655849) (lf 1144031964371271720) (lf 3825655849) (lf 3825655849)) (node (lf 123159866687688) (lf 1130511268542185492) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 24740152582149) (lf 3457327) (lf 8707908119275567382548) (lf 24740152582149)) (node (lf 89464347826477860678582280) (lf 7822203192758487072784) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 97926681115943860034904130) (lf 7896107279136445759534) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 1107976778201088038) (lf 1876131) (lf 1876131))) (node (node (lf 11879456909) (lf 3219847) (lf 9076861023945032040484) (lf 11879456909)) (node (lf 1062944631225090188) (lf 7895990175650529263644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 918844288031883336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108407095464) (lf 1130534362850115672) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3825377289) (lf 918826693899681832) (lf 9002983993249698086980) (lf 3825377289)) (node (lf 16308953267) (lf 918839887703670814) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 891797947497889800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513849524) (lf 8560117987306438590472) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4764917767) (lf 3211535) (lf 8560117990604973473806) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 138552693514324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516147) (lf 1144013272941756460) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 792716006044074006) (lf 1827027) (lf 1827027))) (node (node (lf 6346382602072256233604) (lf 3359035) (lf 9076590800270807924758) (lf 6346382602072256233604)) (node (lf 128105521160357) (lf 1135007171319611408) (lf 128105521160357) (lf 128105521160357)) (node (lf 47833655336967) (lf 7896026217641687826484) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 1098975076504469552) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946329107) (lf 900827137522073616) (lf 8781713119864653971494) (lf 1946329107)) (node (lf 131403519221931) (lf 963875883843239964) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871693) (lf 16913268928) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1108015258624950299) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269899) (lf 123158389948460) (lf 8781713147352444665944) (lf 1269899)) (node (lf 101716973625493) (lf 1135023664933797918) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 666609718919331852) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 9002983960264349253640) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204357) (lf 860217) (lf 6494001588452941152268) (lf 1204357)) (node (lf 8191210140077751713934) (lf 954862087988478004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 93696104703966975552176150) (lf 1135002774883647528) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 698139315632504846) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 40134926016521) (lf 3522845) (lf 7969669061156398088212) (lf 40134926016521)) (node (lf 127005875364007) (lf 6420178585559972954128) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 1144026467081486380) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 1130500274499485732) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745239183) (lf 3457357) (lf 6789149506826970382372) (lf 11745239183)) (node (lf 11745452171) (lf 1135023663994273808) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 1135024765921837108) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 891820488761327684) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080563219) (lf 954852741669879836) (lf 9076770958549554233392) (lf 2080563219)) (node (lf 3288719401) (lf 139654889439260) (lf 3288719401) (lf 3288719401)) (node (lf 1071978770662473870) (lf 139653010784332) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449944113) (lf 6124994647185017716744) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 2483101701) (lf 140204310388927) (lf 8560172032700990390284) (lf 2483101701)) (node (lf 123158188490896) (lf 109964049014856) (lf 123158188490896) (lf 123158188490896)) (node (lf 135801968320663) (lf 1008916278968647720) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1071941932995690510) (lf 5973401685) (lf 5973401685))) (node (node (lf 9597722763) (lf 3326247) (lf 8560117993903508357140) (lf 9597722763)) (node (lf 57728185999399) (lf 6641602564839673528336) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624272048) (lf 1008906383766503470) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843423) (lf 882796796832153638) (lf 1843423) (lf 1843423))) (node (node (lf 1225005488064790536) (lf 3178861) (lf 8707691955289546227748) (lf 1225005488064790536)) (node (lf 97318390292621) (lf 7822176177757792567324) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 1008918478931460150) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 1044943975603830854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 819742003734659206) (lf 123156242350110) (lf 9076770962947600744504) (lf 819742003734659206)) (node (lf 106114751733905) (lf 7379508364282998194206) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839151123) (lf 1130484879457419272) (lf 5839151123) (lf 5839151123)) (node (lf 7852679221) (lf 8560036922513145774088) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 6493992582353198022670) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 138551887462467) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 466985) (lf 6641611587432091074604) (lf 466985) (lf 466985)) (node (lf 761931) (lf 1130522263658627092) (lf 761931) (lf 761931))) (node (node (lf 42334217805837) (lf 3195187) (lf 6493992586751244533782) (lf 42334217805837)) (node (lf 92919941079177) (lf 1144009972527775760) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 7896125293534955274286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 882802294390292528) (lf 1892515) (lf 1892515))) (node (node (lf 1187977) (lf 756694357259911184) (lf 8560081975002093977638) (lf 1187977)) (node (lf 61026184060967) (lf 864790094971043868) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663115) (lf 138551888445512) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 1062977065811017832) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261056275651919880) (lf 123158389915688) (lf 9076861041537218084932) (lf 1261056275651919880)) (node (lf 64325255864357) (lf 138551351296030) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 1044920334828765192) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208302727) (lf 3408145) (lf 7969876223440722624526) (lf 11208302727)) (node (lf 30239724216359) (lf 16913268899) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564851) (lf 1144014372453400620) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130504671606538262) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 8781478923887937257494) (lf 7527046286980775231620)) (node (lf 128104984289417) (lf 954868683783176208) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217821732469624815622) (lf 900825490670551092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 882806692436803640) (lf 7852564517) (lf 7852564517))) (node (node (lf 3557007381) (lf 123154966536208) (lf 7969822198936891752496) (lf 3557007381)) (node (lf 131403519221903) (lf 7527172387765978988572) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 1135019269705793608) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930401964) (lf 1130537662861443182) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10478164998020038606868) (lf 105564794544174) (lf 9076897081329353392216) (lf 10478164998020038606868)) (node (lf 828761849185206420) (lf 1144031963700183070) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9002984002601856041108) (lf 747682759690207244) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 9076861008551869251592) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1204359) (lf 1007731) (lf 8560081960708442816524) (lf 1204359)) (node (lf 12953313425) (lf 138550546030644) (lf 12953313425) (lf 12953313425)) (node (lf 135802102669491) (lf 1008905283852206120) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 747682759824424974) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110512261111943) (lf 3473695) (lf 6789140490831622602772) (lf 110512261111943)) (node (lf 8486285992611741450374) (lf 7895918111459421437968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 1008923975818592300) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911))) (node (node (lf 10671480967) (lf 3424597) (lf 6789194542823244169252) (lf 10671480967)) (node (lf 26941055131685) (lf 1144031962760658960) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101460469257547055112) (lf 139654889635892) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798631) (lf 1044942876092203076) (lf 7986798631) (lf 7986798631))) (node (node (lf 3691241495) (lf 138549405122588) (lf 8560172056890246201400) (lf 3691241495)) (node (lf 3288702993) (lf 1134999475677626398) (lf 3288702993) (lf 3288702993)) (node (lf 1843401) (lf 138553499222100) (lf 1843401) (lf 1843401)) (node (lf 892977) (lf 7969669054559328321544) (lf 892977) (lf 892977)))) (node (node (node (lf 4630618117) (lf 1148555359906676926) (lf 8560262104693537964044) (lf 4630618117)) (node (lf 1351843) (lf 112163071557699) (lf 1351843) (lf 1351843)) (node (lf 9076626847213796245654) (lf 1135019267558309928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729173) (lf 738675560972320788) (lf 729173) (lf 729173))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 7969876226739257507860) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 7822194185559232315408) (lf 57727649128485) (lf 57727649128485)) (node (lf 680003) (lf 918839888777412654) (lf 680003) (lf 680003)) (node (lf 843877) (lf 972868789379727398) (lf 843877) (lf 843877))) (node (node (lf 9731956877) (lf 3539313) (lf 7969885242734605287460) (lf 9731956877)) (node (lf 130303739125901) (lf 864785696924467228) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 1135023666544410678) (lf 13490495625) (lf 13490495625)) (node (lf 7047028777) (lf 1071965573368102982) (lf 7047028777) (lf 7047028777))) (node (node (lf 963870386419851398) (lf 774711505823563816) (lf 9076861034940148318264) (lf 963870386419851398)) (node (lf 864788446778294416) (lf 1144013272002232350) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 7305703361494888349704) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 6789194530728616263694) (lf 1006706695)) (node (lf 99517145063557) (lf 954875276826345507) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288703145) (lf 1008901985585709100) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007711) (lf 1071941933398343700) (lf 1007711) (lf 1007711))) (node (node (lf 95117487743115) (lf 3473717) (lf 6789149499130388987926) (lf 95117487743115)) (node (lf 128104984289447) (lf 7822230214356251344912) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 1008922876441165870) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 972874286937866288) (lf 1990851) (lf 1990851))) (node (node (lf 82814444134824463330082835) (lf 783715955024183312) (lf 8560118003799113007142) (lf 82814444134824463330082835)) (node (lf 61026049777679) (lf 1135006072613273628) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 138552156880972) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315497005) (lf 1099005862830047336) (lf 7315497005) (lf 7315497005))) (node (node (lf 1261056277933621256) (lf 783720904101576748) (lf 9076770970644182138950) (lf 1261056277933621256)) (node (lf 93091568025198314593337364) (lf 7896107270340352737310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1071941932593037320) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421687) (lf 9002893888271801679880) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 8560262105793049591822) (lf 13355835527)) (node (lf 56628540203047) (lf 17047486627) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466539) (lf 123158188621868) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1130512368188047382) (lf 1663131) (lf 1663131))) (node (node (lf 25839664226311) (lf 3227973) (lf 8560172038198548529174) (lf 25839664226311)) (node (lf 8560081976655523119240) (lf 139650862809104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023060679) (lf 139650863104052) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 972878684984377400) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801187861) (lf 139648916652048) (lf 9076626843361478115376) (lf 46732801187861)) (node (lf 131403384938639) (lf 1144024266984456220) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663175) (lf 1135023667752370248) (lf 1663175) (lf 1663175)) (node (lf 7449960495) (lf 6493884492663606050824) (lf 7449960495) (lf 7449960495))) (node (node (lf 14832345229) (lf 900815587818102830) (lf 9076870070726705397868) (lf 14832345229)) (node (lf 1098979476296204436) (lf 6420241649148895789096) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426915254343) (lf 1130504670935449612) (lf 65426915254343) (lf 65426915254343)) (node (lf 974937) (lf 6124985642184786214924) (lf 974937) (lf 974937))))) (node (node (node (node (lf 1335435) (lf 2056435) (lf 7969822179145682452492) (lf 1335435)) (node (lf 15100780689) (lf 900819991971561526) (lf 15100780689) (lf 15100780689)) (node (lf 135802102669479) (lf 1008906383363850280) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 882790748645785614) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 756683911430455428) (lf 3195173) (lf 6789149498030877360148) (lf 756683911430455428)) (node (lf 26940786663461) (lf 6420223621556246741008) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325175) (lf 139653010522156) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 1071946881670430756) (lf 17114603743) (lf 17114603743))) (node (node (lf 1187857) (lf 3424599) (lf 8560081973902582349860) (lf 1187857)) (node (lf 59926672416781) (lf 6641539521041959993372) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 963875885588070454) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 1071964473856475204) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836371475) (lf 783715955963707422) (lf 8560181064089500958776) (lf 47830836371475)) (node (lf 106114751783085) (lf 7527046288075924013086) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758963857) (lf 139654889914454) (lf 13758963857) (lf 13758963857)) (node (lf 7986913395) (lf 6493992579054663139336) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 8707908114877520871436) (lf 9463472261)) (node (lf 1351717) (lf 15033958563) (lf 1351717) (lf 1351717)) (node (lf 31339772813353) (lf 1135023665604886568) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 1130500273425743892) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 42332338626571) (lf 3506477) (lf 8560181044298291658772) (lf 42332338626571)) (node (lf 31339370061833) (lf 1144008873016131600) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728707) (lf 138551351427118) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581))) (node (node (lf 1187983) (lf 3408249) (lf 8707836070477622345764) (lf 1187983)) (node (lf 130303739076749) (lf 1135001674566696988) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 1144031965310795830) (lf 15638143177) (lf 15638143177)) (node (lf 128108541542568) (lf 1044953871208480856) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5972877333) (lf 819747494782369827) (lf 9002902928456405270596) (lf 5972877333)) (node (lf 12282405043) (lf 1008906382692761630) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 828747552714588168) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 9076590792574226530312) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1543626759) (lf 3178765) (lf 8560081961807954444302) (lf 1543626759)) (node (lf 125906229502117) (lf 139651667558467) (lf 125906229502117) (lf 125906229502117)) (node (lf 105565532881064) (lf 7527082324569524437036) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810643) (lf 738675561106538518) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049477) (lf 3408183) (lf 7305703369191469744150) (lf 95118293049477)) (node (lf 101716705222821) (lf 864791193677381648) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 1144031964773924910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1062946279485440048) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 107215269789712) (lf 8560262118987189125158) (lf 12013723795)) (node (lf 91277957943850287122169870) (lf 1144014371379658780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601103884) (lf 139652205379668) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307900154029) (lf 1071986464089030764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 221203) (lf 918828892922937388) (lf 9076861042636729712710) (lf 221203)) (node (lf 134702591025331) (lf 7896125284738862252062) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 1107970729612066824) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805189939383) (lf 9002902895471056437256) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 9076770939857856561166) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 17047715907) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 1130531059885998102) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961448974183116652550) (lf 3211591) (lf 8560181045397803286550) (lf 9961448974183116652550)) (node (lf 1400875) (lf 1008916277358034960) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1144024268595068980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 7969885249331675054128) (lf 117110136348821)) (node (lf 8781505959783715651726) (lf 1144026466007744540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1958087) (lf 138553499123784) (lf 1958087) (lf 1958087)) (node (lf 17114718439) (lf 6789041405042750504968) (lf 17114718439) (lf 17114718439))) (node (node (lf 10551960965571011592206) (lf 123156979630115) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 65424767508503) (lf 7822194198753371848744) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1130512367516958732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986683961) (lf 7969660049559096819724) (lf 7986683961) (lf 7986683961)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7852597305) (lf 7305649320498383061004) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 138550142591022) (lf 12819095703) (lf 12819095703)) (node (lf 93694038668630720082395158) (lf 7379481348182792060968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 1062934733606715404) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 1140924421) (lf 3440925) (lf 6124994653782087483412) (lf 1140924421)) (node (lf 127005875314855) (lf 1134992877668237328) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130538756467507222) (lf 15101304989) (lf 15101304989))) (node (node (lf 96216999387271) (lf 3457353) (lf 9003074039953478221846) (lf 96216999387271)) (node (lf 11745468587) (lf 1135019265947697168) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 1008922876843819060) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1098979472403497016) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957683957892) (lf 105563585798172) (lf 8707836077074692112432) (lf 7822230220957683957892)) (node (lf 26941189365777) (lf 1144031963565965340) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040681615) (lf 1135024767532449868) (lf 16040681615) (lf 16040681615)) (node (lf 909421) (lf 6789068426640514777096) (lf 909421) (lf 909421)))) (node (node (node (lf 1089541) (lf 139105000063196) (lf 9076626823570268815372) (lf 1089541)) (node (lf 123158188507292) (lf 123158390030390) (lf 123158188507292) (lf 123158188507292)) (node (lf 105015642742935) (lf 139650863005736) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1044920335231418382) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900812294115631236) (lf 3211559) (lf 8560081965106489327636) (lf 900812294115631236)) (node (lf 26940786663433) (lf 1134999474738102288) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575609) (lf 7379517380278345973806) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 1130500274633703462) (lf 2089183) (lf 2089183))) (node (node (lf 10035244958226898321416) (lf 3195235) (lf 7305739405685070168100) (lf 10035244958226898321416)) (node (lf 90673421238059478307651596) (lf 1134993977985187868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 1008916279908171830) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 1130538759554515012) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532423) (lf 900806791724818462) (lf 8707836081472738623544) (lf 118208171532423)) (node (lf 106114751766697) (lf 7895990176750040891422) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 698136016694919176) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 7231799294908138962958) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 17047224387) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 466999) (lf 138553498861608) (lf 466999) (lf 466999)) (node (lf 123159866671304) (lf 891797948303196180) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 24740957921293) (lf 3506479) (lf 8781695095570539806740) (lf 24740957921293)) (node (lf 89464347826477860678565896) (lf 7895990169053459496976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 97926090784102505085681668) (lf 1008916279371300910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351))) (node (node (lf 1187981) (lf 3416479) (lf 6789194543922755797030) (lf 1187981)) (node (lf 1062946280693858444) (lf 1008901984511967260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679563) (lf 954873085050912840) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 1130537661385048152) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972860937) (lf 123156576927779) (lf 9076770969544670511172) (lf 5972860937)) (node (lf 8929043885775664726162) (lf 954868684722700318) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 1130512367248523272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 8707691939896383438856) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 8707691943194918322190) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 138552693776468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516139) (lf 7896026213243641315372) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1130500273559961622) (lf 1827019) (lf 1827019))) (node (node (lf 7526974222789667537028) (lf 3391803) (lf 7969822184643240591382) (lf 7526974222789667537028)) (node (lf 128104447385737) (lf 1144014370574352400) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504451858498) (lf 1008906384169156660) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 1130537658700693552) (lf 7315693637) (lf 7315693637))) (node (node (lf 3556941843) (lf 918841536031588368) (lf 9076861025044543668262) (lf 3556941843)) (node (lf 105015240155303) (lf 123158188490780) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832738501) (lf 17047486656) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930598604) (lf 1108015261108060268) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1286173) (lf 138550009159724) (lf 9003074076237361938520) (lf 1286173)) (node (lf 134702591025317) (lf 1144030864188538910) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 1130484879725854732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050110474928310) (lf 9076770936559321677832) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1335429) (lf 729145) (lf 6789194529629104635916) (lf 1335429)) (node (lf 10671595665) (lf 123157383241780) (lf 10671595665) (lf 10671595665)) (node (lf 93696104730989123407757334) (lf 1144009974138388520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 1130484879860072462) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 4899282953) (lf 3359007) (lf 8559964871516177481748) (lf 4899282953)) (node (lf 127005338427527) (lf 6715326490739862650896) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228243487) (lf 1008922876306948140) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 828752501791981604) (lf 16980353229) (lf 16980353229))) (node (node (lf 96217938911371) (lf 3539277) (lf 7969741127546529169444) (lf 96217938911371)) (node (lf 15772016811) (lf 1144030863249014800) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 1144031965176578100) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751))) (node (node (lf 3691175955) (lf 123156242333724) (lf 9076861030542101807152) (lf 3691175955)) (node (lf 3288719377) (lf 6346436652957855711262) (lf 3288719377) (lf 3288719377)) (node (lf 1679561) (lf 139654889832524) (lf 1679561) (lf 1679561)) (node (lf 909361) (lf 6493929528659879837704) (lf 909361) (lf 909361)))) (node (node (node (lf 4630585349) (lf 1148555360443678942) (lf 7969885229540465754124) (lf 4630585349)) (node (lf 303139) (lf 109964048269379) (lf 303139) (lf 303139)) (node (lf 7010591510958326464662) (lf 1135017068535021608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1130534357884059662) (lf 5973401673) (lf 5973401673))) (node (node (lf 11476770955) (lf 3375401) (lf 8707691946493453205524) (lf 11476770955)) (node (lf 57727112241161) (lf 6715389541134645952528) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 1135007173332877358) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 1130511269750145062) (lf 15101305049) (lf 15101305049))) (node (node (lf 79724190736521) (lf 3244399) (lf 8781478931584518651940) (lf 79724190736521)) (node (lf 130304007577771) (lf 1008898685977034780) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1135019268497834038) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841))) (node (node (lf 963857191810515078) (lf 123158389833758) (lf 8707908139066776682552) (lf 963857191810515078)) (node (lf 797232803100295312) (lf 7896017198347805163550) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430150867) (lf 698140414741495816) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 8707610875103090622472) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 6789140487533087719438) (lf 13221798021)) (node (lf 99517413531813) (lf 139651399835720) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288719541) (lf 864786797509853228) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 1044920335634071572) (lf 1007709) (lf 1007709))) (node (node (lf 80999653353768227677749252) (lf 3375413) (lf 6789140491931134230550) (lf 80999653353768227677749252)) (node (lf 128104447402149) (lf 864790094165737488) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 1008918478394589230) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1130511270421233712) (lf 1990891) (lf 1990891))) (node (node (lf 11879456905) (lf 878294295977984016) (lf 9002803832771928522790) (lf 11879456905)) (node (lf 61026184060943) (lf 7379508363183486566428) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 139651400073288) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1130533264412213352) (lf 16040943819) (lf 16040943819))) (node (node (lf 1261056277933637652) (lf 138549740724264) (lf 8560262136579375169606) (lf 1261056277933637652)) (node (lf 64325255864341) (lf 139650862923806) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 1130531058946473992) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986667575) (lf 7969876220142187741192) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13355786375) (lf 3440913) (lf 8560172033800502018062) (lf 13355786375)) (node (lf 25841275035655) (lf 16913268803) (lf 25841275035655) (lf 25841275035655)) (node (lf 1564843) (lf 900825490133680172) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 882790749182656534) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 9076626829067826954262) (lf 7527046286980976582788)) (node (lf 128105521160329) (lf 963875883037933584) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504384708614) (lf 954868686199095348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1130511270958104632) (lf 6778560549) (lf 6778560549))) (node (node (lf 5704491029) (lf 123158389719056) (lf 8560118009296671146032) (lf 5704491029)) (node (lf 131403384971431) (lf 7822320292945868685340) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 1144026468960534600) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1108016360619688046) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478164998020038606860) (lf 105564793757742) (lf 8781713156148537688168) (lf 10478164998020038606860)) (node (lf 1098979476296319140) (lf 138553498779678) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 792718755963994124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913369) (lf 7969633027961332547596) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1335431) (lf 1007723) (lf 8707655913298387664908) (lf 1335431)) (node (lf 15100797073) (lf 139650057658420) (lf 15100797073) (lf 15100797073)) (node (lf 105015777091751) (lf 1135006073418580008) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 792718756098211854) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 92918464454789) (lf 3490079) (lf 8560027921910960783380) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 1134993977179881488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114341567) (lf 1135024765384966188) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 972867689868099620) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745222791) (lf 3539285) (lf 7231916400593078714404) (lf 11745222791)) (node (lf 33538393350181) (lf 138553498664976) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101532526851584983048) (lf 900825490804768822) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 6912794663) (lf 1130531062973005892) (lf 6912794663) (lf 6912794663))) (node (node (lf 5838725143) (lf 138548934631452) (lf 8707746009480191049784) (lf 5838725143)) (node (lf 3288670225) (lf 1144006674932367390) (lf 3288670225) (lf 3288670225)) (node (lf 1646737) (lf 139653010849876) (lf 1646737) (lf 1646737)) (node (lf 860209) (lf 8559964864919107715080) (lf 860209) (lf 860209)))) (node (node (node (lf 2483200005) (lf 9408965512754617893054) (lf 8707836057283482812428) (lf 2483200005)) (node (lf 1368227) (lf 116561118781524) (lf 1368227) (lf 1368227)) (node (lf 9076653869361651826838) (lf 1144026466813050920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729161) (lf 747682760227078164) (lf 729161) (lf 729161))) (node (node (lf 1155085) (lf 3391789) (lf 8560172037099036901396) (lf 1155085)) (node (lf 31338833158153) (lf 7895981161854204739600) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 954868685796442158) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 1130522264866586662) (lf 843843) (lf 843843))) (node (node (lf 9731956873) (lf 3252619) (lf 8560181053094384680996) (lf 9731956873)) (node (lf 97318390243469) (lf 7379472334386467536924) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 1144030865799151670) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 1130534361642156102) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7896026205551422750854) (lf 878296496611885096) (lf 7969885260326791331908) (lf 7896026205551422750854)) (node (lf 1466419) (lf 864791194616905758) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 7969786148149640167432) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 7231916388498450808846) (lf 1543577607)) (node (lf 125906229469349) (lf 123158993141827) (lf 125906229469349) (lf 125906229469349)) (node (lf 105565532897460) (lf 1135002775152082988) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 1130534358286712852) (lf 680011) (lf 680011))) (node (node (lf 95117487743109) (lf 3506485) (lf 7305658333195195957270) (lf 95117487743109)) (node (lf 101716168335497) (lf 1008905282241593360) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 1135023666007539758) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 1130522265537675312) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 810737552788455440) (lf 8707691956389057855526) (lf 10134659219)) (node (lf 91276186993368266130636814) (lf 1144013271868014620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124496039062568972) (lf 139651668508748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13429720636300764741676) (lf 1130537662458789992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269787) (lf 878297596391964716) (lf 8707908146763358076998) (lf 1269787)) (node (lf 93091568025198314593222676) (lf 1008916278297559070) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 1130534357481406472) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310323415) (lf 7969885227341442498568) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11208417415) (lf 3358995) (lf 8707836058382994440206) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 17047486531) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1466523) (lf 138551351410732) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 972862741730230294) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 25840603766799) (lf 3293509) (lf 8707745990788493377558) (lf 25840603766799)) (node (lf 8560118005452542083208) (lf 7527172381168909221904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909063) (lf 7527172400960118521908) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 972878682836893752) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 139647640952848) (lf 7305793455477668479024) (lf 99516339626131)) (node (lf 7010555477762724118670) (lf 7822338307344378200092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958091) (lf 1144030867007111240) (lf 1958091) (lf 1958091)) (node (lf 1648378493627318318) (lf 6789032397843495747592) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 990878240020267148) (lf 900827139535339566) (lf 9076897092324469669996) (lf 990878240020267148)) (node (lf 1499191) (lf 6641602578033813061672) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 882790748511567884) (lf 48934106488855) (lf 48934106488855)) (node (lf 974905) (lf 6493920523659648335884) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1597579) (lf 2056427) (lf 8560117989505461846028) (lf 1597579)) (node (lf 15101075613) (lf 900827140072210486) (lf 15101075613) (lf 15101075613)) (node (lf 135802102669463) (lf 1135007172930224168) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 891797947900542990) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 900799099506311300) (lf 3227941) (lf 8560036929110215540756) (lf 900799099506311300)) (node (lf 31338833174565) (lf 7379454313390888255504) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819226783) (lf 139654889570348) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1098968479434702884) (lf 15101321375) (lf 15101321375))) (node (node (lf 9346855575561) (lf 3539287) (lf 8707655926492527198244) (lf 9346855575561)) (node (lf 59926403915789) (lf 6715326497336932417564) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 123158188703798) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 1130534361507938372) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 8707755016679445807160) (lf 47832447049751)) (node (lf 97318524526737) (lf 7895981169550786134046) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101173905) (lf 17047716064) (lf 15101173905) (lf 15101173905)) (node (lf 16577896691) (lf 6789140484234552836104) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9076861010750892507148) (lf 10000343173)) (node (lf 29140078370853) (lf 15033958467) (lf 29140078370853) (lf 29140078370853)) (node (lf 3825655861) (lf 1144030864859627560) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493385) (lf 828747553519894548) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 24740957888523) (lf 3359023) (lf 8560262109091584475156) (lf 24740957888523)) (node (lf 57728186064937) (lf 864786795630805008) (lf 57728186064937) (lf 57728186064937)) (node (lf 1613893) (lf 139650863054894) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1130533259983028262) (lf 1925349) (lf 1925349))) (node (node (lf 11879456911) (lf 3424633) (lf 8781623046772594769956) (lf 11879456911)) (node (lf 792728653582860428) (lf 1144008873821437980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564270217) (lf 138553498976310) (lf 14564270217) (lf 14564270217)) (node (lf 1049465172316979368) (lf 1130531064315183192) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825393673) (lf 105564391890984) (lf 9076689904751377694788) (lf 3825393673)) (node (lf 12148170899) (lf 1135007172259135518) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1130504670667014152) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 7231952413996934955016) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 8707655914397899292686) (lf 2617368583)) (node (lf 125906229436549) (lf 123159530725460) (lf 125906229436549) (lf 125906229436549)) (node (lf 516157) (lf 7822230229749414133804) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 747682760361295894) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093893) (lf 3424567) (lf 7969786155846221561878) (lf 112710479093893)) (node (lf 97318121808009) (lf 7379517363785671557136) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 138553498910766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1062946277337956400) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161207443) (lf 900799095143424016) (lf 8781623047872106397734) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 900825489059938332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 123159665180758) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590605) (lf 1130534364192292972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1286299) (lf 918841537910636588) (lf 8707908156658962727000) (lf 1286299)) (node (lf 99517816152213) (lf 1008918477320847390) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 1130538755527983112) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050111280365782) (lf 8560262102494514708488) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1122313) (lf 3473689) (lf 8707908115977032499214) (lf 1122313)) (node (lf 100617059377319) (lf 6641530507245635469328) (lf 100617059377319) (lf 100617059377319)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 1062934734277804054) (lf 6241755165) (lf 6241755165))) (node (node (lf 9961448981879765196810) (lf 3227975) (lf 8560262110191096102934) (lf 9961448981879765196810)) (node (lf 3154485291) (lf 1135017066924408848) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 7822338320538517733428) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1062950677531951160) (lf 16443547845) (lf 16443547845))) (node (node (lf 810733704834072708) (lf 783715955829489692) (lf 8560181059691454447664) (lf 810733704834072708)) (node (lf 8781505959783715618958) (lf 1008922875233206300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1630351) (lf 139653010751560) (lf 1630351) (lf 1630351)) (node (lf 16040911023) (lf 7969633025762309292040) (lf 16040911023) (lf 16040911023))) (node (node (lf 10551960982613777399830) (lf 123156980588590) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 30239992635415) (lf 1008900885805629480) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 972862741059141644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958569) (lf 8707529812508821061644) (lf 958569) (lf 958569)))))) (node (node (node (node (node (lf 1106053) (lf 7852466233) (lf 7969732107153134878732) (lf 1106053)) (node (lf 14966579351) (lf 139649655005230) (lf 14966579351) (lf 14966579351)) (node (lf 93696104730989123407855654) (lf 7822203205952626606120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 1071941932861472780) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 2751602697) (lf 3473693) (lf 6493929535256949604372) (lf 2751602697)) (node (lf 127004935774343) (lf 1144000076922978320) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564735) (lf 1008918478260371500) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 747687708499165220) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938927759) (lf 3391821) (lf 9076861016248450646038) (lf 96217938927759)) (node (lf 11611234443) (lf 1144026465202438160) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 1135023666410192948) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1130537659237564472) (lf 7986815079) (lf 7986815079))) (node (node (lf 954862087519248516) (lf 900827138327379996) (lf 8781623053369664536624) (lf 954862087519248516)) (node (lf 3288719405) (lf 138553498763292) (lf 3288719405) (lf 3288719405)) (node (lf 14966907023) (lf 1144031966787190860) (lf 14966907023) (lf 14966907023)) (node (lf 7449976881) (lf 7969660047360073564168) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 872488965) (lf 1139548161054703836) (lf 7305793435686459179020) (lf 872488965)) (node (lf 1008911880251736208) (lf 139650191876150) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 135802505322663) (lf 7527172394363048755240) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1130531059349127182) (lf 1777753) (lf 1777753))) (node (node (lf 1006739467) (lf 3227943) (lf 7231952420594004721684) (lf 1006739467)) (node (lf 57727649128487) (lf 1144006673992843280) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575601) (lf 7527091332868290822190) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 828753601303609382) (lf 1826975) (lf 1826975))) (node (node (lf 1225005488064806924) (lf 3309923) (lf 7969822192339821985828) (lf 1225005488064806924)) (node (lf 90673421238059478307602444) (lf 1144001177239928860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 1135017069474545718) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 972886381565771846) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 900809546275553310) (lf 8781623057767711047736) (lf 118209782210711)) (node (lf 97318390276241) (lf 1008901984646184990) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704933395) (lf 1130481580922486792) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056519836713138) (lf 7305658325498614562824) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 7305586271203111387150) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 918844280247222307) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3825639465) (lf 139653010489384) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 1130512368053829652) (lf 778333) (lf 778333))) (node (node (lf 42333143965709) (lf 3244337) (lf 9003056024455457079316) (lf 42333143965709)) (node (lf 97318121824421) (lf 1008901983706660880) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 1135017068937674798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 828759098861748272) (lf 1990887) (lf 1990887))) (node (node (lf 11879456909) (lf 3383707) (lf 7231916401692590342182) (lf 11879456909)) (node (lf 1433647) (lf 1135002774078341148) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 963880284305670216) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1108004265991782488) (lf 16040960235) (lf 16040960235))) (node (node (lf 5973155861) (lf 123156577935400) (lf 8707908145663846449220) (lf 5973155861)) (node (lf 1482805) (lf 963875883977457694) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 972862740790706184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298262528114529304756) (lf 9002839845076273135624) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 9002839848374808018958) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 123159664312387) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 417835) (lf 1008906383632285740) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 828747553654112278) (lf 2056415) (lf 2056415))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 8560117995003019984918) (lf 7527046280383705464964)) (node (lf 101716705222793) (lf 900825488254631952) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027664485213765386246) (lf 1135007173735530548) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 1107982275759226928) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465171) (lf 954870333050617872) (lf 7231952435987167510576) (lf 29139004465171)) (node (lf 97318524477583) (lf 138551351279644) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 17047716032) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598572) (lf 1108015258960576620) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478020865789331144716) (lf 139649520787500) (lf 9076861052532334362712) (lf 10478020865789331144716)) (node (lf 134702591025301) (lf 1008923974879068190) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 698140415009931276) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372058511608756486326) (lf 8707908112678497615880) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1597573) (lf 7047159865) (lf 7305703363693911605260) (lf 1597573)) (node (lf 12953313437) (lf 123157382455348) (lf 12953313437) (lf 12953313437)) (node (lf 101717107957927) (lf 864790095776350248) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 698140415144149006) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 79791760605864921497911300) (lf 3408159) (lf 8707538824106122330132) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 864777999537651728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 1135023665873322028) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 882795697320525860) (lf 14832738461) (lf 14832738461))) (node (node (lf 10671480971) (lf 3375445) (lf 8560036937906308562980) (lf 10671480971)) (node (lf 8633859947400709554314) (lf 1008923973939544080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 138553498959924) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 972885282054144068) (lf 7449927719) (lf 7449927719))) (node (node (lf 5838659603) (lf 123155771842588) (lf 7305793459875714990136) (lf 5838659603)) (node (lf 26941055115281) (lf 7379454321087469649950) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843405) (lf 1008923978502946900) (lf 1843405) (lf 1843405)) (node (lf 893033) (lf 6789077433839769534472) (lf 893033) (lf 893033)))) (node (node (node (lf 1409392645) (lf 1148555360443678910) (lf 8560181039900245147660) (lf 1409392645)) (node (lf 319523) (lf 109964250579016) (lf 319523) (lf 319523)) (node (lf 9076653869361651925158) (lf 1144024267789762600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729175) (lf 1130537656418992142) (lf 729175) (lf 729175))) (node (node (lf 11476787339) (lf 3424553) (lf 9002839851673342902292) (lf 11476787339)) (node (lf 31339370061861) (lf 864785696119160848) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 1144014372587618350) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 891803996086911014) (lf 1843421) (lf 1843421))) (node (node (lf 9731956877) (lf 3457393) (lf 7969876235535350530084) (lf 9731956877)) (node (lf 95119232770189) (lf 1144006674798149660) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1144026467752575030) (lf 14564270277) (lf 14564270277)) (node (lf 860233) (lf 1062958374113345606) (lf 860233) (lf 860233))) (node (node (lf 963870386419851410) (lf 138549405138974) (lf 8781695115361749106744) (lf 963870386419851410)) (node (lf 864788446912544912) (lf 1008905283181117470) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309199059) (lf 1130485978969063432) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 6789194527430081380360) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 6494001589552452780046) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 139651399090243) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107974313) (lf 7822203208151649861676) (lf 101717107974313) (lf 101717107974313)) (node (lf 778323) (lf 1130531059751780372) (lf 778323) (lf 778323))) (node (node (lf 81000833945388945089052676) (lf 3391797) (lf 7969732112650693017622) (lf 81000833945388945089052676)) (node (lf 101716705222823) (lf 7379508356586416799760) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907571875973) (lf 1135019267960963118) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 891809493645049904) (lf 1925315) (lf 1925315))) (node (node (lf 1450129) (lf 774708755769425936) (lf 9076590809066900946982) (lf 1450129)) (node (lf 25841409253391) (lf 7822230220953321111580) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 963882483328925772) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1071984265065775208) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832359645192) (lf 138551552704552) (lf 8707836089169320017990) (lf 10330573028832359645192)) (node (lf 64324987297813) (lf 7527172388865490616350) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 1062934733338279944) (lf 119311307530389) (lf 119311307530389)) (node (lf 13798700558169410289718) (lf 8560172030501967134728) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134610055) (lf 3457297) (lf 7969885230639977381902) (lf 10134610055)) (node (lf 56628003282983) (lf 16913268931) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564827) (lf 918839888643194924) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1130511268676403222) (lf 1728667) (lf 1728667))) (node (node (lf 1171471) (lf 3178821) (lf 7305793441184017317910) (lf 1171471)) (node (lf 6789194545579406164104) (lf 123158188392464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430052551) (lf 123158188687412) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 891813891691561016) (lf 15906709733) (lf 15906709733))) (node (node (lf 5704687637) (lf 138549405024272) (lf 8707691961886615994416) (lf 5704687637)) (node (lf 131403384971407) (lf 1008916278163341340) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 7896161336625625464904) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 1130538762373087342) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 85837127663780156267462668) (lf 900815587817930787) (lf 9003074085033454960744) (lf 85837127663780156267462668)) (node (lf 1098979476296319124) (lf 139653010407454) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834291348) (lf 792710508485935116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913337) (lf 8559928838321111941132) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1597575) (lf 2072827) (lf 9002803818478277361676) (lf 1597575)) (node (lf 15101075615) (lf 105565331415094) (lf 15101075615) (lf 15101075615)) (node (lf 105015777091735) (lf 1144013272673321000) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 828747553117241358) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 110512261111941) (lf 3522847) (lf 9002749779680795328532) (lf 110512261111941)) (node (lf 8486322024707295297670) (lf 1144001176434622480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 1144031964639707180) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1044925283906158628) (lf 15101321431) (lf 15101321431))) (node (node (lf 11745353871) (lf 3359063) (lf 7305703376888051138596) (lf 11745353871)) (node (lf 26941055082509) (lf 139653010292752) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098123534344) (lf 918839889314283574) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040927463) (lf 1062957274601717828) (lf 16040927463) (lf 16040927463))) (node (node (lf 5838921751) (lf 139648446259228) (lf 9002893914660080746552) (lf 5838921751)) (node (lf 11215841098488869093392) (lf 6715389548831227346974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843345) (lf 138553499238486) (lf 1843345) (lf 1843345)) (node (lf 1657385143260479536) (lf 8707538817509052563464) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 9002983962463372509196) (lf 4630683653)) (node (lf 1400995) (lf 117660630409302) (lf 1400995) (lf 1400995)) (node (lf 9076653868811560468630) (lf 7896161319033439420456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 792718756500865044) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 15944059559947) (lf 3440941) (lf 9002893894868871446548) (lf 15944059559947)) (node (lf 57728185999397) (lf 1008900884195016720) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 963875885051199534) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 1044926383417786406) (lf 843811) (lf 843811))) (node (node (lf 9731956873) (lf 3309943) (lf 8707755005684329529380) (lf 9731956873)) (node (lf 130304007577765) (lf 7527046286976412385308) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 1008923976489680950) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 1130537660177088582) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675913) (lf 783718697226534947) (lf 8560181070686570725444) (lf 1543675913)) (node (lf 3691421747) (lf 7379517371482252951582) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 792718755695558664) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 8560081958509419560968) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 7305703364793423233038) (lf 2617319431)) (node (lf 125905424130181) (lf 123158994116684) (lf 125905424130181) (lf 125905424130181)) (node (lf 101717040857256) (lf 1144009974406823980) (lf 101717040857256) (lf 101717040857256)) (node (lf 1007699) (lf 1130537656821645332) (lf 1007699) (lf 1007699))) (node (node (lf 95118293082253) (lf 3522869) (lf 7969741119849947774998) (lf 95118293082253)) (node (lf 128105521160359) (lf 1135006071807967248) (lf 128105521160359) (lf 128105521160359)) (node (lf 7822338331541218279556) (lf 1008923975952810030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1044931880975925296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013707411) (lf 105564056190992) (lf 7969876236634862157862) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 7896026204447548293148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153036) (lf 123159530963028) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639757) (lf 1108013062084804712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 237595) (lf 105564660326444) (lf 9076843028238220197958) (lf 237595)) (node (lf 101716973740197) (lf 1135017067863932958) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 1098963530357309448) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13355901063) (lf 3375385) (lf 8781623034677966864398) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 17047486659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2056371) (lf 139650863038508) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1130522263792844822) (lf 1810525) (lf 1810525))) (node (node (lf 81604190059559036492267526) (lf 3342661) (lf 9076680872263355498518) (lf 81604190059559036492267526)) (node (lf 8560118009301034123400) (lf 7822320286348798918672) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430036103) (lf 7822320306140008218676) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 1130522266074546232) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 756694358065217564) (lf 7969876242132420296752) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 1008918477186629660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663119) (lf 1135024767264014408) (lf 1663119) (lf 1663119)) (node (lf 17114718443) (lf 7969624018563054534664) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302559) (lf 918841538044854318) (lf 1302559) (lf 1302559)) (node (lf 31339772698647) (lf 7379472340983537303592) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1130511268005314572) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 6789068428839538032652) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1335443) (lf 139104664527069) (lf 8707691942095406694412) (lf 1335443)) (node (lf 15101075601) (lf 963877534855512118) (lf 15101075601) (lf 15101075601)) (node (lf 100617327796375) (lf 1144014372184965160) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1130512367651176462) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7379454313395251101828) (lf 3309861) (lf 6789194534027151147028) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325167) (lf 1008905284254859310) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 1107975678689460260) (lf 1827031) (lf 1827031))) (node (node (lf 26939175854093) (lf 3318163) (lf 9002803831672416895012) (lf 26939175854093)) (node (lf 90671650296583557193433100) (lf 864778000342958108) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 138551351492662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1098986071620747332) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 8781541992974418231352) (lf 100615985488019)) (node (lf 106114751783081) (lf 1008900885134540830) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141137) (lf 107762542403652) (lf 15101141137) (lf 15101141137)) (node (lf 16443662547) (lf 8560027915313891016712) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 8559955861018387841038) (lf 11074084997)) (node (lf 55528894308389) (lf 15033983168) (lf 55528894308389) (lf 55528894308389)) (node (lf 3825655861) (lf 1008923975550156840) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638600) (lf 1130504671472320532) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 42333143932939) (lf 3408175) (lf 9002983966861419020308) (lf 42333143932939)) (node (lf 57727649128457) (lf 7379481334988652527632) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412161093) (lf 7527172397661583638574) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1071947981182058534) (lf 1990885) (lf 1990885))) (node (node (lf 9731940489) (lf 3449251) (lf 9076770951952484466724) (lf 9731940489)) (node (lf 1062946280693907620) (lf 864786796436111388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15638012041) (lf 139653010604086) (lf 15638012041) (lf 15638012041)) (node (lf 1049465172316979368) (lf 1062968269717995608) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5972877321) (lf 900812295390167080) (lf 8560262135479863541828) (lf 5972877321)) (node (lf 16308936883) (lf 1144014371513876510) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 882790748243132424) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980628) (lf 7305739390291907379208) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 9002803819577788989454) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 123159530078275) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 499763) (lf 1008905284120641580) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130494776001740822) (lf 2056413) (lf 2056413))) (node (node (lf 112711552835717) (lf 3473719) (lf 8560081966206000955414) (lf 112711552835717)) (node (lf 128104984289445) (lf 7896026197850478526480) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 139653010538542) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1071953478740197424) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 900809545336029200) (lf 9076770953051996094502) (lf 7748434236364146507923)) (node (lf 97318524510375) (lf 918839887569453084) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480331) (lf 138552827969622) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590573) (lf 1099008061853302892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302683) (lf 123156846370860) (lf 9003056061838852423768) (lf 1302683)) (node (lf 134702322573477) (lf 1135019266887221278) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 698136016963354636) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280365750) (lf 8707836055084459556872) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1140924423) (lf 3490073) (lf 9003056021156922195982) (lf 1140924423)) (node (lf 96218610196615) (lf 864776900026007568) (lf 96218610196615) (lf 96218610196615)) (node (lf 1126004372394033306) (lf 1135017068803457068) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101305045) (lf 1071941933532561430) (lf 15101305045) (lf 15101305045))) (node (node (lf 9961448981879765196806) (lf 3293511) (lf 8707836062781040951318) (lf 9961448981879765196806)) (node (lf 3020251147) (lf 1144024266179149840) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964805) (lf 1008918478797242420) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813))) (node (node (lf 954848892909928580) (lf 878297595318222876) (lf 8707755012281399296048) (lf 954848892909928580)) (node (lf 8781505959233624260750) (lf 1135023664799580188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958031) (lf 139654889799752) (lf 1958031) (lf 1958031)) (node (lf 17114718383) (lf 8707502788712033533960) (lf 17114718383) (lf 17114718383))) (node (node (lf 10551960982613777399822) (lf 123156979802158) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 65424633258023) (lf 1144008874626744360) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511405016791359471638) (lf 1130522263121756172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958553) (lf 7969669056758351577100) (lf 958553) (lf 958553)))))))
set_option maxRecDepth 524288 in
private def p36824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115a9adc05909d14d6602c9330884f1e8423f44218842109c23f53578d664a72944c51f0e7924964a189250d7124de94487688f9f1c4425793070bf223fc3e7891f126d4d5611a8294a6a7178c1f387c4a6a323ec95752b38086050c0f880ad0656038a389c71325654d3e3a38768a69b106c14a534b895a00b426453498be20fd40d8533f896a4cfa9a3c71525394d16186847ea68700b4989533f80964cfa9a0c22f0e2a09e2935c71d24d54cfe29a84daa67b00a494e533b869209da99cc4af045e1c5413c84eb07ea17c43f1533791fe4c6c13b533591d62404957533383e2010c4195331895e1c442f984eaa65f0da4931532d85ce028a995c007002e1bf42ec84daa653001c00993278bb605fa992c32b08fd4c8e91688faa643177498fc3e703054c763f087e30e3e192a98dc91f11514c6647c88eea62f1b343c05315869609da989c4ad0dd216ec264531190b2188e475890109d1139e25784e68c4318843318622a61f1e7437e86d6a61b16f426444ef8c8a13bc32045378dfa176429b5201896a4802985c04303e24afa977c40325dd4c262548220a60f1c442fc84ea90af247c42b530580d2028221ac72500da13ea219c43308d610d2096c03b025a4b2a981c6f10e7d4c0602d80a700094a1e1169286a5df08bc97752ff807e01b405052fd836206bc005810901394bee117834904ee03dc97cc8a725ef24d443252f58c1613ea979c00b000e06aa978c00703594bbe385806104f14bb6176854101454bae34f84ef0c3548ae03c922aa46f127c91b52e98a621bcc39c41b38076026c00880e6835f06cc00981ae8f9308cc022825e8f8705540be476f8f921afc3e1476b8ede1af43b548b9926222e2973c7af1ab14b9617e835aa5c71c0413345d38ba619d2970c0ab01c54b7e3ce87c0a5bb1e7437e87c0a5b7125c21652d982aa06b296bc80b20e54b560648b76a5a70f840be48f9928223e42744247845a00c418e8246a5a305540c152cf82f60fba966c0ab02314b2e05580e6a593485c23f87a507891f963ce87c48fc31f8436387e4a58f08d414bc727052d156e248855a91bb24fc46e52c5903211fa183c33f068a0c1c07252c38fbe1f74215861ca583107430e52bf8156039295ec1e303ba039295dc5af0f4d4ae61ec817ca56f08dc1838022a56b375c3f68dc6a53b016494e52b387f209e2958c0150dad4abe38a84e9895e13a2956c4af00ca13aa955c3bb08fd4aa623c833ca54f08d439186d6a54b228c42852a382ae05f2942c06725094a8656b87af16154a7e047889b9136250c42948c7926a231a94ec4af09d24a6e04788f91282214294cc30506e9244e49f89128a6f12d429b804109b54a5e36b881b0f4619d294ac7170e754a4e2228d14927b001444c8941106d211e423893ca52312b426344e5895e1392947c94111f14a361168246a51701a404e479f90361e7a944c32d08fd1e7e3cf8674a50f0f24370803504914a1618280af02314a0e3dd8822906705540bf40ed8d52128441940e981d20024076528190321a843ec8830a4ff0764245819303f949f63db87b10dad209640c84950d3620c438f8683104a1d1c0c3464b8d3649ea2adc30507360dea2aac5550c96156a93dc819092a20ca93cc69503b206540fd92778bfa246c44852758d1a20920c3c817104620943ce86f70dad06060c0800b030d0296119803f0dfe0f9417082648147029400380a2a4e7012c26b483d800a20f441d487b927e21ea92fc6b10c16497a938c49f106949be37984d4a4db1bd4166873ca4d708d420c82d7052949a63708246a4cf08d493348a1896e2282933c2cf08320a52932c5dd0c81177e30484fa8ba317442ef8674a4c708d438e82d3052549862159248a4bf148c321525d896e149438d84faa4b70eec217525982aa06c241ac8191069494625a9250a4af12d4119804d004549562d68674a4a71b2435d925189ba163426d45798ae615e430886749c5b38b47158674a49f1c0402684d891eb247c47a524d840606ac00c8118a497250c44d52498f3a1f8a450c60b0a4613ea422c15500920fa40c14365908a2282059c1e301650d7e1b2835f08fd49162be9244a48f206441952458af60dea921c819052e1c8c3938834a4831c9c14a523f846a0a5a91ec155035548ee2be8ecea4731b343e0523790321a943bf8832a46b08d43948296a46723cc42fc93510bd235e3ce87be909b213446b52318d0648be40b8824a45b250c478522b8e520a5248bc947122d22d64a288b49237211c48d5229873e12aa913c8f5123e227a912c68d0ae147f6468893f110920be40c882e92571ae48fe892aa4471cc411e911aa4431cc40438fb6a43f1d1c3b3521d860a0dda90dc7190e71486637887c10d8e1ce23a1c6bb0fbd1d063a086bb0e8524be38f87de909321244975217846e08e423f5215860a0d02441c0ef109221bc0934871928a220a425c84b10e1484e126833c919f25144675211897212ec33a520f92c6257c011520d8c5216942e2520b87ae481a904c3bb240f0c1423f484f909e245c2fe520586b6119c204520385d20ec2900c6fd09b5248e44c88a39282228a41cc83912461ae2461c931118522f64a388bca3ff16b42f4488d928e223244ac921112947f64a089229113212c44451fb83ae03140f691f9824e47de441894510d5) (ReplayFast.packedGroup 6 0x8841d280e2a81344642fb9120a80f1a9c24c820aa80b0d2413b52fb8e2a0d2497d4005800a03eaa01c04128031bcc26c53ff86924cea9fec7190e7d4fee17593c4a7f30fdc9ef53f795ba067457c53f585b201ac04f53f38e324e4a987d30f2252442c1539112a7e31acc9484005a5ee0012991d32309d54fbe16c873ca7db178c90053eb80da4b0a9f4c6a904153a4e7488e930ce94f9e41b88eea7cb01741a4870b04ed4f8e39084faa7bf4abc9e8d31b26814f3e02f9370a75b4ce495753a38df213629c6c1c721214dc6957871506924ce29b4c353267703ec97c8276a673240499bc8ab04ed4c3e987911b0546443a987c2ab057a4422983c36925fb1c8c14952fba6e209ea969c72909f54b0e38d84faa573019499c49378dee24da0aed21102b9136e25a84da9077047c41d52838e4e4b0a14ac2cf052949a602e92faa49b01bc97e51fb890a47ea921c043279d131e25684c68bc31c7c2f049478e1a4cda3e7c0630f9d2516037924c928708d49214941896a4f7a49fc053275924c638b93a29253015c99d4927896a4c3a490c06526d1247e2579306921701949c6490782ae4ae2482c15725a523b61169268904b205c941464b904a192a0f5c1d703d507e60ec81f883ff07640ff424b845a092a122c22d04890926116824883db075c0f641ef83ae07ba0f3c1d703cd07a60eb81e8898712b426144c5895a1312265c4ad099508060ec820083fb07640fe41fb83b207ea13dc22f04f509d6117827489d712bc2754277845e09da276c4af09d923ae28593d0912f23b444b488b91da222a439c8ed10e521fe490887e908723ac421485991d62162420c91f108123fe48f88fe90cf247c43349039262242a474c931120922c649888b090df24c443748e7927e240a468c93f11a122be49f88ae907f251441f48e5928a241a0a9c94702a523664a388d88773250c1dc485d9286217241bc941106d1ae649486b89197249c35c446991d211a243ac8e708d120fe47284688773232c1dc415390ea054a002c83f000920de41b8004908321040024843908600129b0c05f26c14f86034937ea68301949a04435896e10d29acc50726b14b8e11992e2a577206c95d42478dce091a957c065255d49d640b9274a50f0adc9435273896a49ca937c4b524dd499e03a9266914301dc450526d8e3a49b20afc1e102bd1e9e40d87a6861f08dc187482d903220b2418c81910610a4e11a8292852308d414841f583ba07d2133c23304cd0996119826484c308cc13042638466098a147c235051d135e25a84d689bb12d426e4823902e208a410c817104113ee25b84fa878b08e41e245b7897616da12fc23304bd082e0ef820a904f205c41344d9896a136226ac4b509a9490603a92408c2b1a9430a53a58e4a4e92935c07524d54db6038936ca503126c94040ed903203b291ac0792469493e25a924ea7bf15a426c53dd80461b2414953db8b5a186a9ecc6190e4a4f5e20e9248a7ab0f8423f531f82aa4c7a986c50b26194f4e05380faa7a300dc98653cf83e205f400c80e2a79b14ac25b860908694f2e3a38764a78f01ac9e34429885208140d553658df24d92904c49724114f2603582d5269922ae47588aaa6f70aac9bd44c78066032426353c785a2052404d53c58292028a311c7090c454f0e38f87470dad490611a842b24814f0641e88faa77f19ac31253bd8b5a1a7c30f53bb846a106c3938290a773062c07c4295846a0a54149840f06bd4d3611a934c92232514488530d895a1b7c98653af895e4eba0aec79f0cea05742db45e1a62e1f722e9c5e10ba54ede117835304ed132625684c884f308bc13c537b845e1c2c9bd53b586d20a5a99bc22f26c20d4c99b53b3823a023a14bc075046a10ac14b53b18e1213a2000c001011d48ae11a922aa75f17d42755315845e4c52915c41924554eb6385933aa757048c04753538f3a1bf49a9534d8e4e4d329d4c7490ce94e9e199847e8c2b1dfc938460f8c2a183a97ac07725e9173e2e786748b0f161c33a53a5896e01dc30c84faa7470bac39e44db8096136c26c85e12743151433a493582924cb2430c94110c124b649a892ca73f00f4050533f8de64cfa9cec203035904d609a809ca7371a9490853998216028a99fc5db267d238e4a388e308d14e5e25483b2a72b1afc39c537386c611fa0a1c14326e54cee11782a526754e4e3ce87dca7234e049b0538f8dde4d3a9c6c3f726814e2e17680a2a71300f404e5387846a48aa9b8d2f901f517be01e809a8bd717ac32d85eea66b01949b8530180ca4cd4389486591fa24d443280f690771c54032822f095e029c1a493011086210441d88eb123e250c48088a910c613ac13d819d01ed4e1625a84daa70713a49c0c0fb25ee23f29a8c7190e75199633586650c3523c6478894300ca4d429bfc03b027e026a9bec03b027e02729bdc3f704f14de6335861aa6cb12d40239364a6ef183420e81aea6eb0f9c22d537389524acc0f8822108b6116424c83d987b211fa9b8d33126361c4e1178712a6df07c407252f58e3612dc29492f4a6db0d9c931536b8d921b2c0115369895e100c983934126374c6c47f5367896e1bbc023851f26cb15bc26c460f8c1e19d29b1c69f0ce94cd699a88aa8bbf12dc38c85290bbd4d8638684e8a6bf07c402180e48c47188c455535d87ce)) (q (ReplayFast.packedGroup 6 0x28a926d46323664cb48c6829905c20bb416a914323e24594370870b28f2226445193e52102185c29e8137249a5132a31d32d231a51ec8b282a30c2e518c2a0946528fa0144036806923b6441ca3588a911fe13b42f8947f8d62190aa3ed32d231a51ec8b282a30c2e518c2a0946528fa163c2cb940327121d048e590c910020b948fa91430de21bb439c94750e361c5c44c91db23e6228c0329314a8fb4cb48c6947b22ca0a8c30b94630a8251947b48f6528fa420402e9405115223fc32186450be21a7c27691db25ea15cc88385d703724322a3ed32d231a51ec8b282a30c2e518c2a094650afa15fc8ed91f300ca0d2c13b88a911fe13b42f88642a8f7185ca31854105b21c74a3d5465a8c6185c2a0870328ca459416c947ba60620048fa54658e2a1c3ca3291daa8f300c418b928ca8eb00dc1e48248a49b0194034932d231a0274012803f0076450c81e8317251a2264451928f26820fd4926946f8be213b2a35c06107ee09e2a29c14b0139513e37f8264a88f01ac05053638e2e1cfa9a4c6f504c5185e0a58616a63f16b49b1520980721bb4a3b83c9107723dc1b282488c2f479c996918d1076185c8ed920928a6450c98f8025008200f401d91cb219240f427f85bd062e49a298fc83b00d2513c8f3883b0c2e476ca29931f23e2450c03493490dda511a9a4d31f23e2450c904806928de51ac9a491cb02aa00e4864947711ee0d9412483c928ea026aa37d31f23e2450c1e3946ea8ef16f4264546fa41201a404d809d05b214e48b291cb007209249d08898a6934824034946f114a23ec04d82d922ca019438a9341269213aaa37c069245a51bca23d447239551be01c84c90b7216f40c190c8a8d701a4a23c53901394c7e8a1946b263e511aa35d32d231a0094020803d0076472c864903d0b7a515e18b945aa63f1414384920900d24cb48c6941f013a0b548b28065100647d498f853323954c7ea2b85b90b7a4c7c864545780721b84a2d84c911de228c1c38276a8a720ec8f3803f28a647c440791b305c2507aa29c03f10760b94a0f5209a65a463414c9209228600fca0f520985660a6c15791f122ca49ac8d94617907601a48f3932d231a514c0128041007e00f401d91cb2286432481e83450b7a0c5ca2b945b23e24b0c308861728ee0c5c3768f691eca49a49469209113e420447a8573023e132c33a8ab30a9a19fc2d0545b8566142c9345457a65a463427e852d24d20acc8f854539076149c945545183e2088a41dd45123b601b441d903d0076516aa28d10728a2420441d903d0076479ca2b946b22ca01ac9fa809f28a647c2a35c5f500b600ec996918d06921c54a3591f128de2404455940528ef0a64051546f8bea13ac27f946da3961bcc4a0546b8e2a1414153933909d5515e88385f52102016c996918d09fa14fc8f8870909d62404455945722ca0a9ca02545789fa441c2fa908100b614fc8f8870909d623ec916806b0a66472c47590c90bde514e16a9446a8a320ec81e803b00ce026c88391e7265a4634a2b82ed23e21e2c986c57f23e5219601d809c9077441c8f3883b21022194033946ca4d31bb494692270991482627f944c90cb479c883883b2102019c43284fd0a4e514c29f85ef23b6472c8f890c900c617d4019870926464c32432d1e7053213f4883932d231a51ac8b281c123660b84176914323e200c418b88ed28a2226241dd10723ce4cb48c680a7023e51bc27e883b03ee482443285ef053249a48b2946b85aa515a934d32d231a49a438a870b23b614b48f8486580b64cb48c6806d00d6476c8b285f50e2a0d2443284eaa41351ac8834a938e3a1bd49aa829304ca4824131483ba8de13f4996918d023e441c8f3852723b618842fa81c1152646cc0dd818b219251dc41d916500d60b542f75477807a00c4019914323960b841f194718e020992a37d32d231a047c077910723ce51c4a3791070c6a51ce57c8195152151c68f3947128e618bc57c5473a8e650c2a3ac2ed236551ce249862d15d951c688391e728df1884036946d813a00f4a35c1bb219151563808262a65b0524a2a91f10a7e4cb2a33c33504c54f060a880a7005e12bc9e093aea8ab515429e9466a8d30c4419a9143054223b2a33c149265951962bd91f2a65b028c99682eb2366518e40591f0a8c31a7c30d545fa4960922a2ec06d28b7149c04e5459901247c2a2bc1c12365515640491e6a8a7010404d5451a742149c8ed544f89fa0272a26c57d23b5512e3c491f2a89315a42d05447901e46caa22c70b055a09daa21c71500ca0d2c9d65425806e5092a20c3730e4648fa97ec37325f950fe24c84308baf175c2e7543d8b7250ee1e38180a75f018c9d752618e4e4982a1cc88b03d902b63a580aca703017c9b0834d270150de1dd83eaa6df1c9c14940ff861a1b5a07ec5450a964dba001c0ff000603f2a1ac5e309b950ce3628764a8631a9c105542f8e9e02b6056830ea85b062c41e52338dca029c019831b01a248cc948542b8e160a9c9ff54298e2e509e377873aa84b16f42625423893611faa10c19304f5507e034809aa83b1a0c413541b882206c29bdc06126f550661f385e4a82f19fc2f353a1a51e4aba0f9c0e703e64e82a0ac747124d504e24784aaa8231ba4264540fa81e2f4c0c98d22a81f065c0ca8bb6a81b09e498d84eaa817) (q (ReplayFast.packedGroup 6 0xc3a20ac0cd06d21c8c14c8291297203341b4872305320a4c003829105aa3fac7b48f65299247c416082b92366450c20a840f28c5532614c9295019953160df91e6884b03341b48723084a47c41698291298a4a52a63c1bd2365531606694b98d7a1e04a57c6a5297d1096066908105aa3faca5c84250f931424a604425819a0da439182d51fd6014c7b48f65276640f43e491430056023c08d94af220e01d4933923f2366109420f81c321924acc23f47c9819a0da439182d51fd63da47b282c7008a0a4c3e480752366530e0de9106a973033416a8feb2102014ca5c94c18af6476aa5fc49b106152f60ac85b6a973214494782d529723faaa5dc6cd0d7a1f12a5cc50927614ece0138053276548ae164922aa96f0b6c1f28264a96b01349c246078ae6180e30386030ce952ce2a69290a963010c0f893330f8616e41e3883b099152be16a8feb036e06fc0de90c923ce46cc0f886b1295b12a411554ab859246caa54c1c92365529e28d8940a8970f8c0be40cd819a512c8f854a58b72528e35886448c7f1ac431f48f991f22262a50c6f30a622502a4dc02b2539525e02593ec9283011c4a04587805a4a722c1c5830b0d4c563879314a8db0514071540b89fa5134a0591db290243240219369228651b4a0591db290243243768249251a0f1c921c311028a490aa26c2d51fd600940158029228643249b4c2e30dea47ce1f1826498331c3c49441318796526a066c0cd231a1e348f940fd85aa3fac04781c9037a070c8f3910721924bd499f91db0a06472a066c0cd23e60b547f5813101fa40f4a4b82e905a646cc8b2870f2942306484080a7023a4da260cd44d05aa3fac2838503183152868f9949705a6459438782e923660b7c8a182d51fd603f481e80270262033414a9081027a15f48ed88f911de07240e191e7219214ec358933f0b42472c2a6949f8dda4a4214ac70f004e047414a549d838646caa4dc6eb0491525ea4b8740a933140c274549789fa52648a182d51fd603f481e8027026203348f985310a4a472c8ed86ed0e1a525c47c889911de131c946549985aa3fac07e903d004e04c437a93b92926472ca4c87030e36476c3a0853b23ce23e447781c52626072486491f5236601241f38264a9331bd439d5497a3e61c3416a8feb01fa40f401380cd25395256298873ca92714c43a05325877610c2098c2d51fd6015c029916526da420207ec13101f94c362de926881fb051c16a8feb1ed23d9407e91b3290e479c0e290c90952010c0f8920307660884483849d264903f616a8feb1ed23d940de81c90386441c8f390c90d62010c0f8933301fa088c35385d6826303348f982d51fd60ba416991b322ca015c0de81c9038604c488391e72192420497a804323b64c344a3540b85aa3fac9868503008e472a098c0ab02620b547f581bd0386441c8648203008607c4a0554918386432260cc1c32396479c99f90c895270fdc60c429586a6023c0a1d2a504ed03368f982d51fd60a640668a9323e2524414a903d008a450c14f82b1056a050aa48c2992771523e14c8740a91b1bd439f4295952647c416a8feb052a463415282bb056245948d9914324d60124a45c617220d0a5654991f1000e0a6416a8feb052a459414f91430092432416a8feb290e52260e291e6a90f14ec3a0548591fe13a2a41c71b0a521cfaa40c2d51fd606dc0e2910725ea479a931c0a706a603ea14ac2d51fd64db49319081068e014c053811d2722476c38e82d51fd63da47b29481220e06f414a91b2a9030b547f5926b25ea46cc926c1c923cd2a4e003829905aa3fac15682c1057e0ae48b291b3231a450c0268049008a472c864903d0a1e2a4c8ed8059249a441c20c828f068e0d9c84080a7023a4e42926c2d5036e3faa549c2d51fd60b048d982ad22ca0a6491581b7220d03368f9924d207a2a4c06653b989fa1d02549c2d5011a3faa066c2d51fd6009c7b48f650102021c06691f1082e450c116829f05620ad48b2918d23661c749b6926b2102441c05381b7037e43248f3933f239612b414a807923b64d8447d88fd107a4bdc9dc441785320b547f58f691eca1bd4132826328fa441c251916505520a948d9918d0652105a251c0751525105ea3e91071ed23d941eb847f0946105c22c547d85aa3fac0de81b723660f8c86440cd85aa3fac043802705323da47b282ad05820afc15c9165236646348a1947d002601e403a807123b6441c84081b7014e4d8486488fb07c6217412f817d06220794066547d852a1aec132826307ae0ca41af847f082a0a3aa3dc7290525518e131932d865211fa926c29905aa3fac926914305720a7c15882b523e2050e8b2918d236649ac88382d51fd63da47b281b702864322986c2d51fd613f4281946ca49b0a6416a8feb265a46cc9269165055a0a94986532d85320b547f582bb05824c368c691f1066a4d22926c29905aa3fac7b48f650f9249348c647c9866a098c3e486bb0d7a0f5c14a835f00220a44187841508fd493615f91f10dea49ac132910707c6185e0db90c885ab0b5430b9463236649348f8813f25d94936996879523190b56a3d829928c646cc16a9165265a4634926910700c20bb48f8870b05c2450c81e8031062e23b444c88a3280a420413b834b261951ee30b946b8a7a5192926c6170a7a40f492694658296) (ReplayFast.packedGroup 6 0x4fae0cb8408a5fb041c1bd52898dfe0982939c87110f1493637c91f5867a47c61848764a3cf012c9d1425f8092097a8e5c27d06e947262288740a3671bd413050d583fe3e9e0938f9190de224a7c5d0d51f2201940318f8a9f2343547d380611f21435602a805700b243528c6c6ed28f1459637a803f04c5450e1579478a20f14b49f550c98de64a22840c6f10de6472281ec71504ed3fae95587c49ed351e4091929e9ecf518c23f4f6380e25102483c02b02464a7ca6749058e2a526a3e4c5c128210db62f883f52819033e08d929c819b03342bf80ce85ab1c04297894081fb01c497e40cf85aa3fac07e916506da033c14f87c90092450a20ac3c704910f7636687c4819f3d8c16a8feb2102014c06791cb005a0f740478851251e03f48b280cd0af6105241dc4c9287a09221eed08105aa3fac090918d07ba479c41d84a9295120ee84082d51fd6047481e836d0242463495981f10086046c7b48f65044220ec8d98907120a081423f490585aa3fac1ee91e7037e441a41dc2d51fd649341eed08105aa3fac08e903d06da04848c692b303e2010c08d8f63019e472c0168f691eca1ac4111822b092611fc0ab890502fe05f48fa85b9078e0f7437484c91076450a7b1c0cf2396033416a8feb0a06530220bc0a704ea03dc0cc883c819f0db407e916505aa3fac84080531ec63d9c02580cf207a1f2420b91e7267e176c8f890c9228600ac9b493ed011e13f42b49272a7db046c3589448a6d31b84015870b00a6214c428924b114623b4124893f288a09e41db8481069e0d448edc8e311660c92864c36d082e479c2ed80cf207a15a4a6647c986da03f48b282d51fd60a7c15482ad228646cc9b491f0882f516406794a12079033e1b6804b082e47c486493ed23ea033c40191e6819f105c8f8836d009643249f691f50dba03f48b282d51fd60ab4840811d014e009c02980cd0bb64e1426b87010a9a450c06788530f92023a067c2d51fd6009c42e924b019e09240f2943aa19303f48b282d51fd6105c8f882ad210213f49d98851251e43248f3851d08294326a2c8417a1020b547f5811d004e0db402580fd22ca4cfc8f394c923b61c54283929d053e105a1b6c2d51fd643241b6949ca89b00a42869476a67b01141314617879209121b6c2d51fd64324a44836d23e2185c8c682d51fd600a407e91652102014c99e811b023a40f425486b12892472c28786df289a148c8ed92af11f6240492588ab28d251141a383aea89b03342d0857b0a9a476c4789290a89314bca24533d86da47c407e91650e160b547f582ad298e4cf4a65540b8e0252d2999c4a90d62053c114461781fa459416a8feb055a00a48408053019a04849f288a910ae023c0db81c50a12441c8f391db0e4222821b6c2d51fd600a407e91652102014c066871706da450c14f948123b61c5430b918d024250144548857011e140c97491ca8c2f0b547f581c523ce128e1749486882b4abc8ed436d819a1bd4171929481fb0b547f5836d23e203f48d9926b220e185c1b691f101fa46cc9358415231a0b547f593b922860ac4251933323954ee60249368a667441c16a8feb267e5312251c36d23e203f48d982d7289a0b547f59081082a463409080530946227c42b93b9011d128e066836d23e203f48d9945723ea1baca2682d51fd6420420a918d0242014ca3c8249207a0f1ca05808f03e2214c0c0922d0b72132207ec2d51fd6530c16a8feb082a463415d84a3228600ac1b691f12102014c09080fd10a6492c09891f50392070c8f390c9267e17748e593330dda51e481e44a385aa3fac1b691f11ed23d94166947d09460124a48547d85aa530c7f554578de20b5c94a52438f420f1220fc6a510610db6a5582d51fd60334391836d2192107c1b8949c883f0b547f5836d29150dc603a841926a90db6a5580cd0e463da47b2924300ea0a4c9aa837106da107c23f5243a98e52ac16a8feb210210548c6812100a6441ca2b947d24860094015802d228651c48e5524385aa3fac8408053082a463409094c7220e515ca3e82bf011e214c92594d52286533c476924320795356a6382d51fd642040298415231a0afc090808f10a648b4a55910728ae51f48fa86dd019a1c8c024825f04ca1c048e584c90b7206040c18013052607c490a547da3ea1b7416a8feb057e0f1ca6d885324965354124947ca9ab0b54a6a8feaa9b70b547f5808f29ab00aca3ed47d2285531e16a8feb0a12532aa2bd10705aa3faca2b83e7298d515e8408415231a52aca6c914329b65354a2b54db85aa3fac15f8043009640f48e594cf0a1e227c42b93b2a8af0b547f5802b030605f42dc85e30bba07c48e591e728ae40f2a6cc0490dfe0fa413254d5a95603343918f691eca004c0ab829306e20db423f54ab819a52aca6054d1808e135aa55c2d51fd610548c682bf2102048428487092956479ca6a91cb29b200ac0139143207a15a4a6854d98e120b547f58509082a463415f908129af048494e54d58e120b547f58509082a463415f908129a704842c354ab85aa3fac28487092102014c20a918d02424c44a5554d185aa3faca6685db267a4322a55c29905aa3fac047802b039252ac8a154cf8dc251e2a66c701009a1372a65d1db299315ec06654b9862e2a6220bc41722851096013929c882b105421254638e9e)))) (q (q (ReplayFast.packedGroup 6 0x54ee3588222aa731bc439c55378a9e143c9485535a54a4ecaa99c163106d54a62bf8e1caa4313f439c551f8e2e4ba2a8ec1dd02d62cdaa8dc5c1190548ce2a7923293ef11d4337934d2a2a1e9a4f4c9e9009a01046d849e99b7e00fc74749dd88324bca4edce4503863bba4eac1e103be070c0db8e8d1cb610640d54989827604624bfc1e303be54a24bdc57d1c5925461a582a517e5253e23c834103c2078c4a789dd0466495ca968989004625444bd831b2a3d25ee33086730ae211e40ee846f1c0a3d6c4bd83771d760d2c4fb80cb12fd25ee166878b1e95254623c834113ba078c0f082330046198433992570ae226244a781dd08de276c4bd89e91c0a3d6c06389512a36275409d837aaa370d3409d8e2893d311e41a086610ce6078c0f089dd24ae15c41198023131208ec4a7846f2a360ddca9b953493bb253c23c834103c219a423781e313ba54cca8c951d06ee08d4011924713d15476a8c81e103c6077c4ea95352a6e3d6c74c834b069a00c475d8e29046a0464011811b0d9254841498f4b05325472a9bc9d513b6153ca9b867303c219a40f19495046a008c25b858aaa6f07840f181df02321654a9c80230d861364a9b5539896a54de3c38f1aaa6b3814a8fc7871c0d5466a8f95191c0954ce4ee894f08f20d0433981e108de19840f18571096a008c11a837712f252544ea951f2a663812a8fc31706363a62a4ad495069a0d2475f54958ce619a4330866f1c260d2c716497983c6077c4bc49dd929e11e41a0867303c211bc33081e303be3b6c6f68edf1d12277418e8571096a008c11a83771d4227541a98e1512f3164408c494f88f20d0433981e10cc2078c4bc8edb1bda2624744831d13ba15c425a8023046a3a84a4a82990af6091c76788990e2a0194451827703be26642bf85911c2a03d44a75495846a3a8436586c313660a84a4a8ed693bb3a2418e81e103c6276c2a78ecb096a008c11a86c31d42136429985311b6e0bcc14f89b2931337b476d8479068219cc0f081dd0cc2078c11992572a5a008c2b88ecb053212dc2a786e500663b3c4ee8989018a2594a9a8a492522026447b8db710b2547aa9ac5010a063b5c1728db6aa6737ac6ef8de906920c644ea49798f2625e2a96c1e103c654b2a98d2a5011d54b613182330d82008a4edc1e103c6276c4ee8022aa47548c14d82b11b65548e74382a51b615216a4282b3054e3a1aa42ce9705363ada4bcc4790682548c0f081e31d76521401182331d320a6ca968f170af63cbc38a8e0504663a6418b89b303ba25e401886c32a62276c26c80c709fa253c94e80991b9d54c670282331d320c5c2c8857f129e047c714552f8a42147c179552d9d7608cc74c829b1c0a463444c88a32a5754ac2bd8f2eaa571c54032952aa90b11e41a095231d76381425a84b71e2e3cbc019871500ca521474c83170dda0a6c9468899114654aea02857f1c51521675d84b71e5e1c5425a8f1700661b041318267053252147a582e51b9e048ca93c5032539521614c8ebb096e3cbc0328715096a3c5c2809527290a019438a81e303be22a49f282771c520d1ca94c1370231549e25a8f17096e3cbc280872d05323aec03280331b9e0bdc09183e307ca023c7288f5f10a648b43e455238ce6078433081e3046a008c25a84b70d8215c43c98e051e2e3cbc01995231d32098c14c82cb059a373c7a581230a1e5496384929caa4712d478b80330d821c8c0ee831713ba25ec06395211e96547414c82b10e7a14fc6e7551d896a3c5c3768317006612dc79789b505b2373c281951caa43254425b8f2f096a3c5c28082b311da27644da889f0132215c6e7951f80b2023aa8ec0591ed1546e36084b52a360c6c4ee854f1d1e098c16687911e25546e6f48263059a1e4470049d583c2078c4ea89d30045546618c8de8aa2f06540fd48258d122092a8ac3e504c1544e06581ecaa231be437b85e48e9b20743a68674834b08dc11a8374834306840d28022aa1f188431285ad0c8954362d686390bcd542e14282f2a9fb0fa4a7e550986160dea2e6c5cd0c81541e3d987b90dad54161c79503810e04aaa80c6c70d761f12193c6fd292e4e1406ec0dd03e90c8e193846106454efe34f93bf0b1553fe24280c503d94446348922e9f433e848a082ad222153f637f8266a9f71ea42e254f98d3e13dc2c5437d8efe0de61be846d06f153de3a8922e8843108417a54f5876e0802a79c49106ed53c63938290a9df01c414754eda74a4b4c21754eb8d4249eaa74c6fb04c5539e411922f29cb1bdc1eec3dd0ed14c5e3639316a4470e4491154e390324c7aa70c41900ea48f2a6fd4d506b55376352927aa9b71bec13054d5912a23120f7c8bb111207ba45bc8b707a9532e17e8387064922de46888b6a993169431485fc82071bdc9a740b38a96040c05948cb9082232aa63c3f504d6110c8a9949d235d034e06a80d2a98b0c141ce810b0efe127c1bd54c38e3a1ce2069c0d3004553061d3824d05dd52d637c9384909b0f4c4268914a9571a0c411420189161a540ce87cd04021024a54c8dd112152763918290a9370a7c8a5549191162452a45c33d0df60992a44c24d07d952062d6861c880f09ac203547d80e2008aa34c0f5208151661ae94499186237aa20c349080950f63cf87c4a82305ac0f5540d88da0cfa9f6c6510aad) (ReplayFast.packedGroup 6 0x3b8c3ce8ee6929f3984a708ea087bb020c76585351da6253c6db850d004a02043778ded08f22cdc024833d1d121bb45b58853245a492c9a1929109920924771854d0b720f1c1ee4b6b9da60784334866f03be4ecc70a81c9037e15f47638e61273a48f420e861a966f14d4769894f1b6e2b0e0e28e36929f14d476980831d9602043778ded08f21984337803f007a0cf471b85e70b7a14fc4a7871d27dd253e76f847903ba11bc750837712fe38541a98c07189e2d0404a80c5158514d60418ecb004a37b423c846f0a6a1c0c38b871d0e360ddc767894f166b54f46db494f8e7e549a29ac081017b1bbc29d8738810702043778479009a0104025833d1d1236dc71b8083017a253c29a4a478dde1ce229ac5350cc2159ca9c88230ed5253e71b8db703be1c0c38e871b1d423b3c02b81b71cc2133c2f892f307ea4d0444ec8a911fe13b239fc1e303be046c08e81191c29133e0f081df03590f26377873c81070a6415a829f1d8e3a84935871d1cc2020c0dd8ed2810714d439f4081929e020c0408ecb009a01047448db7017a0f2414c82b9053e3b5c75086f30a6a1c7439f43c988f20d044a780831db637b40408ecb017a01340258e37008200941e48ed71d12091c44f8857063a08b46db81dd0a5e133c2968ecf095e0164284808f166a058c05b88408a5b228413044cf9dae3a2418e8db70cd211bc26785091d9e15ec394872505e620d45ff44cf9d120c746db81e103be2fdc0db950b035639821e4c04d1d123b6c6f682471132228c0258e37008236dc23c834103be0f242678ecf0e3a3a849a081b707ea4bcc73044cf8a6a3a2476d831d1c6e198423a9539104e3b8c1f883cf18c10f2697a8261836e398205ec04b1c6e010405e8db68103020c6f68edb129e11e41a086730cc212f4372854f0ae20f2418e8e89007e01246db8e37010202f60e28ed28103012471b803f1b6e12f401281dd0cc219bc04080bd252223bc45184cf04c21bfc77185ed0b8233f40b58b74899f012471b803f1b6e07840ef8299036e070c7308ec725e606b416483f50c163a849a08ece817b11e423784750a1e140c76b8ecf236615ec2ef92f50afa0b8c16692451dbe3b9c21b8e151d8e3a841a983f9194d020601f8db704a60974040850f0a063b5ca418ece8103094c0248e37007e36dc256802503ba4a4447784cf148e309c5b58081017a54ca267c0491c6e00fc6db81e103ba077c0db81c31cc23b1c97981ad089a18ec11243c98cc219cc25e8571010637b476d854f129e11e41a083c9007e01246db8e37099e070c76344cf899e38dc1f2951d18b5133e71b84bd0cc219bc77185ed2a350f263308673097a15c40418ded1db6153c372894f004a11e41a08e89079236dc027852d099e0f9c4138c888a5b36dc744854f0dca11e423784751d8e0ad41238bf9113e0be417788f50e3a4a44281850d1d9e3b4c45085df248a10c491f44cf8a9e077c5cd86e503ba06042dc84cb11ee0d94123808d053e31e475094e11cc206540df8c850c723b4a1e4ce8903ba2cdc012803d1c6e05ac0ee824b113e23d4aa284ca8107253c0128479068219cc33087931c0a133c2b88f170106373c01f803d2a323a64728852d079214fc29e8f4b1e7e16f4a2d43c99e5e00f401f889d1c5211e40ee846f026e25fc2bf837707922ac459a80c718f10f267288e9908ea13fc2808f3f1e964bb416c8efd07d60abc1e48bf4913b3cbc08f889d273313fca12489d82962ac2296c57b0f26253c0418dcf007e3a6423c8341099e3c5c702852d231a227442f80252a3200f47288f5b2a9211bc330866f0afa4914714953d069a550c2f384bf189d14b623c846f05320a6c1598ebb1e961c74149852d27320deaaa4d2690b7a5096a9e8f3e81071e4c23c8341129e133c78b8e05004a048c0418e99009250947a595492aa215f479755518a1e0afca9255498f2611e41a0894f099e3c5c0128e0501063a6402494251e96143c15f8e51024638a49d981c510a23cfc45193e51d761e2c7ad95490af64a7479755498e0e1c247b28f2f0c12148c96954259ca23c5c0418e992a925094281850d1e5e3cfcaa7c71b114255360db8e7caa931bd414c82a51d76545638e873aa84b3c5c0418e990dea3944aa4885310a248b4451928f0f923d7caa694251e5e4abc75d82cd2a2a552aa12c6f50e36509429485df0e7e033416682e31d761c4c77e54259ca23c5c0ee86610cde3cfc2f394250b7a149463d80cb16d9553602c805700aa3cbc75d8e7d0e360b341b8954b83863bf2aa4c123038a06dc0478f3f1cfa016497a8f2e8107048c158918d113e215c0418f2f00b2140c04740838562463444f88571132218404193b32a8f15f471440838246020c2bd857d1eb638a428fc0a7069a03ea267ce05004a0134020804b2a323a646e78e510562133c0e28f3f036e39f428f8f4b11da226445181e103be070c97981ad1dfa0fd430584191e5e4d0475d451f836e39f40ee81df03864bcc77e86b12392089228ec1c51e7d133e0208dcf0246013474c82b10096394401284cf099a1474429885124964a3c9468245299e1bac1e38f4b1ebe147c29a8f2f1e7e4d643e2879d1ec9147627e808f038a016479f851d1e5d55160b68b36aa87029c08f80d0aa83017c2bf8da4aa7f0a6415994871b9554f60ee81df0296)) (q (ReplayFast.packedGroup 6 0x4a74795529b809253f24fbc74705320a9415882bb1d6e3a5c77c82350e461beca9689f712b7003c36b43dd810231740418479067a528c4ad8e0106221beca2d83dc990b15ec79544cf80b24a6c9ac43dd8246009c0f181e124ae3c4c2bd8f2b00b2321438183dd0e46012475b8e4d054a06dc0478e7910a2133c94785f1138532162bd8f2b00b2048c013934d1eae1c446428299054a3adc07e82931c4a0d1c0539382990b1c4402c81e103be023c428928f123e270c6428e78a69b15ec79584ad2a160a6415282bb1d6e4d3477c550b80b2048c013808f2a1621541a388c7072d542e0138059011e2144430928f10a615fc712929d09ce4abc05380f90d6e3adc41e8297033639e2a70c47908de1e042bf837492b71c5ca518083010211e419e86fb03c60784119846f0e761ce4171824f004615fc2ca91b30956256aa51cc5d010211e419e8dcb0e2e1bec39d94a31b8e0b8ca67c80d1b75528e38b80bca8b7078c0f0925709fa15eca2d943b1b95516e27e945b0a0650ec795545b89fa3c4ca1dc7170e7150666e185011b7d2fd61e78bf4a7df1ff46eb53c98f16374a9c8c78b1e354e0602980551c422284707536b8f163cca998cc271be94c862ec84d4a63339040db873f1cd946ce09081231bbd3b8e0ee81df1adf04eca9d4ca7814e047c9c04c858be206b262ec7950105313e15994ce984f1d1c37c85670ed12fe602587c2966b2cd4391871f1d852cd67b687271d7d270e02c84ea8a5b15ec6e141318e8e4a9a041c13101063b1c4e1808303ba11bc0ef814b04c312ac11040838262020c76b81e103be09840d5841d0fee3b9a130c1311cc2098459a86270a5a2d3e0f081dd0cc219bc0bf941902f92cd673080831dae04c43fb8ee7037638dc9a988031dc5253e76585358df22762130c1311cc2098401e852d837638da130c2611cc1131e3a3924684c306fc6db413181063b5c769853502622cd415c82c1055a3a247638ea1009238dc0ef89dd04c104c60418ed70a6a04c4769808108f2198426384fd2a7a36dc28785091d963b3c026804b0ace0cf471b84d50bb214b436288230ed91cfe0f081df0c1606b2263ced32a7a020c76b8535129e04c40128ed31b6e131c5a7880b0e7e3b1a5a7cc07011d253e36f86e11d960134744473f90a6492c91680250fe23b9c39f894f1d962d3c0248e370f923b8c3ce83e50f892d3e01281dd1d12309c027494f804a01340258e891c6e09241e383cf0fca3b8a39fd24b245a00942dc84c91d960134744873f0491131e02c805700aa3b3c7508e610e522282098c535004a3b4c0418ed71bda020423c81df0db21aec37c86fb0dee3b2c19e8e891dc62fe45a78db7009e143c26385b9099223dc42c836502623b1c603808f00ae01544a74c0783ba077c08d953a898f3b5c6db850f1d12077460384c7113e309ea1d8248898f077442b88f52522131c047805900aa3b3c4508e60898f131c0638b28980f36dc74481dd03be0be417994e1030239841e3845300aa092444f8857011e046c1104b4f9dc63a2476581dd0cc211d4337803d1c6e17b41f885c1079e30445a78c5d012a03145694bf99d123b8c15b82b905423b1c6db8ea12792301a29ac1e303c23b4c29a8023096e3b3c0418ed70102291c76585012a7a36dc02c87090dbe37b40198bf90b724c642644bff85320b0415c8ec723e63a225fcced3010602045238ecb03c6078429a802317f22ffc7714c078fd63b9a5ffced30d6225dc71b85c114c125de0f081dd02fd14d60408a471d96020c76b8ded08f208cc19e85350a1e2cd229aced704663a2411a8ea105420774a9e82f3137e26cc29a897697f33b5ca51853d1b6e2fe44058ec697f307840ef93211c6e1fc4773937704c1291e37c852f13b3159c26c473f8bb6176471b83cf1dc5020e6f681e303c2020c39f8023096a3b2c01984b71d9e1b3c36983dd01021bbc23c80bd1da613fc523833d1d121da4376854d252223bc451928f13b236dc9ac81c91dce3b1c39d829905ae4ae475049d983c207740f1853f130e2764062814b241d291e7698a470a7e36dc39d82e303923b1a5cdc593044d291e39e82e305ca3b1c4e1c1c91b6d1cfe04183dd01021bbc23c866104661b4419e873f1da614ec3b3894baa72208a39fcded04663a240188479067a1b4404183dd01021bbc52387690a9a13f41198e890a6214947658ecf0dda1cfc47792908e7f08d475080650e2a08cc74481e103be228c94793af266213ac7308ee70be206d420e83f51d8e0a749a04535819603144e1859b12950f760f081e326d5020e04086ef1bda11e40418ecb07ba0a6429a8db717363b4c286873f284e1b143b4833d00922b0a4bcc59304451cfe377873f0b1a1cf239fc47908de1c5c38e871b1dbe3a841bb8ecf00ae1cfc4bc8e15014e0d4c9c84b9b87ba0a64a43453587ba0a6404180810a6a3b4c5b5c5410e8114d6765803d1c6e198433786270b7a179c31386ef0cd219bc29f873d0e361c647678ee70c3613fc2f98d6e87bb020c765802501021bbc23c85351da60f743a3871716d636dc01f803d067a3a2471b87690dda16f42a684cb0a7e23dc39e836505da51d47634b6b87ba1c5c04086ef001a003c3a386d70a6a3b4c0418ecb1bda14342bd8ecf166e07145b58e36966f0164286885310a248b494793432662) (q (ReplayFast.packedGroup 6 0x2560408479009e253401f833d11d6020c04a803d03ba11bc330866f03be54f411085e70956114c4d9d4e70ed525fe4d9897f0a02142c79349b39e163c4c2828f0e92ff27e4795496780ba4ffa4a6d453009d23ae37c80410a662762041c97f08f2013c4b3803f067a253404189b3007a00940ee953d029623ac6f08e411c920c5c627850b15322ca444f80c711ea527a475c66f0cc200f42f386e1007e00940ee89e926ae0c5c6fe88eb0b7a23dc595836502d609224f4c1dd17f605b459449b3807a00fc03e81dd0cc219bc4f48de91c6654f40a58e950bce16f45fd8b2b018a2a7a4bfc04f12ce00f401f894d2a92020c0ef82bd056652147468e332a7a3a544ee81bb1cb5259e027809b0296013a4a6c04f12ce2bd44a64967aa92380404184790466003411a833d1d2e521418b89b2929b5524789897f129a3804041804f0afe389408f847903c2198433781e32a7a052c2f78f3b0bce39342de89670722008c559803f067927e627f8f3a929b55247008083009e15fc712811f029625324bfd5491c02013c041808113f255444bf494daa923804027808308f207840f1894d004600fc19e94b91d2d25fe23c846f06f625faaa8c04f026e07740ef82230b26028a4bfc04f0ce619a44bf947b0b1527e67a78f1308f2078423786610cde078c75b8377069625fc712811f2aa2521415186fb007e099477c8023014a0f8c7a985ed1c9a17044fc555182962a6aaa4c04f010219cc23c866908de1bbc29f873d0e2e1c7438d837712fe162aaa2ce01062e3a5a9abd3571be954ce33986690cc219bc6fc83171d25549e74383491c212bd60f081e3096a01040114ab195ea2a040658ab0a6af0c5c7475347846600fc01149b588f211bc0f181df023216241bb49b383c2078c4d989b500454a9619e876898bb0a949a34b318dde1d1c38b894b0ecd2aa60478853245a4d5c948483b9d363c049dc8e528a3f0b5ca1443dd837a37c2130c853245a492c41d40bf811e4a9498a404f98ba020c1ee82611c023d3c6e580bf009e2aa475b82a500ae4c5445392f70a3d2aa625b8f4f03c2078c11a8023009601247898e970562463444c88610a3f147c4a8c57d1c49147e09180530a3d013e05f8c5d04c2372c0418e0102460f747a7847903c2077423781e303be15f41bd8e25069a25440279257067a3a5c18b8bf315520bcc17c923508a2165c112404f810631741308dcb017e11e41ee846f0afa0dec4a88e011c4a3d3c72684b703c2078ca938b311d6e08d4011804f0592070c77c4b31814e014c0918b30aa4f020c62e82611b9602fc23c83dd08de15f41bd89511c0238940538f4f00a6048ca3d8eb716631c3c9ff495185320a94a3d8eb6817f31741308dcb010638041ee808108f2078423781e31e5625441bb837b046a2cc425a86f924ae159c011833d0096393405f8979038a3cea598cf4f1e561c346e58123004e3c4c2818b311dc6150aa8dc1e103ba0124a25532185763be2598c1e103c6077c09d920f253a0ac415d8e971df2012472681b71313277473c495198ba09846e583dd1e9e380404181e303be254411a8b311e26140c65389891c492cc638680831c02048c013808108f207840f184b50df2495c2b38023067a3a5c02582b1017e25e479d8507253925e62979320817f393474b8317056208b402c84af004e077423a8f5307e21bac1e7947918b62cc40b18899017e20da4a8c3dd18ba09847a7870d1b9601640418e010246009c23c81e103c63adc152834b04ee22a442b808f0a063c4c92b833d1d2e0bcc18b895084c325e41ee86730cd2098438d858a84c325e423c83dd04c20cf404086ef2a3648e2a8ecdeb1d7e3abc6538e12aa3708cc0f081e3096e1494011824f0e7953f64a58764a367009c0168df492f3078c23c8261067a0f740ee846f03be04ec08c837712f249b2130c26123664ba29a6c2d709554ba60ee81df0b1e088a91cc6730cd2162a8d9c59104c13c8e55e8387155d2e6e91c876684c30204330876b1046020437787690d8a0f7423c81dd08de077ca8d826110aa0ddc463813b09562e6a704c70d2539231e16b873a90ab078c0ef85950231098604086ef0ed21b149a680810dde1da4362873b2a36149429d83dd08de19a4040924703c6078437787690d9e1b4401186c50d9a4ba4330866f04c21f7c9f992830c3a1074177804904a654343e2426187ba11bca8d85250a7613f404081e303c21bbc3b486cf0da2008c97494fd010607740ef82610b3e2154255822490ab19bc334861b236600940f081df05ae0b8ca4a81ad1f16023c42988552496231c1cb8e091e4637f42678df89e470c5c74d8e11052a3a1a704ce091e46321474f42618cd20f7404194fd236611e4237837b248e098416b9495159509860ee846f03be0982a8dc0812a171bbc3b486c50e714ba637785670ed21b1497454fd81060f744fb534d85321cea4fbc78d1ba50f7604083dd269a27daa51d4a30a0e140c78754a39e161434793494b8cc2252aa2dc02b004e37a29a6c6ef269e1c5c2c68738990b0ac48c649f781020f746138c5d010638046e58f13004e048c4fb934d1d2e4634376889f10ae32147b493b300b2528a642c50319094d366e586fb28b64d3402c805329473cac2c48e24a69b1bec9a7854d13ee309c789808f10a648b494886b30af6) (ReplayFast.packedGroup 6 0xafc75b4397854a0ab476b424785763a9a017c1bd1df9001602780051b4a01c46d9806f1b5a00bc2df824705c636ec1fb8da11b6e0e5c6e7831b08f20d0423a846f085a020c09d8aac848f013c0038db7000a3694038802f08f20e5c1a084f100a2373c6d08db31b62091c44c88a313f116fe02780071b6e00146d28071005e11e41cb834109e2373c6d0831b00e6370c6d9806f1b5a077c5c693491b62091c44c88a303264d02278c2992692548a1cbcdb713ee00bc1cb829928510e5e3a3802f0e2e1bbc02780051b4a01bc6d680711b6601cc6e18015002e11e4330839728520b8c19e87670e7213f449081871bb50e5e0378dad00e236cc0398dc31b760fdc9ef84fd02c71bbca1d402f800a36946db802f1b95025e6e185052832291c6e3402f8f162762002cda11b6e020c0278051014e00146e180791b6600bca158dca805f36dc02780051b8601e403b846f01de11e41ba8db3069200bc2df8dad1b42001c1cb81630dde025c278833c8b7f36b46d9846f08ea36ec21682a307ee300a278d4832772371c1e5c1bb1b51025e9a48096872f00bc6db804f000a370c03c8db3069211bc077847906ea368400383411b9e4d2418d8097aa462fca017cdb7000a370c0178dcf0f0e15ec6e9402f800a370c02784f1005e1bbc0028dc30e361ce2017c299009e00146e18db700f236cc6d080a7010601446e5870b27fd00161cb802f1b6e025c1a68dd3000a371c26f84af1b42029c1e582c9059a36ec4058dca87971c8c02780751b5a36846db8051000e19cc23c866108ea0cf46d88317006216fc6d487991b760be499f853b1b7e54e45988dd707da373c2b883cb0a9e316a3ccc29903c2077416b817f1b9616e42ed941924d236fa2dfc031062e08b414c8151106e226462786171b960b5c6dd43979b6e00146e38da108f20e5c19e8db1062e54fc3588bfc872f00bc6db8097069a374c1a3949d0b7e372c1fa8723009e01d46d680051b8e137c6d08083002e0e5c6df94192466373c3a386fb0f024a9c3cc87d30f9e376a2dfc04f000e11e49a4942906810e5e6d08db7009e001c23c81dd08ea291c297932926560d046e78da91bae0c6ca2a8db107e254fc5fa41638622058a146c1dd03be088a04bc0051b8e137c07786730cd22bd42c5804f00a2020c6d080a701f6219c464802f000a371c0038479012e291c2ca828d1b9649b419e8b30851b137c38494192705025e0418db71b42373c18d83970f221654a9f8dcb24da36c2017c4df1b42029c0778db70106013c02881df1b6601ec1a4871525f603ec1fa92f7035e23f4a374005809e00146d980751b5a17d431386690cde137c30e8da11b6e020c23c802f068e0d346e980970682373c18d8ab50b2e324a04bc04f00ea36846db805108f20a342df8dcb059a0cf46d88317012d16fe03a8dad0bea014428284e711f6492c6278db10592203c6dd428d8e461d1c3c080751b5a17d4028801708ea19bca4e828d09ce23ec92581bb1b5250a46e58c4f1b621beca6c92a70fa61e9a146c4fd0a0a216a017c04f000a36cc03a8dad0bea189c334866f09be18746d080a701060144017827f05120a342df80fb25ee23f427684e70e1213f442dc3c91b9516fe2fa8da11b6e11e40ef83411b9e0c6c63281931739058e18b94e91b61025e6138dbf09fe36b42fa86270cd219bc26f861d18fa025c9c78542812f15342b38dbf006613fcaa1885b10be4a3c47993f109d500be02780751b5a17d431386690cde137c30e8083158a00bc6e585050b2a330a017c1dd0c4e19a433784df009e01d430e8dad0bea2d0c0418ac51b4211e42ca859124da332c19e80cb18a1001631384af1b42029c0778db70106013c028800708f2077423786610cde08bc134834906ea025c14c9523054e0a8c6e58dbb0dea4ee41328da907ca00bc6eb85e90b7e2d040b18004812f013c6db87151b42029c041805127fd020e04180971366047c0908da09367025c08d804f136636846ef806f1566379a57ac1dd03be54ea559c1dd03be06fca9d8dfc953f07840ee802928b6512c6f049b3812e020c08d804f00a207740ef81231b4a01cc038806f1b8636cc6d6871504461ac46e385f5153e240445589f9071226cc13d84031bb52a7e6d98a998e2a13b24fcd31513b315fc6e949b3812e36cc04182992a460a9c6e586f526a1025e041804f00d201b403389b32a7a025c6fc811f1c3926ce6f3811f1c1d025e041804f00ce27640ee811b03be088423785f50956020c027806713b2077408d81df044201ac00389b3012e27a60dd8e34812f013c003811b03ba077c11086691366020c03389d900d219bc036861d08de11e40358375012e06ec70549d99bfa047c71049b383c207745a7817d0a66114c051409783c207740ef811f06922e940dd81931bc232a4226817c8107046c027805108f20774334846f0cde077c6f680831c2a04746db806900d601b4a9e8e611d420dd47678ed30c3a08bc38a85f50446025c59080c70b1e2f6a04bc4af014e03d42768b4311f6062c060883c812b3a84730846f08ea077c763842d07ee2ee407a8ca88107019c0378db71cc2301c0df8ed2809f013c04a853d010223ac0418099012e11e40ee846f0cc219bc0ef82210446166425582e1169e114c19e85e71365253601f9452812b013c04a814b25d1))))) (q (q (q (ReplayFast.packedGroup 6 0x4840478abf10a2051435a80a71c0925f615280510e2a06fc4bcce7d00de38a409095311251258675d89531db600bc0b484790cd211bc337806700da01a4a9e8e2906ea3cbc73e8f3f0c3a0d242fa8cc292a7077c017816900a219a4337814f12a6373c033806b00da01a4a9e8e291d763cbc73e8f3f0c3a1c542fa93af15f22f4c48080f5115650824a9c3651e7e134c479c1c91df9134e0ef814f03ba4c221b2c1df029e0774a9d402f82d20d946e7850f0a0600b42868f4b1e5e3cfc03b8e7d09a63a6437688f3094600ba479c169002e001c5568ebb1d320a7c03b8e7d00e638a402884791db60cfc090834911e6381405394790d6a2262479c169000e2e72269c16900ee39f437a81bd1dfa0b8ca41436582d201b49cc8f2e82d323cc7a581691e2e0d94287850b284a373a1b2c3651c0a23cc7a58081137205a478b84d311fa38a405386df006612b433086730ae211e40ee89531b9e04745588a8112ba0d0c02482591ca22b3c0b981670992014c9f3495389a605a478b86610ce60d942b88e0508f20774337953d007a00fc79f85e71ca20d0c2de8b6d1ad2032c63d48fd83c6077c2bf81190afa3d6c1b38f2f0e0a3aec280806514fa0ab41508dcf007e3a62269c1691e2e26e41b2808111e63d2c0f181df09a615f408c8f2f06ce1c242808ebb00ca29f414c82ad013e373a269c1691e2e26e41b28e0511e63d2c23c81e103c638a44a985010a1e3cbc6e784b70af6008c47e834309a5254e4dc83651c0a07840f1920f023a02746e744d39c5208d475d847903ba11bc7ad837f06a6254c4be80c513a505a62698dcf137205a404e44d391e63d2c0f181e124ae3a6425a8169004608d475d82a10e1626e41b2808100ae134c714857d1e5e142453e44d383c6078425a8169004608d475d89b906ca38144798f4b08f211bc077811d241e1424797857b1eb60dfc1a9895282d30d9470281e303c2495c74c89b911e63d2c0ee80410096373c72882b912f2134c5558f2f0afa38a40b4851115ea3cfa0b4c053023a029c018822d276625840b44aab91e63d2c15c83651c0a00c411689b90102077425787090a12016453e8e29014e04749d9816995022bdc4298169107929f60f181df14f925e60f181e124ae3a644798f4b0082373c15c847906ca0d0c4dc80811c0a07740ef89791e5e1c242848059156204747148a7d82320d1c1b384e926723aea4bcc04b1ca201046e7847906ca078c0f0925706863a644dc8e0511e63d2c0ee84750afa38a408e8ab10a223cfc4bc86fd1ebe0fc41e78a7d1556032c568497991e63d2c4bc87fd1ebd26e64dc8365828a23cc7a583651e5e15ec3c48f5a91ef1ac42d0436591e63d2c2b48f170dbe07740f18ad3171e2e942a68bdb01c60c4419a8e990072527c47b8365251a0a6415c8ab51b9d2f6e0ee81df0076010c6e78e51038a2ee6a9d8f3e974b1c242b48f170dbe07740f180e501d2009401d80450622373c74c805905724a3455988988ad3011c2b44b8f8a1214046e78f17007615a62b492bc95a723cc7a58b310ad23c5c2808b310ad23c5c2a688f31e962b4c4328dce95a71b7c384802d15a64a42598c47903ba078c07280e9008a0cfa569c05911de2ace94794989373053c04048f391e626e46e78ab3156926e647994a11e2e077c0168b3115a63aec02b8ba513723cbc2818715255e2e3c94e8901023622ac13b834701ea4b3471449b99d762e9423c81e108de11d40f184b70afa15ec38d8e291eb60dfc1a989b90046011402193031d3239447af83f1079e30025d2c2a5053e3b6c74c8045066a54b2569cb3111e6528478b847908de198423a866f0e3a0a4c5d284b7248a2ab40a3804500861cf474c8e510de23d7c1f885ed079e170467b8ad3011630425d2cb310e3a08d447994a11e2e3cbc59585031db605145d282b1291a3a625d2c47903c2078c54e89c10046011419f839317ed2cc64798ba51ca22cc475d82d72a952cc623c88f316622e947288bb9067e3a6476d829900ae2f6c47788a3262a54ac7ad4bdba9423c5c376802d03ba513479f954f1e5e140c38a929d293e046c2a680e897730b8caa54ba5966211e40f081dd00862e7419f824d02f92e760ee81e328d92cc614c94a11e2e00b40ee81df028e0b4c16f82e91d763a6477e80571662226444f88a311ea1c4c7b28b43074a070c7288043257a163c1134b43a9423c5c376802d03ba078c07180e900861534728949f289a140c79f85df1e5d2cc637681dd03c64a34a3a83111ca2010c07148f39c0a02045988f2f0afa15ec7148f5b014e2d0c6e7811d00a61d0414c82d311e63aea5a1cb4301012cc60408e0503c6077c26f8b2b1d76019438a8b31255e24040a788ab10b2523c13b8347023238a49d98dcf1566028a598c0811662373c5a1cab327892cc604085070a063cfc78b933f09462ca2595c6730cd24db4997858a9653552c7284ab5828200ec04f4ab388f207740f182e505d6013c19f81410076038a556c1e103c608d403c802293f31bb401c929f251926ce99f89b293b34ee44d9c1b71ca123f60f081e3268d23ce1a9870f26751ad61178861114609dc13a80f70d6a066441b48c99d760ab47a548679dae1424767485b8a1e144478747cf80f251ea3ccc62d032a39d22dfc1e103ba4c9a278c1dd03be08821cbc3971d42) (ReplayFast.packedGroup 6 0x1ac5a7808102d21bec05282630676098472681bb1e750986117870b054e38546f68ed31d9e4f0471b416982d206ec74a82a11e7505a672682a11c65029619b94e8810327a4759402f805e02046e785271e5e14fc7a587090a7a3cfc27e81e103be0294477928f275e1fdc73e8f65101e01a477e841d0355029601780811b9e14f479f81691e2e029474c86ed007213f40f081dd099251dc2dc8e51044f00f40bf408182d23c5c0528e99007200bc27e80811e5e089c08d82610a763d2c38482b9253909860b48f17014a3a643768039005e13f41308853245a13242dc8851251e492c0408f2f00fa3cfc2a1934326b23d7c7b286f10e321e7439d87c505321052130c22702360204797805902d23c5c0528e99007200bc27e808f0562053c76d422783ba077c5dc86b5005e01f404081690c4e150c79780591e2e029474c803909fa16fc1138905099e023c4fc8ebb1eca214c1888075248248b41698b43009d089e017807d010205a43138543044e38a4037851d04c1089e017807d010205a431385430b7e04741138e048b7f029474c829f056a3aec9358efc844f05a478b80a51d321bb401c802f09fa52c4113451d81023cbc02c80a51d3200bc27e936d1d760a7c38a8a7c84c30294017847903ba0cfc027858d01d102060b48f17014a3a643768039005e13f40ee81df0a46149479f8f4b0572147472885bf04c2023c0df81c9023639f477e822100ee52c4254808084c3147472880a51d3200bc2928f4b057205a478b86ed007213f40ee82608a3b147401745bf80a6551a052c02f014a00fc0248dcf1ca216fc797851d8a4614722dfc0a5007e373c0b48f17005e01642df8f3f0a763d2c38488551566214242ac02f0b7e3cfc29d8f4b10aa029401f8dcf00b20124728802509fa077c04788c9058206dc77e89dd1cf92156052803f1b9e001c02280811c0a05a478b811b023a23f471445bf814a00fc6e78049044d029601780a51e9614fc29d8dcf1e7e16fc9dc88f28b7f00bc0528f4b0a763cfc29f82271b9d033e0728082814b00bc0678dcf0a7a3cfc2df802f019e373c29e8f3f014a3bf442a81c71ca121560f081dd07d205f2067c233005e07840f180cf1e5e12dc29180231e7e01dc35ac1bf1cf9033e0b48f17005a1cb401784fd019e0a6446482bf05823b6c77e951b1ca21ad47ad895d1ebe1f24477928f26c238a4038836710a9257637f94b68d6b4c1c03a954c819f00bc03e872d02d2137c2a187091e2e00b427e80cf15e9089e0e28e5082d305a4728804b005e14c47a5852f1e7e089c2dfc8031ebd089e0b48e5103c207742f1817e82d300bc2998dcf0a5e1472017c169005e3c5c11385bf1c5201cc033806f0d6916fe4ae8ebb044e00bc78b8169000e11e4237847501de16fc73e806900ee373c79785090a0e3d2c79f94a1267e4cac7288f5f12c23a641a183f116520f3c2518edb06ea0d24a8c8c4a92c34cfc37994a108f211d44b0945504ca0d0425183ee92c311e423a82df05c60d041f792e28b7f258411381690b7e01b4a9e8f2f1e7e14140e08f4b05da3bf22dfcdcf005e3c5c0b48007036e06fc72885bf1e7d25864b0802f1e2e25e408d811d0ad238124bcc95d031205a4077807d00f600bc78b897911921c6c864497992ba06240b480ef00fa01ec75d847908de25e44be8a9b0af60dfa4bec353137125e60a780ef12ba3aec0178f1702d2001c23c846f1db60dd41528349153605141a094552a322fca4aec227005e3c5c0b4807900d601d435acf2f1b9e39f428485071e9626cc79f4227805e3c5c0b48051000e11e40ef822712f2373c35a807100f201d47148f2f1cfa12bc4ae811b029e051476d83411c0a009c9d980a710a6214494789d3050625f44d28bb7031a20f24e9cbf728aa54624bec4af00a225f441e86b7253925f60cd84e692bb05a435a80791e5e12bc03a8e7d00e238a44bc8dcf044e00bc78b805103be15a47028027023a4ecc0538a9112ba2a744298283107a066456e46b592f2373c0178f1702d21ad4714813b00e601bc2b48e7d1c0a009c0df897d06ca3cfa35acebb12f2373c113802f1e2e05a435a8e7d00ee3cbc38a89d30ad23814013811d2539274e0a781451db63814a9a89288d6b03bc75d89791b9e089c0b48051031201ec4e9811b029e051476d8e050692009c9d980a70d6a21424e9c9791b9e089c0178f1702d201442b48e05052a26e62bd8f5a92f3089c0ef816900a219a4337806700d601b4034814b2a7a38a475d8f2f1cfa3cfc30e87150bea4ebc5e98af9120203d499b42278532089c4b0d4651b9d089e113948f1e95089e14c802f1e2e05a400381dd0cc219bc0ef82b905820afc74c8efd1db61c0413294b70952053c9c283e3044e254e35885e8805f05a44a98edb12c201ac03a8dcf1cfa00bc15f82b105763d2c74c89d91df900be0b4896100d6373c01689531db601c4714812100f23cbc0178051000e11e40ee81e3011e214c916924b12f21acc38492911e9615349368e99067e4a34075951892f305a44b080791e5e01c4714802f12a63b6c03594d31b9d25864a98edb005e05a40288ebb12c2373c01682a513723cbc38a897912fb3b6c75d8dcf1e5e25f479f81891dc601ea4dcc9531db63aec4b08dcf054a00b4017816900a211e4237807300ee38a41ba8e7d0692)) (q (ReplayFast.packedGroup 6 0x5476b8e971c02389473c918d1ed2329c48f8f130dd63d3c7ab89b3a82a3d4a433d2a9009e001c43389a51e56143c7858c2726d5269628485070a063cec5238f128d9f091c367923892fb38449b08e9a92c3219c7678ed71dbe1c1494e46cf848e516c04180810d9e219c76795251dad1b3e123802f2552309c04180810d9e2a6c5f9953326ae140c2ca8c048d9f013c0288083070e1e547958e971e26140c4fc424780fa013c03c824705e611bc039847906ea01440038081005e15ec4bc86cf1d6e3a1c7508deb12c23aaa4bcc51b0a691b3e02780510d9e3b7c7a78e9b1c0e3c6c4b0c50f120d1b3ea2d92a9009e014404189311152215c04786cf06a62fcc49f93570a1e551249fced70a1e3b2a498c70f262a09dc1cbc3531c29091e027807300f201dc0288007010601f4040802f048e0bdc2bd8855072e3b7c7658ea11c2a3b5c6f6850f05290e5e0408397126238ac3c58e2492630d9442888a3120a24fc60c8f4e920b3adc3c58ebe90ab146c1584397805e13f415883970a1e39b4a8d81b71c811b3e712850f1c350e5e73c951b12090d9604793b3153d091e1238ed71bda013c0398e1500f23a840288081005e0d9414a857b1dbd0d9627e850f1d960ac62b3924e848f013c03980790102091c2bd9494848f11bc027807308f201e41ba80831536165c6044081805e0a641b2824701020e5c1588149009e01e414c824701020ac40a4804f072e01c436742b185623b5c15c8e8885630afc1588e968d9f020433986690d9e162a040c24701020a640028db71b9605241598db08d9f091c14c83970e461b3c1b88855057e0ac473c8e970df60524027800704ca0f8c482c1b71c99215612382991cc23b5c15c8e890df60524027800717fe06dc71b46cf8d9e0b0415f8ec68d9f4c8476b424790aa091c14c86cf029250a402780770ce619a4037858a8b375474750424781020a643678149000a013c1238e611bce0a9472e94290e3a01e40388e7f017a39c47078e750a0e329a123c299290e198433786cf01020a640a48005120a1c7412393b90dde013c003826507ca17a423a846f086e19a438d862503be208c2cd94b52946503a2cdc6c50dde07740ef87650b32166c11142479262091c7504931854a0aa476349058532509a0a4c04502911b3e04086cf0795231e92287ce89a71c7437788c68797548c7508e89053e36da1b2c02f06ca134c1e586cf10aa241449889610fe63b0a4b0c29f0fe63a7a498ceb3053e3a52482c2990dde0cdca1386c50ed223f62c6874090ab1bbc14c93508d9f0a64377951487971bbc36783cb0e3a231a367c29907961b3c04083650cde21546d6807524824bac92e8b2a90ab02041b28dbb0382371a1e5c08106ca371c42a8dad0796020442a86ef053211bc23a8931120a4d4421b808105321bbc9a88ddb06ca4d7495a485581020a6442a88fd120a24c602480a491fb0d94377829903c219a433781df26a223f45a78007035a186c38d873a90ab215447ec299292521560408da906ca371c330866f0bce36fc2de80811b8e1bbc14c866908de19bc9a88ddb0e7650a438d88351b86186c2f98d9089a700bc26988548d6b01c435a48c9867215ac07446b5827a1ad242ac0811262232442a88fc919336ec4648dca926302041b28299014a01244988dbb1b96203c6e3493192623cec0e48ef892630b0471e81c51de524164828db11b660a746dd416983ba078c0b44905920a0ad41548e86920b3a9c14f8e8c91fb3be415c8e8c90ab0b0442a48c9856e0b046d848559b960ad474b46cf8e3a0f2235ac1e303be0d9c08c41698672038a0a4c6fb0676098a040c299010201a40a493e1009d052604a808100d205a414c81e103be4f8402781ad0d6a1b3c9208904810305a414c8081007a215414c853f28c9025629f93fa81032324a9e853f053205a404089610dde19cc334866f02924fd404f806700da18744be80951d663abc2fa89310dde0a6423c846f06ea3a841578e8704c60cec041838b158902564be86690cde18740b4847508de10b423c82a307ee26941ba897911fa38542fa809515bd269637786730cd224c6498858a92fb0a6472e82a3053a398435a8e5a8293052409f804f00d625e40e08e5d054639824bcced305463aca47eceaf05463b3a040c16905322dac47e808112c3399c71e81bb1de523f6377871d0a7e1cf2040c03f01023a540e08e5a81030a740408e5c919305a447e88c8920b241477c8e97053a3ada482c905056e0aac74349059d1a0a8475348fd91fa24147338e3d037654f47794905807e0adc719953d038e3a5247ece791c9a06e477c48c982d20a6442ac8c91df2215435a8e97053a4f1c75b485582d23be414c88551dae0a8c75b48c982d20a64464885511fa3a841558ec691fb0af41538ea690ab01ac42a48c982d20a6435a88c9056e0a849e38ea691933a3415593c71d0d16fe2b592bc82d30a64339866902d216fc464806700d601b40348e5d1cc20a9c73c88f3a852162a464c5bf053221569bf804e8d9f19a4337814d0146149c29e861a8d6b00fc05245bf83ba077c0a493088a3b1bbc3b441698a3a05a401d800709e212a4027451d82d2001c01d8149009d1056330876b0ed21bdc411426183c2078c36786d1004505a60a588eb0532028c04d84fd0a7a14fc293805100ce) (q (ReplayFast.packedGroup 6 0x4a3c26487c9049216e47a983c70dee1f143ce8f57123e2622144c1d51e261bb40168081005e07740f1889b011e27e44298311245a52cc07541d5810200bc0f081dd03c612d4023856f01d64af4188833b02363a5c01581d51d6e08d455680231e5601440388075011e389473c885310a2492c947928d26c2247c3758f4f1eae2cd44d941d58056046c02b808f10a6214492588a3251a1acc49481331c49066e05f807d005e066c25b81d5004a00b40158029155a241414441d5833615ec05f819b072e12dc0ea8aad008e4e4476541d5817e066c1cb81d5010200bc4828eab134a015c7658e1b02421e9c04749058df2529a3d3cecb292a24120eac02f0ad602d404081d503ba078c003805100f201cc07592bd0676046c4bc8e8f011e367c75593691c350e5e0cd80bf010200bc0ee81e3120e0e5c003805100e615ac2bd85bf01d6046c188833b011e27e4744952712090e5e0cd857b120e066c25b80bf00fa020423c846f06ee1e9c7508edf00ae26e402180451c6e0bcc0e28ed30a4615f41cb8c04937300bc2b5808103c207740f185bf004603ac08d8233062226d64fc8e888f4f2694a4a87a700a62414090808e920b2144451944512091e9e3c587a6934b04cc4da4907833612dc05f8aad008a241c2bd811b00fa11e40ee846f03be15f41bd87cf246a0be4228822092f738449868e2092c338dc0908e0a920f02fc0cd84b7155a010c4838e370f1615ec72949078102066c05f86df120e214c916924b099201e425b8aad008a1b7c37049078e52137c0478053038a4e042c487a70f1648ea3d3c6730cd21984337897a8dc31e9c4ea45878f923a6c74f8e9d0e8e1e7437b92a685133a3c72086fb02920cec13383e305ed066e05f802f03361d1c1448587004a00b40158029005e07740f1856b01d60cec7478e330df2137452385e31d2a200c74e4587805e1b842c3889b823616fa2c3c6e10b0e020401781dd03c615ac2df813301d63874188833b00a63a44047889b11d91b860178747120e15ac3704907808a001c04086730cd21984337831101aa241c92588ed1d26161c090857f1c21241e433885311f6023c09093b12a51219e0f181df00b2015c0298eaf1c3a0dcc08c46e1808a010c023808103ba077c074811b0dc2214c047805900ae01547228eaf1ce2070c4ee8eee8dc30204017924b10ce390474786e104921da41e786f71e3d219e925922d01021b7c26485871c8a3a443d3c16f04910a26040802f1d9e01641448247011e214c92587a70ad610523d3c081005e0c4419d88ed1d11091e0ee81e3048d0a2602c802f03ba078c08d8289004a00b4072856f1d950a2608d802f0b7e046c144419b817e00bc0cd811b0f4e3b3c02c85bf004a0a263848081005e07740228e890ad603a418882888f4f046c040802f03ba4dac02c87090f1615ac2df80e9004a01141888e9b051323e4476419b817e0a240cd936b0b0f0204a924365862203aa0cdc02f004a00b4015878b0335034619d80d0833707740f18f1b03363a6a144c0bf010200bc0ee81e312c2091e012802d00563b2c744819b8ade0cec07540f9804a4a72068c56b01d502fe02780d100e203e405f89051d4102fe040804f01a201c407c802f048e066c05f8289004e37b43c58e0685131c2c027805101060204047885111465114144834b253a3b3a144c04f00a202043858083011e2144451827907ea4a3c237806f0cd23ccc73f892109d63db42f892470fc102fe027805101063b5c7008eb71e9e009c05f419b809e001c433819b134a3caa0cdc50906c903e62bf80d1848e013c028801701060204017819b0df60a247958ecf1c3a37e4053802706ca4ecc429885110ba228c43093e51d5e01d473880f901f60d1c1a68f330e8e1c8c95380d105061d1c02886690cde4c5c21285870eca18942c8858d27ed10963a38015002e19841eec1870cd211bc41840d1805e1bec02780170e8e4a9c3918015000e020c23a866f04ca098c148831101a24c5c2a687d30eca541c3d3436589fa143c1588f0a8513013c02880070106020414485090e12241c03a84250e1214240408ddf2622379c1b283dc920f142402780510102241c0138ded1bbe4dc46f549078e121424041808125391b3e36f92908513013c0288007010602040178ed71c02389401389a5011e214445182891cf201d475b871512510a260178ed71c4a38040278007134a329c7a78747010601440408027011e2144430928f014e066c37d8247002a005c03e86610312247c03d8f570e464a9c1448347030e161e3a387810eca16343e987d10b224fdc07c4289805e001c4d280510102009c047885110c24f4a0cdc247009e01440418081005e11e423781df2552516c433808f10a62144925928f137212bc367834706ea0a241bd807504fe161c76b8e971c02389473c822d1ed20c5c053883d0d662e340cd84ea8b0f12bc041804f00a20204a2d808f10a2218494792a90e1213ac2c38e111bd2396c05380f7033606744dd88368b0f020c02780510102023c428928f0e1213ac257886110a608b42c38e151bda3984053883d033603da2c3c0810e1200bc4838587266126e67958ecf2a6623b474846cf8d9e020c040945b005e091c4339525009e01f4179828700ea020c028808128b600bc1238867011e214494788532496) (ReplayFast.packedGroup 6 0x13c0418051011e214445180f700e23abc98a857f1e6503de33480cf0cc219cc337802f00aa0dcc1238f0b026637e403980d1010602040278051011e214c9258c851d26214443088a3095a11e42378e1d02a2029c799837b12620d3475780f7059a01d44db942d1ce104ce040802f03ba078c2b585bf026603ac08d8e1d0676014c748802b011e214c91681dd03c627e41b2949e82a305440b140cf805e01541b980cf01a300ac01681dd03c6091c8d980d11d1d033e02c837300aa020401781dd03c6033c14182470ad616fc09980eb02360c4419d808f10a24a3c4be89f91c364d8478d4295859a0522141c0cf005e01543778747050615ac3b2428386e6033c017814503ba078c072876301c5098600b92b0819f00bc02a8283019e15fc0a8c04f0dde1c5c3a3847908de05441ba87810b1a10943b24151a8520b34954858d271d033e02c80810106023c42888a310a6013c257807300aa19cc33486610cde033c1308075253a1acc35b870d1c0e38b473f8f69014e20f40a881bd10750a0e017805502c601640408083011e214445180730dde033ca61826189be166ca4a903c819f020c027807118ba4a743868ebe817b4a44913928c80e700bc1b980731d9e02f402c80550dde02040ee81e3048e3b2c067853b04c215ac2df80eb02360c4419d89b484c33b4c0168ecf00b219a4337804f0106023c2678851166e3b9c451928f0e324ae439d8ea1050601d430e87e2819f00bc02a8373048e3b2c01680731d9e02f402c8081019e15342b580831551033e017837300e63b3c05e8055048e3b2c377808103ba078c1308ed3052a046c0674295805a133c90d8ee684c319cc33486b10b4204ec0b1858a848f14c429a40bd89fa140c4a7407386e600bc03980bd1da614344bc8eca817b015405e802e80e709840398e15096e0dcc5568ea100ae0154040802f07923b4c29481631dbe0a544988ded1152091c42b889b011d0f2613080770a3d098625b8373155a015438d8081005e07840f1804f00460984123936707920f7476984d30a3f06fc73043658a9a0d92269ced31d9608cc74486ed009e134c7639209296238da269ced3169e2b0a1eecea108de11d42ef92f50a523b9c21b8e610806286a1e4c6ef09fa15aca7e437380aa00bc003804f008e0dcc76583c90a0614347678ed3017b1c6c05e43c986e60f241cb8ece8793001c027804306e638dc0178055010201640e18ec709a63a841e4871701be0d1c3d343c99d423b7c1ee89471c290dce003804f0086009402a8081005e11e423783970dc21c741b9851f07920dec14982d713b6161c0e18007009e010c0128e5312c238222c3cf011c2e1c34a6b43c9805e0154370871d000e013c0ee846f03be04bc11182210b264d341e4451f8e3a001c027804709fa528c2b5894b0ed6035447b437380aa1b8438e8397000e013c023802f017a528c01780550dc21c74003804f01be0dcc1cb86ef017a15ac9a780d510ce0c4428f80450086011c0128081120a214c92585871c823a3c30b8eea8b0f00bc02a86e10e3a001c02780df06e60e5c00786ef017a15ac9a780d510ce0c443b880450086011c01280810b0e04844bd89608b0f02042c389f91d21161e040802f011e4a7442986b30e2248b4925928d1d1e161c71946e18dc20e5c01780550102216c003804f008e3aac7578503004a3afc1ee870d29ae384a370c397000e013c0238055010200bc13480570dc2528c42d83dd292a241442888a3262a09dc38a8f32920b001c0278043004a023c0908961038a388247cc66908de491a42dc007009e1d1c38b94e10efe037a370c269072e00bc37080548f4f1c549d646e1800e19cc33480bd0e2e162c1eec47908de0ddc02781e303be04cc08c439780aa0a2605f802e81bf003400786ef0cc21d1c3c083dd0eca037c3b341d58dda51d207cc16b03cd02fe38d86ef0a4a1ce202ac02f017e015427e9365127e03e4284850f10b615ac78581d5000e010c98c41d5896e020401781dd03c62ab42df80eb1d5604cc188833b0e16386c74789290056248c47640f980aa02fc01784fd26ca3c4c07c819b828a16fa07cc50d1e76140c7958007008639340db873f1cf10156040847908de078c0ef819b1dae015475b83971e56075400380f902360484712857f06ee046207cc71501f107560cd80551d6e015c05f8ed703aa3c4c016807d010200bc44d8289011e3a5c42986fb02920cec133922d05ee0f8c1f28e4d0f923d4a1cbc19b00aa3adc02b80bf1dae0754789802d010200bc0ee81e3072e001c039889b051238940478e9710a6214419d922d114603aca02854d27e10e5e25b819b017e07840f183971d2e08cc0228022872f02fc02a819b1d6e3b5c040805703aa3c4c01687a7011e214c925922d0dda0a242648249008605bc7264055833602fc76b81df072e12dc55680431c9a1e9c0e186e11df201544c447a782422542370c19b017e3b5c0ea8f13072e12dc55680451d2e1bb40218e4d00f200b4040808f10a648b492586e109910e5e0ea8f13005a020401781dd03c63cac02c83971d2e0cec02280eb11361534554439780b20754789802d010200bc0ee86ed0512010c726839702360484712856b0afe03a47a783110e1a23e494643978dda01640168081005e077c04781c310a6214477c922d2496)))) (q (q (ReplayFast.packedGroup 6 0xd9633e83648adb127408b820a8ad3197c0fa45619bfe37f433a4535891611140c981f91126224446188dd240914b60d394068a5349dc0fe451f88da0e9c19f44d383fe133e7c8812889471a540ca81fc88eb0e4c8fd4425892e472a20bc6a9094220c220ac473049a0cfa055c37706f602aca3e407f882a01fc24a922f1a95105624a84151a9101fe24a8d4900fe10563418d4a881b064c0fc440b8cfa031c1e4c12710d221ac44688e527da07fa03fc07f092a0f246a18d490d36127c65884a117822b9c07a849b1a2a121c0c981f911262244437887b11ba0b3c09380b5018e2d740fa8161105a1f2c94981cd081218cc1db8d4502f633aa1eec071258d01fe24a83c91a861d446a4869b093e32c42508bc115ce03d424d8d15090e11bc40c87710eee1dec16783dd1a8e1a540ce81ff112621bc424812702521e5c05a80c700fe2d740fa81af23ce15fc2bd86b1208a411c141904887bb0f742ba867487bb28bc51585b30dae1bdc4118d4a879312542c78d4886d31d8c93a4365818e07b2167ccb1071a2b9a14ac4a127d10a262b0856d0ce90a0e384802d0dbe18cc3179323099109de097930a836b1034231840a8337055c921416980ae5112099c04b286903de34380df8a8a4c7a04bc06924b101561e78248806301546e5872f012e001406f8dc302661c0c01888fb09d100c604b86c50d7601546e5802f245a492c07b80310ed104ce032805f1b661ad46d240df812e13e404b87251bb601546e580df0e7e1fdc6e340df812e1c8423786690e4a20d46ed872908ea36b421b80df0afa369206fcdb30806374c23c846f01de0d4c1bf8cae812f025c06f8dd281ef159c07b40df80aa1e246e5409780aa372c04b8ddb0e0e00bc3a38005010219a423788310f020d1c1b4836b1b66369402e8277114a492c01880df0af6309ca0c40df81be14b204bc57b012d03de6df854d0ad61b3c0198da0806301546e58005010200bc18883390061025e6e1809709fa04cc6d992af005e1d1c47d924b01ee01546e58005010200bc2ca8c270ad20c44018c3371b4236c401888ec81ef0014040802f1b7e163420a8311066e03da099c09709fa370c06f80551b9600144058dbb059e4eea06fc00501020d1c1b482471b65025e017874700aa372c06f857b28321be404b40df80aa372c9f7800503be053c017874701021bdc3ce857b0afe370c6d2954101be258c4d480f513ea1dfc52840df83be1b5c95389a712be36cc07a87a6812f12d43308097001a061c039c5670ec9015601786ef02661c5ca908005005e1bbc09980731b621c5c3a382891b86037c6d98081255e23ec02a8dbf0a621ce2099c0df0512370c00280810ce619a4237866f0b1604cc6ed883502d20ba42518dc70c3617cc62141699bb636cc38a806503c211bc23a81df1b7610bc38988a911fe13b42f885f91b5a058e03781b4827b01bc08c4133851219cc334858b000a04f406f8db31b8600bc377808103c6077c38c8133023201bc6d687390e7613f417493f91b7504ce38c82891b86037c6d98065005e1bbc04083472a421e9a06fc289005e0014339866905a61ad447940d1838e36a205fc005005e010c0b4407385be50a202ac039245a492ca4f80cf0a9a0c4428e400580aa01cc0028dcb0f2a36da002c02f01a211e423780bf06f60dd402a8073000a15ac1b28dc701020a54a50857b271e36c46df8dc3062200e427f92690b76375ca2b94ce817f01540398005005e02fc099871d02c6037c0cd416393ee36da099c05500e636dc6e593c900aa01cc6e580bf02660014017856b06ca371c334846f0e8e1c8c3c08293247e200c6eb86f7269e0cec17c841b106102fe02a807301a236941b28dc71b6e02040178db300ba02fc6e181631b9614149b8416380aa01cc01783651b8e03446d28db300ba02fc6e18db7000a0204a508dbf09fe4dc205fcdb70af6374c3c580bf1b9504ce0398055000a00bc003819a81a303441b2805500e6371c0028081005e07742b585bf0afa15a40748025008601146e18dbf062236a46d884ff2619034602a8073025e0012039c14b00e5024e0f081e3138226fc0114073850600bc0398133009d01ce039828306ca020401786690cde01b4035809300ce01a430e80d108de11e41ba81df15362a245508195082e3982039c365005e19a433783c9009e020c03680690c3a01cc0b18ecf1cc23b4c1ee85f515f1058e1b283c9009e020c237806b08f2019c1ba816300e601b4334866f00d2187401781df07ba51cc20bce5d0692383a1eec8eb12fd058e03686690cde01a430e81df157e2b143cc8a8a80e70f24027802f02c601b403940bd8dda02f21e4c283026600ba1cbc0d90ec90dce218923486cb0154a9e8005028a2bd2141c0070076013a123c0650f4d02f601c80bc82a301944a34133828216fa07bcdb1019f00e4376928c80e719cc33480670b150156017805500e613f4377943b005e0dcc039839700aa033c12394a2819f0e5c06740d1823616fc04140cf83ba077c6b7923880e701cc1b9802f00aa020423c81e108de078c06880cf096e2ab4292857d06ea15eca4a89f10046014403b819b08de11e41ba949513de27cc041808f10a6214445188610f1a19cc33486610cde381c75f8e2d082e39fa067c02f00aa0dcc0688247019e01cc0408f0b0266) (ReplayFast.packedGroup 6 0x44147429184d248d4148949d29e253bc14789a90e3a01d41ca8ca701ea110a6e9c0c703d1373e15d82bf054a454a6d6cdad112136de38e82f893eb021c6d449ef8b4a14a24eec66704150dc608d822284b7077c182837113ba4d544f7820b002e096c4fa86670e8e26924fac9f5254d096e003801104b60cfc19e876101c936ce1dd842c96570c145954db19f923e3c2018fa49b5b21ec0e849b580d226d24a3c11b071209ac6d4914d0ffa1ffc8a592ed229123d604389471b51227e043824b82360e241358da9221217bc051809b213213f40128041228e1bb4125889f11ea232429e91489b530e241358fa29b4b0cc423f4d9f999636f415e8dcc9adf196469bc65d0b15332e6dc8ec905823b62221cc091956110c8b987cd277e335a662c5450b15330e338858a994f3de456182c120b532167d1904f023a402a63ec193088a414c4a290d8937f1c6441a494780d22ee22b4c9bf066a0f8c2b442938d16251a038c1df077610c4393829300e2082c33386a308fe0ca49c98a1a81fb03f414a482f8e764a5438c882e98cb1c643ef4c5d8012046262dc8d91101312e0438c4a98a316346184c4f851e53bc03a9430989709ac2208fa4984f1dc492348c180d206c209ecd63027a12946ce92371181133e26781f8980f00ec19e4b2b822e0dd2460cd63027a114c2268c45010e34f421c8cdd16520e2424488c117da2e3c0c98893112222c446e82c30fe206d2460c1df1ac604f4229844d188a021c2548b2919ba0e2469e848908722cac6ce894301da1dc4603847f05f60d5c46088af0e620b0a603c47307b626948a694290ffa452a09ecc2717da358c625848f09560e6c66e80f5091a0e041dd8c07188a046c5958d9d2502365c4b088931186313c134813c989f0d741aa878505f6020423f413d988a1cc45f68cdd091a0eec5378a6b085e10b43eb87d30896313c0f1813d1c2d313e1c08adf08fe1b5c17d8329065a0d6c1f687850de246b2625cc2717da301c6228d631a7a312c255849119ba2ca407a838908822b0a625cc27180e31146b1838107362ca46ce849517da34f42458cdd1b3a03d4100846706aa231444a8b8e840303d424584430402365c3508831248e1f2c3b89459080d30aea4e94f1105d309e6038c451ac6046c24984ab0736021c60c81df07762b7c5378a6b08961cc45958d9d08fe105c9408329143625ec6cb83eb0de218bc93291a2983336746228d3d08822ca407689431f4a028c3b88cdd188a1cc429f94c6980f358c1d284ab0926301a4fac81b13e9301e1268d63074a046c255846b08da30161f59451242530068088fb5023a41625ffc06b258d0c0e08b855a860306240c6820b01de0c0c1ad86b90602210a5fdc11b04512fd63978d2497e7224c07a88c306a92f6e0c9840897ab484c5e9c47307d525fe345897e9773019ca184bb7800e0a3a5d2c087011230aa5cec11b0455250e35484a112852e3e66e8bed081a34f2594cb291a792e361f2833e96d70d94a7f8c86814b096405283df104124fe49f83ea969f1d4441044c787e60fbc37d846b098e1da21e4c67907912d0e38c82f4966f1c942c549f3911a03d44f9865303fd2cd619287510ea649d46c54aab88fe0a543a78aaa951748440c346158f9618524a1c943151626223b9ccd304d634c2181c3030ee60d6a595c819102e3672594cc4504d6337257cccc501ea2f5257bc23b07e52bd623583ea95bf2074184847e93e7076444688bd13e6238a569c067013d27c607089f095a3126c567c6a5248d2a7642588ba8227044c54e4ac5891a07fa088c1e1077a481a086c111021903760bc80dc9587414ca77914492c303d42468960957f22e44434ab581de0a52559cb5906ca34aa558cb4506ca3332556c26b16592aae087830e95531efc1f74aa1917a220254fc17502f2008a54ec10f0045250e14b894300e20a52545cf63128601d41054a89832e0732540c2fb08fd29f6239847901fd286e23983ec821b043401149f99a6e06545dd49f787da0fbc024826293eb481c90b83bf0dad27ce1aa83fd03f127c634781f492f71f5c4bd49ef86ee27741bd40ffa42e03fc23f49e9808a4d224eec07126a9276e12682f293b30efc23f49d596fa0d946c049d38d7e1aec3f149c198620d9459649bf87ae4cb24ddc04709b926e63d186d6936f1a9441649b580ce0a524d9d237197126a6035828e934f0c14002920b0679269619f83d708fd262635484a1106925fe0bd81f492fb0bec1ab497b8fa61b5a2f5c5eb0bca19ac0f8857092f3248c13c49618d2a07fa206c0f50819257e24c847e92a30114a33494f833a252e34a81fc928f05ec07081f4927f11cc1a14931877650fa494c24d05f1247e0438c468c2f1a3430b42838a020a0a193c6fd064d01563758054920f1a54a8b49058906504247bc06f273923ce01c9268919300dca3b43b982b6506a0edc05d2809054e0ed8152846308c41dc489b890a177a0a3c1471191219e032903c90b71bbc840483b8a1a4d0a3e4c0370f911e9e30692608f330a9c9f2473f80c6247a2b6c6a70ad9066e1f0819a82671bf4099470d809a5152383c69110451b8617291648d6f14e4a0146b580f24b4a359c04d25c519be24a927b278620c230bc567245d177e33e95128b7f09f496d459b8d3652fa193c4d50d1e0c9a2c3c67b29fd)) (q (ReplayFast.packedGroup 6 0x232a037c06f0355072e24288811166079c0e5831e852312141f683ef0476058414845c98896021c0e945a784e624aa148ce0703cd072e0b08af6810b2e7408d8e09102e021424a828d242e1a4c042811b1c12088c14686a900e2072c0628817092a485c3dd811b16d6205c00e800f0522484453080e30d1a207c0b68a570ea63ff20e5c817092a485c4f18b6a810b2e2470489df0f761ea40388cdf010a383c64d40f18cf605b431985c8810b124c03880ef01e603c464d83c72862062470580c5090a0bf41c28887110a22e443d8913064a0c7c3738d950cf608b40b686330396171404380850966169c49e4e09970e33746ce83711c2a0e340628e1b1c1222f417e849301da385c3b8835b06b212241348db31a79386e24986a901de082c70bc49303be206490b8a6f031201c408d84ab01da105c1d687770ef61e7414b86d70dfe1ef43788d9305ea05b42c3863300fa221443d81ca9c2b01c464c4e138896074249ec93d0491384635181a70415309e39287de93fb122469f469393222daa0ffc48d111a22f40ff835b0d26309a4efc9df13fa1eec5f78b8901ea383e1c28d950cf647ea705c5871b2927ce4f98d3e940312142c389d493fb27f45008cdf16d7301ca6e49df8f721ecc3dd80711672278c4ef8b9f18a6323407a848d0cf60e3464d84951c1607fc447889310e2230c3528495248e19bc3b8927506b611845b54e0b8d26301c9234e0990d2049a703cabf063d0ade15b914a9c0b12542554dfd891a2fba6f6cc99018a2e1a6f5cb89018a326a6f4cfa51f320adc7d54de78cda197c2f34de19bc20e141c48bfc9bc330241c78c529baf334c31981d293eb193c09ec9110b8901c6038813d1476375c34881dd023608a46f0875913e9378609e91111bad26fe38b89be9baf01c45ce4da98f9a313e2d28c4b8d2a14a2603c7771bad30168fb812a977349cc0e94b2b8cf62caa5c6d3870b15271e4e3911b29363eda4e3c9c7055a0ae48844b37904a355a595c16d03d527d64568d64928b11cc1ef833e915b205c20b80ed0d521c7c545489f889630822f0c3e9067607d212dc491095501c603883a508a6046c255824d08a60e94235846d09263012052d40d095501c609e807104b60292181c817134a0cfc33083e5104d096e248811b051a227c08d822307361244226830316561c8c12d40a5814a04f44128c3906d230c433c80710c66113460d8c090872046c252828d113e088c596816d018e07a4443888510de21ec0e68189032e30fc351820b077303bc183c38d024d029603884a9115a01c4226813d102e046c653828d242e227c11180a5082e03b4354871f060e0ee4007800b000e19bc3e881b10cb50ee608d8223105e0ee42f0465b8afe0a522f0c39524410c1e65388210bc20c1c3d9830912b5029609e8071115a046c146889f194e1134052949d252a196a44fc8170d221c1c4a291108cb70e5469f811b051a04f440b8311078e088c66f865b04d60f5c884914b113e0ae41dc80070495227e4fa8d3e8cb70c441e3811b10420c1c1f2889e814b046c03888ad051a04f42268817014a53bc147800700ea0c1c32d86910e0e25161f383db274e07d232dc11b2862088a183c369222220841f28306814b046c03888ad051a04f4226881706220f1c32d875907ae029419989450d221c1c1f381f4928b046c1118cdf010e2cdc4a28007049634fa59bcda91a7d251608d83b9a83e2ee404d40a5827a205c08d828d242e329c1b4839508fe0cf41df83db0e0e208c32c865d128a12dc36b87250e360ee405280871f6e1fc47dd43b98236088c07292bf0022082c27a83b8928b04f41b48cdf067a0c441e38945113f001c44f8d3e928b046c95f858a87af0f5c6d2465b827a205c456811b00e20a3490b8ca706d220941ca844d2222208491785e10f521ecc1f2865b0cb2197433b8309068a0c1c05a803b001e1b5c4a280871f6e271e7cd82a11f4525161ca811b26a21c6c2c580ef128a1894093886b122236545c48d99127f05b490648ad894a01c22f0cb8d104101c603882c3892209661cd84aa814b09646034071827a046c0388495095620941b48ca7070202944e589c7187230c433c82c304462cb40b680c71ba618cc443888510de21ec09380ef052a06246ed81cd065b111460d42c386d2205c6f340a5827a01c46538825092a12ac40b8de903be083c20b9217014a0eec56f8dfd12f60a46007802102fd029624a84ab041e329c417881703be485c412811b1286112c0438291077e02946f6820f0d5226d42f7937f013624fc007866e852311fc6fe83290bde37b2038cc471bd6124c0ef8291027a205c10782c3077611fc194832d07da48bc3d986590cba0eec0ef8adf0bc21f3c0388de10406162a2f0c3bb085e36cc10181a70bc22cdc3ee42c3827a20940ef88170236337c1618c4f189634fa161c44b070226a405185ef1bfa0ed469f848904d6426c161873122a50b0e03e872d0a820b0c8a888ad037637fe46c84049bfb11fc19483ea8bdf17bc01e801302fd37b67ce8fc305423e926f5c2911bd304f440b811b06d2129c1118de783ba1a4438391110eb20ce449b83e103e90a461488493095537863918780852312ac2478d3f19be0e541358bef08820a448a24ddb8d4a491c418877712f5375e3bd9506994f1ee43af88208887) (q (ReplayFast.packedGroup 6 0xeec50082070f721da42178db3102e11fc18592170046541c0d4871924ca15342c68ba51ae2096e7e0880b1fb9081e2638826833f124408d828d102e0eec23f8a01242e088c12d839f06be0d8c1b088251b6610bc7088207033e0f841de86c70d761c942db8d37102e48bc33a85450ed10f864198af6877b003ca8383ef00920fb20d9c03d05dd03760f88554817f02142488dd700e2046c255839f017e11cc06e88230e0e208432c865d0d1a088c07480af022e277419687470a39037605f83bd077e02142488dd709560e7c3dc83e101ba1a44107911103ea15ac038811b0ed206cc36287df01ce4d540d5832d1a7e247c6d840e78022001c07340dd80e237ac04284911bae12ac1cf80bf07c2209406e832d13ee3fda06ecdd7010a1244255839f017e0efc3dc8147065a375c038811b24ea383c07480af252a24bc80e87f1204902fe04284911bae12ac1cf8071017e131c41040bf810a12446eb84ab02360a3440b847f06c20d8c1858a01073e485c03886110d22083c8888751126e02fc06e81f502ea34fc5f78545023629dc6238023010e064c39894f90b1a06bc05187411f29184604284911bae12ac1cf811b051a205c23f836106c6280441282231c1e207c49b856d0d4e15142c586750c220572707c32d1bae01c408d927501d202bc8108785203d382e3dd8689104d14763b4851d0f7240743fe9022817f155495980bf08fd17be7b985ef13ee3fd2704c4451a3935c631a86331ae12e3668e8441184127765c6837e86cf077c24b841906ce27741af4e0783be20649b980ec9bc303240954cc5998a16349d24c85816a32126ebcc510109363e25e855898a348dc6ce4ba5974a021c6284cd7832e064c5f34c8582c207d263ec6cd0d8a1f8a5f9c87b11212e3e2a4931e865b112c1964b4fa2de444c18e900c95ef0fac49e82628ecf1bec3b34a01903a4d123bcc7790efa1b5a0d1c1a3033e008a4ecc25b0109251e40d89d891eb0e541c98bfc851f0dec1ba872326a9072e3439254815f280459c80c7190d02a60579462810b046c0e58817010a02a40ee8229051e12843b9d21704950c7e3198d8e851f02146b2424b8d22077488888ad0e8e03b2054cb9d010b072c40b808500e2046c252828d04961a44888870707ce0f6c05481f48497072c042882502360a3440b84a5242e01c422984a9089a10e41118947051e250c076841704962ab43b98087165a306c18f88f5169d2ab634692750eae22b2147c071010a10e422981cb104a251c48f811b193620942298de1051a12a4252844d102e1dcc346927510461d5c1ed847f061e02b40048011015e0a3c04d8c851ee634fc0628aac8ee7378408d80e914023dcc3b985ef165a30e40b68ff49403031496a47739ee626a42f7900b1fea09ac3b9816d16b1251e5a28c531812334c043816d0b0e49cc6eb41cb928e072c4ffc20f1ac527ee4da809c81bb1a3c06e41cb810a01c408d822908a611346f08cdd19320bf45f6848d0395251e042811b044636741158453089a12a466e8d3d082e03b42508c2b00e2021447a8c45010e251a47ac71f1bc2077c40c84a1242e046c1f383db0f3a492423f942f0e9e0c3c493800900220074057809b0dae0a5464287bd0de24f64306826b0a862cb461c8ba502da3e0a125c3c718a6319c5fe808711ea251c1f2824a93ef2e240b68d9493df18bc66b49e38f9a4faa4efc88d117a07e41aa818904d210b24afc7bb259d24ae448886190f607322aac93d267a0faa042c08503ba24ac40c85550d22444443084a101da485c3a388ac927b0fac37f83ee8aab15546b1492b8aaa3592465c077036123161dd895e90c32fec2aac08503ba218440b86910e0e155424a9217102e4e6c5b54555810a083c5f7807119be0e3443080850e0e1ecc88886f70d22209440b820f03ba046c46284ab242e0eb42aa83bb1fd602b43a5830f03ea004400e86d7050a36cc21787db25b115566fe80f5044e34fc449889103261114437887b1b2a18cc0e681610aa9231607a811b091e34fc2538c7c90c302141078d9d092a12ac1c08e1519ba0bf45f680f5091a1a9493d877106b6231444a8961171e4a046cb46938d2a18ac4f7455583ea02d409344c787da1bec4fb44c1810e31121e4c2f105f201ac91f4227881a34fa0e5cbed171e2ca45f94199891632aa054c0ad08fd021608d822b01522d140388b39070a072c042811b104a20844118b7d0ea219643468b7701920f2424a927b098e12ac9c78747075a1da412a83ed07760ef45ac848903322c8c4a1822705e90f265c480a9973a01c4054838d0396021408d88251042208c3a886590cee1a3418f8c87018e326c24a927b098e12ac3a3938f02c20eb43b48dd304aa221c1f6886f0776049c09580f500fa2e7c4a182f4833303d41e440a980e2314c1c980c5090a27fc4fd81cb010a0f1c08d88251042208c66987510cee1a342c38ccd1102221c43788b9120611d42ab812b0aaa0c9419186550152014c01584c108ce08ec1f983ed02c211ac1dd84ab19560eb414c82491132218441b81010332054a18fc485018a0e1417e8a0105232afc19241cb970e075c042807119ba0e3464c8ded090a0bf414881cb076a0efc1dd888d117a34f424484451b3a238c5c78f0501da105c3ff87710e3e3bd41ad87e30c1a2ad2138c27304e2) (ReplayFast.packedGroup 6 0x1556241816b0aaa241207cc449090615344a186a903be075c24a8819062201c405a80f9110a22244688a6914da337469e816b09120edc1e883d304761bac3d787ab1b2620d417d833308d220547518edd0b4e1d5241ac68708fe0cfc2b182730ce90d6624680f5111a22f44b081f91b2e06243ec8433106a09a43b883589503010c0be49fda5e61f0a4eecb51018e33fa4eac6d300420f124e4c019001603924e2c01901c9270624183651b1103e624180f8929f120c32e89d481bf1a1c4b080df1b31218e925928c90c305bc5be446588ca2e72178c233046a0bc241ec57f286111d6249846788ae12aa232cc4708ca01c468844659712014c17f8d9d0892120c1b48d8b1a7e0d941db816b110a23441e987a90f5e03cc6ca436182e60d8213bc27700861f0ca1842ff80a6055e1d28848815f075c05a804303ce05f444081571502238a029c0af246e014c64d424190e2079a029c0531739040621f8d3e80a702bc029810082cf1e743ef4101a46e2e22029c11b00a6088a079c6891045014e1c980af00e2014c91b8d1080a7046c07980af10c203a40299237073e03146f7848508ca253a029c1f7018a12141a389c9138a30c44e0867d0ea62204443847510de22e44818de106460c942ab80530482119c17f8655020215b44318189107a059c0a9494f83ae12441cf8849095610e469f856d022e0edc0c4894f13b32364471840505f609a41ba486183be124440b9217155a1244062848500e21a3441187a9188e34441cf8849095634fc21c83b702d60d840f34849891e2182057c0af06e1210e3d587ad0d7110863d783d286a31c6c36b40af973a108459c807118be120c07989dd03be205c2499217155a321c1b2888710de22040eb8c53023603a405780ed082e1c7c354838d024e04ac0778295052e1ddc545816b01121a240c08ff31bc60d3c1a8857b11c63fe41db93de884303cc4ee81df102e124c90b8aad015e03b43b8807113b212042108439108630245a28ab1199a11441c98887110a1d4c655884911a205ac1db87970ffa0f4a421c07101e627740ef88170926485c55680af13b2108421c8481082e1f2c0768771070a0bf455f8b2d13fa1144a658b5911660edc24488bd11b2210c2044abf85fa0e1403880af13b2046c07484a9166927665a88c9f13be33fc24285dfa9962afc2ef44218236124c07989dd09560eb41c081df102e485c55680af01da1dc420b807109022b0c5a28ab1199a27644438753195621bc45c8849064637841928797047601f417d872d08412b0e24980f313ba046c0ef8817242e2ab407480af01da105c38f8071158626443bb81870d122df40c0816f08923fda561c2fd092612ac1c0811b03be205c90b8aad01d202bc038848102d611240f38ac31fed27764ee8c9a966b05ac24281e71fea2b0e443818111721a24a7b832493bb27745c44ab591a221d24fec7510ea649d45bb49dd81e6337c0628071070a344417e89dc93ef27f466f49d9876e10f40b581e7110a23441e987a910461a344ec446588ca277624289dc93bf1d443a9927519fd27760b581e7110e22e459a49d981d21a240c08ff692bf03dc6cb486188a212aa2d8c0e920190d6e24588d9111a10140fc826901de0dd2079c0f306e10c06430888481e703cc5ce42738b6216bc1e240a986de02a2079c95f1a7a2e1c6f68c9900e2343c24183b702d610fc0f3888511a20f4412083d30f561eb444088d9117a124c0798c5119b903ce1c98a6d14d20bf42448d9d0d5203b420b87710f960d6c1ab840901e609cc180495f970e37b42498c99072601c4687848302d611240f38887110a21bc43d8d9d024e1aa494080ef0416365c0c4862f0399253e44080f8923f0224095484383122ad41ad45fd8c4e07321aec87f11a905c60b3817110850c4e189846884b31bdc5cd420180e208046878b87193237b4241816b03ce221c437950484030d74100848f04b10d8e457886c86bb080403881a906e2343c5c384c1088e05ac6ce9281082e365c3e5862f03a621dc43c887d122e21c443789050c8e19242fe818906c50d661ae846506b123d637a83448d4f12344ef465d890619ec0b981ea8c23122c4a74201840231122f7cc13087a306a100c11b04560804038849109560e6c6878b871a7a32646f683b70876120c11e816b0aaa079a100c11b040208aa125c04d28e1080669e80711a1e10ec66e83890496129c08d820109823062100ccdd071208046ce424b965233742558ac30926092a2aac88511a20f4228ec19d0d2a1024a5481fc898f11042238ce4877b1bc43e04363852a03bc0944361a3fa0f4a1afc00b0026026a100c0711a1e34f45948bed076e0802185c341067e0114a27428d99ba092e07a8bec83530e341ca8c08817f006c00680e4810b18cc0e6407180e2375c05f81dd102e021408d8229093a485c1258d64833f1d242c540bf973a01c66eb80850236124405f828d033e1c1c1ed8a011bae1a4438383e703ea44443dc80710ad61da20cfc085246e01c405f84531bae209447a84a90352311c043819e8353046c6eb807101d215ac93a419f823637ac2f740bf810a48dc05f4179a036202480e40dd800e05fa05fc085092248a405f83bb1bae01c4042819f12be1a44248811b051a205c06e81f502f205d44ec835f222236cca0f8a770922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108c0ad4371889233ba05dd44f04ca1bec4104053823608ac08d8223017602ac24a84ab00a60a64038841701da11d420e865a8177046c11584a90175080600c8013023103f690889b90ce902ee05d80ab01fa0cdc5ce8053053201c424a8201245e208432c86890dfe1f9441840fd81fa0dc2138cb23175e2eec1388be08817123407a840a86df537405542ff84c2007408c40fd80a60a64055841701da03f45ce80ab00a60a6403880bb04020bfc344818b0302112c1b583c316a205b4682436ba13642ac150909281fb4ed407e435d92ba1bfc4ad43558d4a15ec93d40bb81762e72162d1191012446a0c5c495105e1bc43778820817702ec1b8415b82b608fa05dc11b015601c40298299017611d408d80ab053248dc1d640bb81da105c0ef8495058a12ac0c580ba858b1aa40768417075a0dac7038423041508fe3d283c48323122c28e418b9032104c20e847f06de0a5205dc8190826107455540ad83ae076459140ab8ac62fec2b180ad0eaa0d746ce83691b1644443a887070d22205c0ee8bef188e0e545398a7700e23444043844701760c141cd849108fe10341da80b501b604ac43488731266062c69f83c101561cc41aa418b83260d6a05dc0711a22311c223808717de0e545388a7519be37f407a84d302521944323886910d621b444688e510f622bc0fc85510aae06440c58033016a02ec41b81f511de05840e984470e6218cc31a82c5047e13221aec755015a36746238c9b00e2344422380870e0e1ea4348823d09020e541ae80b503ea05841ea88d311aa22c443f82c51012074a3aac3710ac735941078563015a311c1ca80711a222e242418d9d06d2362c1b280c7110e21bca8145639aca083c0388d11015a311c64d8deb06bb08f41ca8087088e0d72232c0c7180a0d92206c1f529b20cf21e4c0f509a50f0e0b5886086c71cec4e34361a512536c410435d86ba0c8c45d884b2a090d763c782c506c654121aac7710f2d0806100805284e30edc13940ad853202b203dc4f700f5090e7da8fb70a0a3eca113c68b263d039e073886483371c9494b41659122237406140df891634fa061c3b7087a2f6a05cc6bb0df60f22056cd9d08ca2fec02991110e0e1a4440b8071015a0e943ac884901720e9437b81dd09220c1490b836108fe1e8436b82810ef2487205cc07113ee34fc68883b70892337c5f780f50326089c449889110de21ec46e8307081202d40fa81610fe60732056c7070f5244443488071023602b405c8491073e12ac21c80c3193634445f78d3f09020edc0c980df1b2a18cc0b781cd02030d741e940df94ee1d5c40b81dd242e1bdc3d486910f6249f414080df05f61de41bb40df80e2344469f83b717de122c0ec848103ba037c0fa816107a6233444688e30ca649fa06fcd3f17de064c0388d11076e122c0ec848107261d4405a856323b6398c98f81ae81871bdc0ee87690e8e0c34500837b0336490c0fa800b259502e605691110ea21c1c3d48d3f13ee01c464d8d1114e229d466f8bef02020e4c24082fd076e076407a840d13e6223c44988b3119a20fc46194cb06420f4c409881506aa030c05c824302ca09c2056d1110ea21c1c348881700e2123c4248381073e02b464d8d1119be2fbc24082fd01ea037c6c580c9060e2a7419240df80e23444224848103ba03dc06f8d99111e22443178195116a21eca658c85039902b637b81dd0f8a1b341e180ad08fd1bae21e83d2815b02b418781f5001200640c1446580a6083c6b244219b121d4c64c436193aa11fa13bc38d197109ce24183610cb9063600d8015023102be250827680a72e7423292370236088c057846500a601c417f86770d12063461c8b2d182619740b98483110a2344489827318360edc21f8420877310f42044273a50230fc3d7920c831b0bfc344841701da125403883a5030206345be8b51168a05bc5be8633071a428c320860d1079063624a83a5095610e417f86890cee0da4038818d193e2774682863302da07a4443888510de21ec0e6818907720a520c6c495074a12ac21c884905fe1a241b48483129e05ac44288d1031a32ac66983b70841063617f8689074a05ac1b4894f092a12ac21c88491032077c90b827303190bfe24a82779032077c90b922f0eb222b2139c3b70912120c20b87cb1102221c44288d910de234420483d303121ea43d78295104603bc3448d81018e0c1a0c6c48301da077c5598d2b02d6221c44280c7071a21bc43d812701de0a543bb8189115a073434486331a61054e46d8871120902be622846500a60bfc0578b8681f31ebc6c940af86e202bc05bc38d19b902be0388d0f01f2250c1d28483089227044408887110a21bc4688a6914da337469e816b09120edc1e883d304761eac3d680af016e0bec19e40af9b12031c0ef81d7092a2064038815311c602bc84c834f060d054e13b8e3881f301c46878943074a1aa40ef8495103201c4241844901f229a45368cdd1a7a05ac24483b704e60bec37583d30f5e1eac3d68d93016e21dc4af80c18c5e2a2205bc48903ae238c32b88151bde3a8c05b80c104e206340a946eb8906075c46688d511c622243268904851305ac24181d70aaa0f443268ab484e734f41db844906820cf423f87610476093c2aa86770cf6364c375827305124a8c2f646eb8f421f022d3d1fd1209) (ReplayFast.packedGroup 6 0x211c2518d990d3e01ec184823b1b2a060431987af214620440e685c509de06243e585a30c4908ee34f828d0b5a0c843ed84f5031217f430d407ba42e11fc19e8411025e01ea029c10b00a506a633094f7010106665c480851b3a0d8405580f90906311c64d823d244605ac0d481990dde337c39d810b04e102ee40b823b017601140d48555000e0cc41da804f08fd0c8634f828d0b5a1f6c27a862480f70cf419f813f0ea2020423f83c1081e01ec069428d8d1249f4411427185161df41bc41a982d6120c410922f0f5219dc2d383d483330e0c17e909103021a2491788230ea21ea445b83208157053c07c408583520eac10c8085089221242228ce4810b06a410983ab01561a9424a88310f9649ec3bd8777246e02145088a0d175e327c5a8848d109233940c98d0f030e1a24682816d02a718cc061c1cd10ee21e446c88710812117c59540858352084c1d580ab0d4a1254418927b0ef61ddc91b884902a609c4042848d033102163e5828d132226345ac81870326030c34488e116fa0f0c43f8084851b1f2c146834f876e030c46c81f2851b120c3e58a251442061c0b586770d1207ac69888850c661ebc42388110b2a2fd2138c9ab135a061c3448be10f5e09c20a9c7cb17da2e1c69e8cdd0912030c0a988e10c8e225493f415382a6030a13bcb871b2e09ce0b582298c5e065449584a2835302ac352927b0ef61ddc00c81a912d212544188819045106a6352927b0eee1dec0d48ae115aa10f41078ad515061a9493d87770ef606a457083b712da25a424a8831162a061c3448b0904b31ebc13941a988a225a424a8831103221240d48229844608060378b148353077c56a844912d20e941078ab7150605ac58a88ad155a1a2458180e90302032c7fb40ab9a2202ac0d4843908a203e41098bef040208645c442019a7e0edc06f81d90326120c6ce81f3111a236493f81f9080a194c47182fb069e337c248835a83e7220446681f2835302ac0d480f91b3a34442558491090e084c10c8b8917de337c69f816b087a0edc0c98201070e326c1b48d8b0cfa2414440888d11b251040fc4201a13e27f486c41f3890605ac48283d30cee1ea441141a98156212207cc019162d02ae00c83ab162d006608d8481045201c400c4053860a11fc2078374803302ac24a8019246e03e440c805303ba485c352883124f61ddc3bd806f0f961dc40d48481051a2fb469e853519b905de26385ee81f302ac40c8053092a077490b86a5106249ec3bb877b00de1dc400c92370352120494080f90956104c23f82fb17da0a3466e8d97091a537c48340f9895202ac352881900a612540ee9217106249ec3bb877b00de006407e80f880df077403740fd8896112460940f989020064055923725021a9424a81a917da130466e8d97032a0d64317887703a102de0ca8dac8033006402981dd0156206491b86a504ee49ec24a87770ef6485c418806f016d00662408bfb0156125400c841e8153335c4fc40198156206402981dd092a485c352927b0e3e1ddc00c806f8d222a2a00cc481015648dc14684810032014c42480ab092a12ac22992370d4a49ec3bb871f01520c4421c829903ba206408d80fd02ee17c43e881f301f2417c10083dd0b1201bc17f865b229a460487086d904a211fc0308715223e4a142768fb911f600ac43141f381561a9493d881900a607743458575263d05de240817681fb07743ce80fd0ede4b741de823f0b5a16e434586750b02161482d905720aa412c28088f28153014c05584951032077490b80a90d221c1c888879d0dee1342054c019015612542558453109202a20bbc1771a7905962458164815302ac24a8053095612040ee811b246e1a94054927b03e61dbc07c828d20bd07ce05592370902014c0ee8819051a1c7c0f9905f0ffa1ffc82d905926ee410412c905d0dde487a12cc4211a7a03dc66b41f3a492096407b842120b900660f980190156125420f80ab00a6077434891110e0e1bdc40c8495242e1e74268c6a51032484433740199ac60064055836f892a107a00cc019246e02aa11fc6ff0f8105de6878d9729ea2fb207ec79d0f821aec92440f981f2343a00cc481023608a425483a50ac601c400c836f02ee03f411f87550c721dbc3b990630ffa419a07ec17701fa08fe39b92df0a7613420bbc481051903f6055882900a61d54320868b03ba02ac40c80fd1002202c83f82590b9a41f433a8545084103f683187fd20ce09643c790648033014c055849500e20e942b184811032046c07e836f10521c7c28e801902ee486414684d082ef120414687548033077430286450d1619d43a6854b061e11fc11f8177003207d228ec7e3272a1e5a07ec05301561254038881903ba485c08d92810fae1f4c321836f105214743cb87390d7a03f2268c4d11002203483c44d1a0c21ffc83340fd83ba16842ba868f0cea03f42db84d10de21bbc2f547978c8612043aa8af90e5e18d48d187738892343a3aac75520c620248304755901a4b5a2b1c4810236158c114465b88a2114c1e242ff831a0bfc36b456381561a942bf927a8aaf019c62e809c82c708040b141f382361204114406f840201ba00cc00b003207740f940a9892a206410086a524f620c405492c88a3b00641e08f668903014c05589ff08eb12840ee88190ee5108e20e845482b7)) (q (ReplayFast.packedGroup 6 0x11c439083771ea20d2c65284f30a5632a479e85f7038e39ec04b8e4e8a4312dc75c8efb103a11ec338881b08fa199c238865f08ee08cc380852103361b5c7ac842f0e420fe41bb8f510696329241bc837107f207423d8471103220fc3c58f030e4249143c0483f896e2074338881b08fa199c32f8233107e066c36b87210f161fe47b748478f163d7241fc6fb0dfe1e444028f60906f20dc4058ef11d5215fc9e78e18907b1fac78348378f16202c781483591d63bfa414ceb51daa1e6471148159e5a3c542818dcc8dbb1b7c36e8f2090271c5414d81db1246033a3f2c319200d180e35686028f5b1bf42f747ab8ea62c123d0c0630bf213b23cbc573263d1df60b6830116551dce24a88308d7b064c93f843d125510c69c387cf04be125c2ad845b08611a3e01686e5099119de034945282c7076caa1885f114d04ee09d820302c519be1fa93408cd7009c15293aa8cc7015c152808e8cb70cd44f446578e2a4ab2329d28f09d9193634b94808c03119c25540dd802603722fec46d095517be33f863723fd17aea888765103a4ea2141c67d1ba5015602c8282806b00d402a447988f200143a883408bbf1a0ca7345cd868e531a2dbc07729d916ae30584ee8b530fb4a4b83ea84d308c4828907706964162118c269046245222c2c48503d916062428c748ac708d49ee45558bb20fba294c0f51589147634f861c8333198c0cc44ef80ee13ea268c011000e038a263c7290dad11a660084691efa048c7f643218ade0c82260d2410c3510462078fcd08223f721e8c3d10bd9120635d84fa88d70de41874469823e04847bb446788d60fb221dd3790b1505660ac817e883f08cc20f44218d22209a15fc2bf19950d861df836087bb077c46242bf9b3e0aec15f8efa84e30f74138440f881e46fc28191cc883f08dc19f4413881e3f34208c5011fa9103e284850f236910263a88004880f1bc437a83ec880b2da46aa80c715e50fce87291ab080645421eecdcf07ba0a9c15e8fa487bb373c7d582a31f850f560bf8af6852f0a5c30d42f5846608d417a435984660d621e8d24f07e50f0e26c800d0dad0f063088a36877b0eec24d842c876b010426c436b8f7a0fb21b0c7b525750d6e004800702310d6611a82ee86af21c444d434f8df21352190c6f913750ad6036803f013d0a2601f8ad284ef20641dd942284e709cc144827705420ae46f4428984e60b041558de884ef3e74156910a84e709cc13b829d056a37a213bd153053e3f0a139d129221e0aa47cf427184e245148a582c11f4509c61388fb705563eba138c2ad055245b2137c0c7166509b62d6931f0ae61872134c34d06924572118c353230d080636386bb0f7d07ce808831d22310666335858a82ef24f45544103a1ba3ed40db90a281fb022428940f9888a2b6a05dd0611f82047480d40858d1248ba03dc0cb0ea6177a029c08500a648dc352849524f620c43bb877b0176084c03d80fd18be03e410c8b5081fb304c64f838b175e12541d484ab08ae1cc4940841d1a12065486f818b1a1d03e61098baf246e327c2468c13141a2844352927b0ef61ddc3b884951062121407c8ce504d602ac45f88b51a1e277c0c394cb0d1a032c67f40f9892a20c43e5927b0ee20fd49408d090d2a0bf424281d9091a304c07e81950c5e128c29488931122225432b85ab0b52230c43d891b08d208c405581d10c0223ec136826f011a13a203dc08500a648dc352927b0eee1dec05d821900a648dc042849501f21a9493d87770ef602ec03d83a908cd01ee0428053246e1a9493d87770ef602ec10980f9092a20c43e5810308ae05dc615819903e601ec66e41f3892a20c440c81a906c2062c90b8a8b0d1206041e1836a80f712345c38d3d00f63262081c17717222cb460d8c09188a12241a740f9810a014c91b86a524f61ddc3bd80bb0432014c3529281010a48dc93d87770ef602ec10984951062206408183a901fa03e410081f30352062c90b8a8b0d1206041e186410e62429485e838b13dd08ee24684a2840303e44d589ad16462e9c1c5873102d62fb40c5828d03024292081c08500a648dc352927b0eee1dec05d8213092a20c40819281103203f40cc81f303520d840c5921715161a240c083c30c821cc484a90bd047a324c3148c8c83e709dc2468cdc833326ac4d68b23173e08f45f6873102d60d840c5828d03024252081d28101f32e445968c09187e12345c880fd04e502ae1c180aa817712544188819003225a4100801915462b1c56a849510621f2c54180bb15c210ec1db8489080e236c438896d12d21974584828d162902ee940801915462b543988b0f150625b44b4816b0c5e2c540c5828d0302190485e40ad8e0e040c888405380a6086407c405380a63442055c2fd06ad014e02980f90426021405d8c4717122fbc69f80df087602ac0cc83b7032602b4202419984d209ac66f849102164a62056c8d903e63672055cc47193608f469f83b70876084c5f780df1712120c05680ab0922042c0b5819307a21554466864d13b102ee02980f9010a0ea41d180ab93ee05dc6238b891936337c69f807b847a0bf41db828880a73444029808501f9014e5c48d9d03320da4055848f0956205c07c8213010a311c0d4921700a629dc5f78d8b19be05ac398867d1bfa0e2c48280bb11022214446887b1226) (q (ReplayFast.packedGroup 6 0x206c40b85d90f8e0fa40e18e58866f072475a42f783923ca2165c1c31c8d09d603082751dda04b41658ef10e361c8417b83371df5080640b87eb09863c1c2ec8200859709d4776812d00c236f414c84df05963bec16f87190e6a1c5c7648f09281620dc45488ff26b23bdc2ec87e91e0d0b2e030872d05960bda13ac06104ea0bdc77d82cb85c21e3c77f427580c236f413a8ef10a063aa414c82df1d920b2c38b86da85973b24754829905961b6ea218f0285970a64123c81d10321e041a3824684eb207440d8233096e09d477d86f506a109d604b806104ea3c2425b872d05ee0b2c39083379e061e0c1708efe8597207440d82330dae095419b42759036206430c87250fb9025e2388477085a025c16f82751df60b2c784881b10320b8449788631dfd0b2e03082751b7a39ac04b82df1df60b2c3f58f07253606dc71f43379036205c3f5823f1e0d0b2e04b82df04ea3bec75482991cd64bbc452922d00c236f419b83351dfe37cc36d8eed059613f4288940b1dee176441e42cb8f960b2c2bd88638f063c0a36dc0270db654da13ac09705be09d443187130ff209d2170c81d102e0b8243fcf291e223d0c390812c90c70b7c03087f91b99218640e88170f063744170c3370ecd09d604b82df08ee11c421680611036206413a82e1184e3772170c8610e4a0b82430c4b7103a206c40c82330dae1bfc38988630fce18244304863900a3dc2430c81b0cce206433687df0c3d1c4e0de8e7a84eb11dc238842d00c209d438948358a12143c78647139036206438987df1bb91c4e0de881b10321f7c742427580c209d46da81bd1cbd09d603082750e3e3774170c1bd1d0909d60308f8b012e0b7c23b8471085a2064395827507ee36bc73d87e11ce6142435d87031036199c40b866d0be2187427588fb245a201474187bf0bb216e473786df269509d638182df00c20a64333866d04f222a447f82750be21874170806109d613f438985091cf620540dc940b0f43176c727471389fa01846e68daf0a0206e46e08dab0bb6502a170ce73037a3712133c1bd1b99094679e85091b91025e23b8471085a018414c847b0cce205c33682f7012e094438187170e360ddc31282671e123b147748e851ede0fdc1a58cac84cf3e2c2388477085a099c170853788f611c41bb88191da23ac479a84f387f20d2c65742e188f611c41bb881905c2397c1fd85f91a750b8640c871307f222a447f87a11d0232bc1a58e6484cf11ec238837708ee10b47648ea91cd63bc478184030bf22182128c23308ee11c4216806105ee1bd404b881d103604b436b82f704ce12dc23b8471085a14ec12882e109e614866ee8f390a063c92279c81914520fe42018e6a85c336d475885031d590b2e7548e6b1de22484784426788ee11c4216829904ce36f473581bf1ded099e333866d096e18941338e5f1d623ad476285f307f6287a133c4b7026a099c7428e77266a39ca133c81907ee28a2128c81914a104d609a8dc91e52140c7884135826a37042838f0c826b13fc2868dc4812f206c40c8c6480c3206c238881908ee0b2c16e82e100c204d4279842d012e309c128847708e210b433388190cda18743f0425189fa00fc23b93cd0a421c04a0585370bb60fbc13393cd0a42176c29b84fd08f6218c41a875104a1218e4028e5703723a0a41bcea91e0614ac98a452188ee11c421685210a0239bc776881b102e206440287df1e421aec3df81b90bba390a290c47708e210b440d881710323bc473981b91c8e20143ef8f370d7617743df409789e604d403084fd05c20b2c04b8521106e218c43f87f91de121fe28087f91dd9218e79c85011e4920de333866d0c4a00fc23b87012816136429b85db07de099c4f888371e123a140dc8e58906f11dc1f78471085a1fe47548e6b1de238fc20185f919c605ac5ab45218a4220dc7944861869632a242fc80b0fe23c2241bc7f7101e3c22279c03f09e60182290c5051dee1fe47a444f389fa19da13ac8190fc109464a08340826b018409a84fd007e19da09ac2e505963ae41708efb1cf60fdc238847b05ba00fc03084fd08ee10b409a83751db2389c1a484ab194504d60338134812f018403684fd129901861728251012e0184796409784a20b9404b82cb27423ae2030c2e505960b7417082511db20a6404b88a31df63ae403085211cf50186030890b07ee4c54796827509e63d42128c29905960b741708097106e0942425c57f1e6919be30687dc8a573bc40328ea88a4300fc293867689871fe43fb8ef684a3228c7528ec926f6399440c87f91dd2203c76a93cd0c1a3b4433787e0812f0b8416e82e5102e23bc04b8ed91d92201477286ff0ff23ba44078ed50a6e3b3446b86df0b7213242ee80371c75025e47782e105ba0b2c1728299106e3bec75c80971e5a4c0417282cb05320b7417088371d7223bc04b8f2d048e0b947ac80971e5a0b2c75c8299103620641a58f5127be0fd4497412d903a206c11984b50e021b5a04bc2e505963ae417082dd103a11ec338847d0cce11c432f866d046612dc2908f15012e3d640cd93cd0db21bfc1288f3d0bca3d542dd9313098600cc2a68e03025a149c1ba8e270692330204bc2e505960b7417084b71df6207440d847108ee08cc3e5842f012e1b5c37f87ef1ea913ce1a485891c4d025e75c83f908f6) (ReplayFast.packedGroup 6 0x200c77b42dfa5a21b6a16ac163004e000c16482330e020804778805905ed080640e881b096e131a013c02702c7018400182cd1b9a0b244058dbc80b3000c16482c708ee14bc02c408f811e502a02cc0592815023e2ed8554804f137c00182c9058e0b3403084770402009c27e8507102a502c79e80598bb2176c1f785e2804f000c166820105923bec02c84df02c60b7c4808859011e009c70182d509e50b7e0b1812d0e064d6a0b1c003059a08041648efb00b2137c78a802d011e2144947805909d2139c38885f11eb20b7c389408f80060b1c1668ed905923bec047811b024604840e481c3037a380c7138f3d1c9e39ec10181628403000c19d812d0e4e0804402880f0ff23d242618f708403000c19d812d0e4e0b241008f088677000c16482c706761e54764433b8ffa000c19d805507d23d140de8e830ff23dc4215c60d012d0fa6001842b07d201540e181bd1c9638c43d387f91cb110ae40d8817047d0cee3fe8f210392070c0de8f111c8639bc2ee884485bf206c40c872708561f9a04bc81b103200a639387dc8007025c001802905c61ff476042db90362064039416990362064613402980c2025c014800305c603ee3fe8dd880e71c9430487dc8053000c03980290a12015c311402980e622949168003012e0b6c07d802905c605a47668ed510763b920b4c6dd02d200b428784c90f1618cc7a1857b1e5105a679088031e2100a640d881705be0cec01481690a363b4219dc8551e6e200c79441698052146c3c88f3080531c0423d865f0cda502c4a085e9068200a207dc003012e0b6c11982e301f612d40268701148e1acc3c8881d0ce211f4333865f1ec23cc40cd87eb019903ee04b82e300e622a442b88a5245a015c00182db103a205c07d84fd0a463b44786866b0f2200b43678dfb1e62153437d833b0ed903ee36e80fb0a1e52949a540fb8ffa3c82039c0570006025c16d829900e61444287850902d20b8c337825501f63b3478693150c8503ee25a805704661acc3cc93150e5615ec07d472b903a19c423e86670cbe3dac79a819b0fd63dba359c81d0ce211f4333865f1da23b940cd87eb1dd119be33785e31d9919be98a85e31e1a190e2bd8f1c8bc71acc1b6c04d08f619ba0b4ced5262a21fa039c0971036205c16f809705b6000c039836d0dba0a6402b93150f321c2c13c83f50c861fac395802d02d20e343318853245a178c9a5472b90362064792892f1e39190e7b5857f1c5d178e40b88190f5e359c2298d1286db0b8c3fe8ee485c7206c40b82de80e7000c04b82db00e61ff477287011036205c1f287c70bc6176471d81c51da90b7e1f2823e81f715fc70f40738532015c98a812d0e020134001809705c60b6c030881d1036205c3c880730e3e3d7452385671e861db440189db047e3daa039c79100ae4c543cc812d0e02207440b82df0e4203ec03980cc85bf04b439588551eb903ee3f5812d009a1cac929857f1c5e178c2ec8e0d038a20a2014c3e30d65000e001809705c601846e68eb905b63b6414c800180ae00a4796857b0afa3d44713870f262a0484454896710ae0002014d443279e0b7c7a84003812e0b8c0308dcd1d72015c16d8ed9053200a478a88150a1a3cf42bd8f5106964c5445392f70afa389c09080fb014e380c001925f1cf5000e00181f7036e393c0a2816383e254ea014c4fd012e0b8c0308dcd1d720b6c76c82990e0204b4a05924f0e0615343d0836d1e5a141c79e85db12820ac470180291e9a0c6c0b18e270f0e15fc7a8436da49e502c04b82e305b6197c336836d0d660f941f185e90c16163c32147a1812e0b8c0308dcd05b639ec41b8f2d06da1acc1f187a0906f13f4a0582e300c237342838f3d0bb61e860db8e4e8cdf0b54523834086db1c041b694a71c050db623d80b510aa0d0216fc57f1c4d09d60e28e4e848f13f49d28814812f091c41b8275012e207440d881904660db416f84b70dae1bfc7aa866f0c321f72337c7ef1eb10b7e123883706da04b475c806105323cb440a82df0a43206c40c87dd0fbe17c41fa883c86db0db441b82471d7209d404b829910320b7c3928f2d0a421f841fa93df09fa141ca3f8f3c811f3cb40308299011e13f440a85070386502c3d08f3c8a6f015c08e92628a431834279c1c91e790b7e41b824704ea1fd47ac424786da09d403082df048e1c6439a871709e611c425588171a9513ce23b8471085e08cc37a835109e6502c29085371e71148628385210bb21fd44008f708a431fd47a444f38fea1482123c2330dea0d4416f836d04ea025c030881d103604b436b824709e604d433788638fea3ce2337c81b103219ba279c81b103213cc3ee860d05ed13ce758847108ee10bc79c83f9143a072429d8f28848f13cc28188630fea0a647748ec5048e510c7b7486389e6140c14c881b10321f743ef85f10c1a0fd419b883da7a2195a279c2991036206475687150fea3c943ee87df0be218341fa813526824c6c4e1436d906e09d404b80610466373416f86f509e604b41b644f39b6a36e423d8471103211dc38c8717085e37741bb84f31ba90db61a88dc51b6a206c40c87f51bba0db4337813486db1c540328299103620643ee836d0fbd0d4640e881b096e0d4241bc80b04e91e0e25b819a8f0320147a246db8392070c7254029804e00a46f244c38e02)))) (q (q (ReplayFast.packedGroup 6 0x17c415f87fd1e2a37347a68eb9005a148432b82a511f63b6491683352522153c70142bf8a7a01dc05142a382be137c01380031036199c40c866d1e223d241718f450546392c13d86bb0fba4b043ef42a389be206c33688190cce4a0c75a88f10f91095e01f83e306be060a0afc25700b6057a144c471103212ac612425780b6095c14442939df6000c76c82bf0546098c75c415f85c6057a144c7f51df5097601f853d2609095e12e825684f701248f942759dfe0b046e84263807e14f4a23425d85c61f2c42f425780b6057a050c53d0141091e29e93c482bf1fc43f48f5480b7016c29d815f0dea009c001865f0cda091c12e81410bca09d412b8f111e8a098c72593b90fde3bda131c8190b821f24477928f0e7e39dc1318c3c84af09740af935911f648b43fd82571076071477693b91c85095e0af825d00b614ec3e586f502821fec9ac88fb245a009c7908f0704ae4ee42de8e5684af00b434784c504ae153405942759daa1fb47724263854a0aec75a926b1ded097637a800326a2016c29d86f502823d243ff8f70848f016c29d86f500060b8439d87190282091c12bcf611e8209463f680cc848f016c29d86f502be0b8400192950e761c643c282468283000c40d881729b20502123c02700063c747a18f5d1ede00b4372935911f648b498988c91ed6536472a41718a9e15820afc15f0296000c0af853f051205c20afc6f502be02cc170858d1b721bd4013800308f611c440c936324da37546da8377069633220afc15f0dea137c00186710cce14fc370936300ee0a242c541718cce137c00186f526c6330a03bc47b00ed057e37a800302be37643a0873b0a761c646e487ed1bb9057e37a80031036205ca6c94870283379c3df40b3903a205c3b24073800619c432f82e10cb615c2013c02709fa016e0018740804f02cc039802709fa000c23b88151b9a3cb4386824b249e502c283829304a2016c2ec85db07de04d6358814f295902ce0138073026a13f492780b30282371428286b11b91050628485110d623ca209ac8351b8a14046e040b38166009c03984fd000611dc0a08dc50a0a14046e481351b81050601380b309fa000c23b850f0a1214447868f29026b1c34125940b00b60a4c2ec85db045612a41f740b3804e01cc27e800308f602cc09a870d249e0364158814f068102ce03981410a1214040598dc08283009c0398dc50a1e3c34059c14f00b501de0a0814d068101ce27e800328c9016e001836d0e19009e27e802700b6000c97f402780e6058c0138f150cce12dc119865f103a19c423e870103363d6403b8f3d01661fb47aa40b3800601e6a6c827480ef01cc0b180271e2a1c0427e82330cce12dc32f881d0ce211f40cd940b0bb23d543f48f5880e7009c27e851100e6502c3f88667096e08cc32f881d0ce211f4380819b1e9217643fe8f7080e7206c40c8f1100ee01cc79240778ff21fac77682e31e41016e0138dc109fa04b43908dd500061c3438081631b9a11ec42a894110c20d02013c4b7103a206c119805b0dae13e4119881b103a12dc02d86d70e420804013850f09fa000c23d8471103201dc6da8dd50afa0dfc6d3835310c236e41538c0c80ef08cc25b800308f611dc336803f056a098c982939f02be008c06980b280b7009c285850f09fa1bfc37d86df095a15f402d805100ee01e40368daf1b6a37246e88dd91b4e1c2c2bd8dd50e8a0d4c0b882db1bb905c6117879b08061ae4455827a80b71aec2be86ff0df61b7c25684bd0ce2197c33684fb0af6091c01f8049008a09746e48dd11bb2369c6ea8dab0bda07d46d185710b56182438287450b82153c0538daf1bba2dd467e8a5300b61e6c0b886b8848f1aec27d86ff047e37246ec86090fd6377211fc0030141009e0018163004e373427e92fe82c708cc37a8350804f143425e84fd00063cf4013805900c239ec16d8f59270e3ae4201847b08e215ec2be8f5106fe389c1a9808d1805018616d847108ee10dc2be857b05b6000c73d8477036e393c1f1843080b30b6c7ac82e31eaa1e6c37484ad097a000c03b88a10c1648ac9f187030afa3ae47a88e27045e015c1a9805907ea09ec45288a7124a4bdc3a28f4d0292380c08e93d280b3197c33692590bda18fa013c07d09fa000c23d847108ee3bec1f4824700ee22843058f5927c61ca42db857d1ea23ae41bf8e2705520fe41a98c02800711ec238847700c2000c16682c70592058c27e80270e521ad4096823f04ae373428680591e79095e27e86b50e5211ec23884770a1e142c02c8dc8847f13f435a872908f611c423b8dc11e2a14447888059a48a16ac3048372804f058c0138003059a01846e28f2d0a22143c79480591e19058e0b1802704ae000c1638ed1059a3cb440e881b102e1e443c58f311e6a1bec3b281310b2216344b1416384ae009c00182c7059a3cb41648ef100c2058c494881b102e201411f8f3682c7095c013816300060b1c76881231bf601140908e1f02360b2477892e103e20b2a12bc2330006080437f82c9058e0b3412b8ed91d92201477242578466000c100825504ae1bfc39482d502c60b2416682df0676000c16682c902c608cc10086ff05aa1ca412b825505be0fa63898efa86770cec3c5857b1e050cee40281bd1d050b7e32f866d1142179419d82df1df50cee16f82f79e0e) (ReplayFast.packedGroup 6 0x25041a093c5004e00dc01f800300021c34158847b0e0225041a093c5005a03ec0e48780807f4f1401b87fd1e0d009e00180010e1a0ac423d870112820d049e2802d025a1c0c01381630e2e1c6438e803f1b7a3bc477f8ef71e063c2475484af0e8a4d6411788fb1e0e1b8c3cd8924807f11dc23887190e3a10bc40c8057007e30ba02bc6670cda186c6da8ddd1b8a37241fc85f31a4500fe38e82a9066d00de77d80339e7a07246e6402d800600041258477005a14bc047402d8002000c386836d00060004125847d08e21c342b48134800300b4019875100c6000401b8f2d00ae373201bc0030dea058c6e2853f0dc24d8c03b803f1e6900060318033005a009c40e881b0cbe205c336823300023c3479684ad0dca1bd401b93b905c6391c2f68f370f921704477805914ca1b5a02cc7030e2e1c6438e8f351e723ac43a2879b045e20e201bc6f5005a000c77880371e52016438c87fb1e7101660168ef10dea00cc001881d1036205c11986d7139e000c119881b103a1bd436b800f2692008400e8261005a3c3415d82a91da23ac4039936d12a2158c70f8dfb073a153c08e8964806f14ec9fe88628003018c0b1807900023bec1548eb90e5200dc0b181c91df5000603c800102c6018c78a82e31eaa01643ff8f3c80b3058c01380030a460b6c02c8f591cf601849c38eb9029e100c0438adc80f3018c0b180270006205c03c82e3012e148c61640979eaa3c5432f88170cda3cf42f285bb187501e60b18efb09e6009c00180a0806f3cf445083e88003058c0318027000611ec2388037118e3b640008eb8806f058c76c82a5006e3ae2031c78f0065016e4018140807f00fc3b880030ce2199c569858a80af00fc0368527047d00ce016805b1e1a3cc400181491bf600cc02b8f2d05c21e54768405785c23b4400181491bf61bec013881d102e02cc2a687670622018c6e280571d621634936405782460a9402b866310a6214442e88a32a864c544258e1e80c73b44001853f26c61e3479a405b804e000c40e881b046612dc0b1805b1e2a3d340a486fb05c2380c10086d71db200cc75c87030e423d441a5807900c6373203cc2a50246015c0a1866280b715ec013800300b60b8403c80970143148c40c8c2e812f3d0440180971ec101e6170800300f2374440e881b08ee08cc13a82ad1d7a1f3c394938706ba0d9c20d8f61019a028429187ed1e81028639492670cce19b435a93330c3d01e6293814d0569018e29392fe80b712dc40e867108fa199c32f823300b6211c3c586fb033620fc7b782e30fd63daa02dc7891dc100de001847b08e2231a016c02d101200dc016862700b6137c01380030cce197c3368f1500f217947aa85bb1852150c031861d1cf617d461b407980b63c5401b802d0c4e137c01380031036205c37f94d91bce393c3e385bd07ca30a42a1803f014100de016805b000600dc09b8dcd00f2016c09b8f15006e00b431384df0a86009c32f88170cda17947aa85bb1ae504de01b802d0c4e137c40d8667103219b440187f7012e37647b882ad25063b0201bc02d0c4e025c01b40a19df6052ca0f81c11cf500de016862700b6197c33685e5006e028409b80631cf504de0e08efa814304dc7278063037639ea01bc02d0c4e19b432f85e5007e009c001847b08e21c2436e80a11e42057c9d78e83048e00dca0f8ec1029a0a9c7724247814200fc78382ab057a3b049e38ee482bf009c47d922d1192395c09b8141901e3c1a09bc00304f60f8c12b86fb00ee097a050c8030059018e01f80030296507a01bc06b283e106409b814d051e26a2016c02d0ffa00da016c15f00b63d6479e802d0006206c238881908ee018c35d87dd0fbe183473d842d0142098c6e640a1837a3bea031c15f00b63d640168efb1e7a00dc001881d1036018c02481410e4e10ac1308e7b0142099a0a0cefb004e000c23884771d7205046e6853d04ba091c73d842d05262a4a0a0c2a90a421c7c7a881511c4e06f473d860d02aa23da031cefb1e2a1ea4001881d1036197c23b866d04660fbc2f68e4f04ca0f342e0800f007e304436b8dcd0e4e0aa475c4037805a057c02d80270006206c2388817103211dc0318f151e7a3bec7aa8f590dfe536472787bf006e16e40a08f4d0dca1324477928f05120a8c75c82a90cae37342f882c68547070c15f428980c6016c0168f3d1eaa1bfc0a08f4d00063c54338865f10320a2476c89511c0615c42a78c3485130e04144414180060b84149828880c700b403186df10163bb2031c0631e8a025e37f814080c700b4001881710320a8c624800329b21bfc384802d02be009c40d881705823c247768e3f006e1efc2dc84c911de4a3c16487a7012e39ac2f8806309d50b2638484df004e000c238881908ee14ac75484eb055a17c46de82c78fc2097421642c180060b0415582bd057e36d41238ea4857f000ca6c82bf1bba36ac3d381b91b5d0afe00182628547202c783402d82be016c013800305460b8c0168f551ee20afc76082c70a421c7c3c48f6a858f0ab41538dd9048e3b92016c15f00b600b43fe8f58857f206c40c872708361f7a016c2a3004e016c01687fd1e2a393c3e488ef251e0afc39392af1d710afe40d88190fba1f7c2f8841b0cae3ae2016c05b004e000c40d881904f60f8c12f86d90d761bec22b87dd0836)) (q (ReplayFast.packedGroup 6 0x28244eb811b001a007c00d80e3130605f4062816b01e63fd215fc3730786282a0ecc35901330bc436586c303b2026439c41d986b20bc4006801507d105fe3dd817e839f1a440fa40f392ae0e4c4eb40eb881203cc0758491091e125424984870d96005400f86d50fbe279c4d88a07039e06ac11a82bf08a60b044e841cf9362076417e8235047208cc1c1838513a225cc229835901320fac03e8413149a05840c984450c6a434c86690ed1cd2073c1ff831510f621d2160c26b0326434215fc41905820afc86c42c188060b048a24419a2e60b048714413802a007c0d5440981d6123c24a8a2681e703ac24984090922266c4cc80f3133a123c00f801503560e1c249848f133e10f424a8235094a451436590d922e2100c0b39172881303ac24a8491140e279c50a8387092a123c513843d0326007c00a84930356129486c40f388121ea4a5587a9141a1ebc0798a5c881303ac24a8a7881d703ac40c881714f103ae0068237002a08e400d840906be11fc002804f0ea249d4075440f881e0c7418d911e881f402418c9016881308dc11c847f07c6087c53543fb94261ebc53142a7a21a0a9c89c43efa25645bc18b901e87d314fc04e43e3801a005400d81dd01c6013a1e9c2370472107c204847e879b1d8c20f43c98da21b0c11b8233017e1d941a143c382d6262a1e0c765083d0ee62bc843a86ef1ea41e9400f8cfe1b4436586c30daa16b42f3859d0b3e003a1b9c16d02de26021b6c00d0036038c1b480be86cf0f0450b435f83ba205c90b435d876e0ee216fc7d505bd0d2e13e925a868303240638b3c834b1eac55c412f83c2078c011812f034904c61bd813106e90cee02d8fca8023004400380e4866f18a46d4432f8cfa05b412f84bf110e221448189130aa619542e14323857620c2190c7d50fa20a3a17bc8c100164a2a165d20d0596128a12bc30506ea485412b833c85c71a6c3b942e18bd22fe42f242df8d4220b20fec92b03f90b6e2ab904885ab1a6c34188310576491a00bc67b02e6005a166c1950d250b2e489889085931dec3bb828e858f1c643d2828e85830fec1fb914e857f438c1fc90d0857b00644b442bb8e3e48bc3a38186856f04948fb81ec856b1a5c9ed42b38fc609dc3ee4047808e0c8426e86fd104d003e00783c2851b003c14642b1801e2a7a0d1c00f03450abe0078778855b003c60342ab801e2daa154c00f1bb5044e0078112821b003c08640ff801e03fa152c00f14f90a8e007897a8263003c09841a1801e068214ec00f2a0d034e00780d28537003c95b4293801e192a0c3c00f030d0a3e00786d68047003c01142898082135a13dcd010ea6318213ac09d007a07d2133c653113105160a280e884cb010433b4263807a4a2a130c5ad0c6e179212fc16d03d108f611e832284bb11246074257801e1bec098424b80164bc2123c49d25f908fe34d882c803b126c923400f803a003a117c6a924f5057e247815e8403113492d419b89220e6c90e419181ae0cf20b1c4851655057e226932482734c3c09c82af05660a6c8a9413982720a7415b4149892248a20a0c47b0281050e254827282734514150916c803b1ac400e412f827204bc027414180020cfa03dc48500f504b622984aa81b32cac0b68bb880b305ac0e64057891a0f22026c88d0a5100b657a84aa80430e348c540178cba52442e2400f801e264400c896d043228fa007ca3f00a629dc00789cb005a0eac02c400f825a0794010800f005a05fc02b844d042612a43648299002e4d545128a610c66013401089ad0356064c842908721160a9c1528645211a15047c0405788960a640268021002e015c5128213135a06ac0c9908880af013471e84b5214e38fc360800f0da60eec24780571fd605dc1f58af7065e0cc406c8ff7215a153c52b412d904a29ba016c3c700590136026801912d901360b08141132201340b58a11025a29ba0a0ca6f026f1a440a281f4826b1134a09412d896a12ec3dd86890bd9048e1db843f0f9a064206cc4b9096a1d8c06c9224823b1a242f340b3882a522202bc3bb089a0fba02ac3bb089a123c216404d82da298200ec5930d82015c00e40378736485200ec593009a28bc10e8987001e005c10f809d12c612dc25c84b50976007434c86af0b1e292407280c70ac202cc01b8da11bf237d402a8e00816712dc25a8da31bf637dc02a8e0281430acc14d915a809b005c00784fd28a6013204bd17f222e0c74807408f8632204a03cc923250d01de280917680e70c5c81a404d896a12dc026806309fa1b0402b4063881e141c288850d236d0186350867480b713fc2828fce80b3114c70240578d921ce2026c6c10d9213f402684b5096e104c39c8fdc809b1b0436484fd096e013427f850b0e723f5a026c4b5096e13f436486c11f963f3428287391f9d00fe2858fd6806f12e425d86af00671aac33a402d92da01c450840278d761b143b440038dce0c64157928c8003000c000824b004e0f9401680370e8200ca01bc001004e00b4001824b07ca14c4019c80d10123bea016c02700060004125802d07ca3bdc09687f510163d2438c8f3c804f000c000802d004e1c0413d865f0cda17a40269250804f00b400080270a6200cc17b8efa8067000401385310a6600b401b802d006500de402805b1e89009e0018001005a1c04386847b0562) (q (ReplayFast.packedGroup 6 0x3400f86d5046605fc070801b05de0bcc39c84fd01321f040be8a41043e129420f83c901e604bc2b7854d0179026611a82330482026c00d82ef0296114c0c6829e8037026c120814b02fe038404c813f0036114c14f40e181361b4436180e10781006e36186d50f82026c120817f027e075c27e809902960c44006801f003603940be854d0d020a7c252841f01e615bc05ec66d0bda02f204cc09b013209020bfc17f148108e604d82410296107c3a88005058205fc11a8237047208cc15c8a79027e07d425282ee857329e40078968853f255c0078a40817b1b0c36a87c1001a007c0be8233057e0fec84b80bd216d090604d89cd102e26f4079849513a105fe04d824082873e840a19161053e3f9a0a1c2b905423eb204dc14f0135024e14c86cb0d8608d4119873b0125038e31990be813705fc52080e302fe1b2c361800d002a0e7c04d873b02862732071c35f057a038c0bf821d0b1e0f221afc17f14810bfe10e801881c705fc0718a78825f197c330921681c70ebc1af817f0da21b2c361800d0daa006c1f482c1025e038c17f8a0313ca264c4d780c501ea377a1f4c1dd05810d7e4b7817f801e05fc253895683b316b431b861e82ff003c0bf84a912ad05fe1af800d003e08e411983e902fe07621f4c00f12aa0fa440b921706be003400f83ed02fa38f21f6c00f06be05ac4a443e9801e205c21c92170cc2208c1f4844912a90fa600681d90f7625da0bfc17f07d90f8e24e81f4822b09fc08a837887b34e1c26043d78cf605cc2e243d38aca15742e586748363002c00381b087870d4c29b92f910cd0d8e0978362872f00046d240f7891603da12fc67b04bd016e283805a858f08e416342b58c6e0ad2100c48f0401098633f8260871f1bc496f42a588da0a921c1c0011d150d9e40b8a8a80df205c037436383be22b21acc2990b9902e637780b8869711144f140c1888a030219cc00107ad0aa624d82a8854b11ec15243378d420c8441843238d420c4e24a82f5864649ea160c2370472206424a847e83eb205c23f418d8da21b0c11b8233067a0e5c20f40f387a603aa007c00f02360af2049c45904e5003e007821101e6003c1af82f5012603cc4d0800f22221c1c1af8683023600544f583af031a03d419c8a4303ea126c50b923d088a064c821811987ce1152079c21d001d024e007821d001e1c1c049835f01e60e3417a89ea81e7046c16086cb0d8608d400a8233137a4dfc1b14093801e1a0c08d800d046e005411981f5043a0cf44eb8119013626f4043844b071e4dd47d7400f8126260c19b811b06da03cc3588313001d0cde06280c713ae0da4518400f8d8608dc11990110fe6202480c901326a20cf400743138d961b0c18983158b261ce2189c683245e1ac418980931306046c1b6858f02361b44361876914620e6406389eb148604bc4d0818d01ea3fb44048fee8627024c08d836d0d06205c3688237047208cc1d889bd07660da41a188230ea2020449b82f5893e290a049c11b06da205c0068237002a08e49188241062a1d44253847f03520bd404d80310112164c04942f58d961b0c00680150626166439c809d05e90c56254824086271b443619231074a1da2079c23704660e04120833d01e5090611b8233067a03aa0a1c2350466050a0ecc23904660faa0d6c44f0695052e120814b043603ac51d414b81d6003c520412f83be0d6207bc193066d003e1898241035a076407589d7044a003c31a859f1455003e1128983090a268440b84390d961b0c00680150daa08e41b38455001e27ac24b812f01fd003e4c18a0902d6205c3d480f70296003c18a43678872113c3dd8a17146a064c3be400f8d86003400f86d50f8a05f400743158f960d9c2cd8a42829708d411988110e5a052c17940f7891a121400a89391276223443884a31656226c0f38a37146a28c405a804f01ed0c4e12080eb0625090608c80eb12ad003e31b800e835b04640ec843901d6003400a801f0466275c4ab8313134228ec10d8983090a0c542278a0902fa05ac1c185ef146e06b40ca862f210e420c0e68317048221e21c1c98302d628d431987af0d6242fa18ac485134210e400a801f142e11540d58193062a28d41b9c6330ef90c5650b81930d8608d4119867f062a05841b382610d2e18dc2d694810c3e05a4a978a2b09b618d473a4367942e28dc1b38bf301810c5611c823307e10c4e10a8a3a85e303140f342c18b26075e36586c3046a003400a8233013a1ce4179411983b20bc4160811b07c603ac51d81190c4e18cc3178635146a28dc51581d706e617ba0ebc5ad0d2e19fc3658235046e005400f86d5047208cc1f385e52a5e0ad430e87df08524b1208cc0eb02360f8c50b82370232075c4d083151485075e0b08439046e122c0c981cd10ee22340fc8a4301ea20644f5849f07b10466075811b142e28ec4eb8439046a0034119801b070628d408c821101c6260c0eb8485018a05b43be85871fe23fcc6f18ff508020ff44448312823303ac50b811b0d86005400f86d5047208cc11081ab1342064c1f887bf06be290c07589a10236005400d849f13d604640799468870703ac11c823307e20dce3dd8a4086b3206411b8239094211fa18ac81909420f62178c2c103b203ac22a42c183b2113c16080eb05e2126c52142f181d60d7c52042c181d6) (ReplayFast.packedGroup 6 0x5044d284aa82e712540b9403787360c1401b4083800a020c21dc751166110de3d78be28863205c344931e80c32064030411d8b5a0472217c6ef11e910b635f8742867f14b45db820a854316cc3ef41ab849a2f52022c5ad00d2011404e4069808200f42f3404580d201b4a404011a5e600440d54037806e011419f40a1814244648a482a1230506ae4e281aa88570e6c182948b006d10a635d9432884f47d41a2442580222192210c3b702d61baa16fc77b05bd107e653841b81da105c3e882348833346468b84bf1a290f8e18283e2808b011495f44138b660c1a204c44508923382201d2e719e110063b0875b004503ae07585b50b061472072c49d01c90ffe2d9861e879b00f40e743c9833214721e0c75f0f890cf619e83450dde47c21c4c013000e060a160c3ff03ff07fc16092371ac10b061c781e9078232dc1c48d61055e346c5e382c107910e2665b81e90782353c6b0868308ea02bc5b1807b18e10c1e3af8759004507b624181ec83d307a40ffc58f078107a66af8d85071e07fc1e68be907fe2e0c063867d03d2336491b8d9a83d30e0424680f5070a0e2464a8c41109234e40c981f9111e21c40f4890502c2342c229824d005907fe6c283c1071e0f345f481ff19b212441838d9a87ff08741e04307843a0c1c5c141ff9b36125410e81ff17050c1e0ff923719b107fe06380f5060e03d4434886b03fe21c4230836484e7028c13943fd81c2105a1fdc1e5044103f607e884287db03f442043d78c660f5a1f4c2fd070a0c921e6c21707810cbe0638631065d0b061c6808905810f2e07a812710d221ac44688e527da14a21e4c5931a8d0ace4a382b2878300641c7cb13161e2c440498aec82cb059493f400f801e14b21b6c36906cf13541a786fd10410ab637e84d482e71ddc11b40fd81fa29d407e836714be05cc533862b01fa28f4156836714be19ec0b98a67095a12cc1c78a0f00e225ac0b685c3121e245448b888b06da058c51189e107330ea409a438f855a12cc00b436d8f9a12cc257862f032e17fa1b3c0fd14da1a941b6417381fa05cc3508831092a28f2069c81911f2034c33a8749245d05ce07e87d914461f5453682ad095a12c41c78a5f0cf60e643bb823302e6283c65380bd03ae2784410868d090a1d4452a80cb0ab250e44864173855a19ec24183b70f5e10fc0b9884d06cd09661db843f04b10e6607e86a124f628f21c7c0fd14da1a841b6c24114790d464c485ad0d520d4414a4367855a12b425981730b8d0d7e2fb91bc84171a8c05f820a86bb1bc43778420866f16b434583370f76382c0bd897f26ca17b21a8c5890c490cde34885ad0f7605ec31c85e885631a4415842418d120902193c6a900190b56352800c85631a9412040478d22011c0e7804b0266137437c8420836b09ac0da42ad81fa263c51e8219003225aa07ec2b1055a268c2c982b1145a0b5451c862d042a256407e858f14650ab616a82b114721a545228593145a18b4156891d112e128c246923713d90b562cb82d4864703d418342d5856225642c78a33148a164c5168089250248dc50c89ed071a0b044d1863501f90b06244819301ea133a07ec593145a12b42588211130a19f406380fd0582154a158c21d05620b5410f897485ab0ac41918a7b24621d442c984ad095e12c45278997011219f406385511212243447388730a2a1e5409542b18646164c049821f043a0ac491b8995149628140638635071a0b52191c58f14b6024c52c42b1856225c2190c9bf0e71076634b81d8862b0c9c383431389b2098207ec4ad095e03f217ac4d709aa001c24042d5811212b4257812b0a26239c43642c980da0272160c8e712110afe23781a2857b127c0d140178f5e005a15dd49116550ae648b890e856325640498974833b1f34245819d18950abe24d81a2855b12cc25781950bf50a9e043844703a5028605082a681cb039410542ab80e22c52154c0c70a5203d41c68fa68547241462d835c853f1d5c011429d8de21c643ce841d071e4f5c3e2816708aa1a2411c429387321092006c4950d1a0032147c28f02d605bc5b6428f969a05b467b419f8e8e067a146c06726f909de37b87490045003600682f4848300341894239801a0c8a11bc00d066d08d600682c88467003419041d7801a0aea0d1c00d05a906860068350831b00341464187801a0ac2037c00d00dd05fe0068782829700340d1412f801a0aba089c00d0559043600682aa81e7003415440eb801a044a072c00d0219038600682a281a700341b340bf801a068205ec00d0539026e00680d2813300344934093801a0a4a027c00d030d008e006828e803f00340114015884e208a007c1090455003604d8015001e003414c937f009e007c36586c3046a08dc119873b148602f409c400f801e08d4119809b001a0f2c00f8299046e024c22d82771485007e00f8817001a0a6404d86cb0d8608d411980f3094a026205ec45b04ee116204cc73b0271007e04d8a4101d6003420f875101020b0453c400f801a026c11a8233001e04e200dc1bb038a3e32007c00d05321b2c361873a801b003411c8a3b001b026c120814b046e08cc006800f067a006c00f821b12ad007e04d8241029600341e68233046e0cf405f86cb0d8608d409f831505e5006e10e821f06d9003604d824102960c4436586c3046a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc9098307027e36dca604009801a003c0048305073a089406b86910e0e484c2064009844a00240be8459171a066c6b2800d02fa1c1c00791110d2217843ac8825194e02a40a7819121b211b411b81ae8123329c1d3824d245e208420a851f0cb219843d98adf248e20c438f802280130034007817d044a0e9c12680d7039e0024888870702ea06443ac8119017a0a6c0488287298102a60c4800d02fa0434054417d801e00341cc817d1ac9066e65c838b184105f60eb822482cb1984334819b11f1003e029800e82a7001c0be400f801e3594a62800c822b0d3c1a1400f801e32e46a88115001a34745b2867d19de2d940b58483076e122421e81eb04b222044428d5711b22344344834b084235946ae87a90b5a209c3ac875f046608941a8818905c2189c1804115801a08345e480d7039e058468e848919de10f46b282291aba444416f8759031a0e2491e810d8d3e1d7c11985950c8a543c30f84f50825003e1b88d65197233bc6a8849b021a2f24106800f02122d946ae81890cfa08f2086ccef06e212340eb8b6502d608a49408d5c82130424a1840ab82d607340558300817311341dd84070e76545438c82008103337c69f826b188d003600682130b220202055c47d10ed02060068d511aca083417d400d801a326c040800d17dd02060068081017202ac69f8193088a08645c4848506e620946ca410ba4fe059435e888f0fda0f1205cc081015602e4060c3a3026902e6040800d19be08645c4807b0b22362a056c7f3224102ae02980819aca0036056800d18e62e7c10c849516722094646816d0102319c245819301ee324c35088310f9611140a94081904a08645cf844d25020ca43208c9306f62ff4317819508964392006c0ad0102042c10c882501562c8c5f0816302da221443d80c10d4200345ee807b246e2e9a055c0ad0216020408a84950d4220c43e594eb0ee200344128219021a48dc0b98821017202ac242820700f60a040fa8cd2840f34ac6c081f5832611141b940ab96b22d145968193015502e61d580b8822b042c16a810b0102045405641378c5e0c7a08ac4950d4a537408688310eee20844e98768821702040568bc9026e32e408585911aa1042e3a982fb1a3a38240fa8d5d066e355c31986a11c12127c3bf810b0b2a04546a484470c8a0e843978459234507d63488193091618bc07b86110452125c6ab888f02c219542d1864912fe1eec47285ed016a363a09bcbc9010202b42c88d1d0326122c6a8807b16ca38240fa8d5d066e355c33c8633026e05840fe81cd0c9e21e448894fb0e0d07d607b8b36810302b41dd8081089a08649408329040e38141bd83a3077a057c9b78013000e0f52040c5911aa21d4c0eb8b6503ea121444d807b110e32e445c827d010230821e2c8cf084102b62c880ad00a631ca11ec62f060102b605683c5047a014c5e48d511a3a19f403d848b03260a8c30a8cb8847b08f41e2c05319dd08f602981e51aa21d4c0fa889b00f6221c65c88b904fa08f461040ad878a10ac05691110e0e1bdc3b491110e921c1c37b869103ba1a94416843118f910ae1e281d78d22075a1e2c05316c90e46a6a92e483af208c91786f701e503065dd80c117cd066e0eb8830810302041c88817047a066c19242fb96ca31cc03d89b28503319c03d8caa83eb31cc0658b64802f16943148016833733bc17d8186806f19fc2f4400ba95648c437b8683102e087c248839b060a0b0c21d81f5002a08741ed8307025e066c01b8281078a002c4e4842a896b220c14a44b38ae6183a1a1d4cd06850c2e4a2830a86771044031833a8963191c86a44a3832a0c02055c1b5289202aa180c301120911f6324884e845f20641ee822f089a105c3a787d701c202f423e86fb1435081e34487bb040d125e24587cd189511e623c888087e320cc1f84479922e5322230c48d246e32ea180c16b0601116e0cb81951769113e2308f2281b7113c6d940098012001c06d845a88831134a1b43e1810e384a1bec197032a2a321bdc1af04960eec226832907c109f608583a104fa0df2194c3ab10910c361948bd2856712840ef841701da31f44e9871f00460acc3ce832914350c0e2248acc85171c7c15940378ab6066c01b828b060d08f61c8823c854b1f345df425d832e06545df41158d22127c350927106f604543ea8473061a116405e8206822b127c350811524e105262298148830f125c955411586f654243e887d5022a11cc18682a5030e02f423c413188960972082c11106061d443af8005134e251c04d8105026102ae244826b015508e6350849510621f543e882390cc20ea42518307061205021abc35710d506d622081b48173114c05c4059889201621a0c341150e032c55d43d78f5e0f5a113c1dd044d05ce0b994dc8843120c21044af891e4aaa149c6ef243506b618282928237125c0d640838236020a1dcc69f077109b634f826c895b02f441144a3994e08ca240c0cb155d11f63dc882088f309541f8447182da33b21acc73106b111861c6839318990b261e682c888b7061c0e743cd80760f32218c69f086250f2223c9bf088d10ee002843b08f1110e34f8297a46a0a5c28e43e58e36186a19fd4ef067d0ce619c83e510410cfe2968443067d0a5e91a829688af20745c7444786ba1ce221fd2dd2a190a8615086208283) (ReplayFast.packedGroup 6 0x126130804b0bdd0096076820f0b2600940d3805f08f611cc2c786a303be01dc10b82030d5e1ac42c581990772152c2a4820b009e01a4024924f009617bc04c87270e320bcc49b8102809301a42f38261023201240b387271685013e01282030d46162c0d3805f08f6083c35881df0d5e0ee42168549042e01dc14c859308e6163c2f884d51ace48bc0278769072e0a4c38183111a9a18d4397820680ef083c01281a700ee085c22c40a18cfe4c7a03bc02500be01dc1078597034e1a8c10b82030d620ecc2c5819907b2152c2a4846a80ef083c2c987410b2e028c01281a700be11ec239858f03be0c1419f821704061abc35883b1077210b46a6803f249e25042d4813104e21d5431a823101762a6a012c20f01da0844a18810f021215b410b805f08f611cc2c781df0be21abc2c985770d624c7c31080e5022e0c4418480bf104648bc027836d126e0cc438187270e321f6ca8083c7004a0a6422c8138804b00941678af3071a0282012c02500ee0b141228899251e13948bd880922f902fe1078217017d01de121803d02a2460c03b917a82a305440dd90a50a0a42820a8d0db0a0a437a08bc30f0e96040e9178d6680bf083c351805f0cda19c42c586b10406147202fc20f042e017c05fc0ed1acd017e10786a30d06017c08b837f0b1606642a486b10c361c9c02740a1967e32d41978cb280bf083c0ad80a1062208540ef894707ba1a0c23f858f0d4617c43588593295620949178ca702064f541ed83df060e1d6438182d50b160664a18854b0cca0a5c05f82c7004a09cc133805f02a2466c8c991af22a60bec831415182a21e248cf41518a0a139447d924b11da413488581512259017e8d1805f2331099e185880b040d017e3aa805f09da23ec480924b115623b488693b72279081e83991cd040e017c133430b838e203c862903f216a427485d82fb89fe054216ac2030c420b1c16a880d05f6202c85e42fb83720bc640590fc85ab0b548d18789234d09ce14c827285ab0b5440490aa85ab06ec873878921d502861ee820f03461a0c2c786a30d6252ac91787b9004e1da40508203033d056e10781df08fe1a8c0ad82d5041e1a0c2c794e685ab083c351815b0d06077c00ac823245e00541e0415b8c6e0ad40ad9480841f00641074213818e0324140420f841e358c0048aef041f014c16a82f100120bec109820f246e0c9c00c8b0315062adc03d8ac685f7084c20f82f180e2091c58a421385e2084c6b242f180e22c5a14fc75d053d0b561238190859720646b342b9a2b2457c2fc90d6856717cc2fa9102854306546b0429b8dfa5072112c4490451021615c94c880c30afc34185ad010a01841128220815702ac3238300844f52ac3d886370b5a1a5c341922f102e19d413b87db044e187a148c2df060d090e121829122f614448be42918a0e14248c1428780e232640048ab685032ce45998b3d01262cea13fc48d0599066e00c827f033507be24281ef064909fe1d19237162d066e0cd800919b9066e0cd826f0759066e1d4819a84df0e7c1d5819b04d70e7c1d5827f04de0e941c0821d0b1e2d1c1358ac9199e226c443859310de247c663427f84de0eac1cf838101262b2c2c785931992024c66880c9043a2d241ab891e84fb2444075426f874a0e7c62a809318ad09ae5648b47018a31520dec48d01ea0e444b041b7836e423c87481c31f2d06de0de90ad036e3f120dec1bd03723e2212bc341018a2dea12acc9d0ea63632000c47700020faa08ac0c70cfa0452129c38d00ad091e00482131ac505360a68262847b14e40209384813703d424694ff1542026a11cc48505e1089e2bc82b4844b1d241b1420d96ce031c6a94207a37e033c89c42018b2e358a0fdc2cd05961fbc11441f38dde4f2a0f6c81b103a008a0f5c06d09f5075e1c083ef06320c6c80141cf886e2ec20d9cc3b0f5e30520cdc019158d064600c8aee82fb089c16041758f5e34ca0b2c71d086504fe1378c6e820b04145c2413789a22192093c1271f2207ea08ad1f903d904463ae875704650436238810782d605bc5b041058f9a2d6a081d4d1022903ae33d893e81cb077c07540d381a620b200ac81b002901ce03980df83e60c6c3f24073a27601cc8c2406386822c1a02dc4850522161201fc4110676018c02d803e81af0d8401140d584a606cc5e940a9a38a17e487840a18542187204dc38525c900a60148db281230e2c8c1408188f22caa03ac25506d5003e6c387cd1a5d003602584d8801316440068817001e00240ef8081060a0e741238107093a0f8c4a3825706ea044406a809b0e4609fc03a830701ca0c2c32c88268103002410980808037040c00d9087037e3e0a040c081113e066c04884591aca003c412800d194e002420d82b30c8204dc8b54091801e0034653800903be0eec24c8adf07fa3592040c00f001a00246b28825194e09341068091094202bc076810901e6106c40f823503620efc1f84009801e003440b80090752020418282c309220412040c00d001e0024054817d065a003c0be800901420034054882504322fbc69f819301be2e246ca808102da18cc1b981cd08be37fc43b40a1801a02a44128ca70752381424a823902ca30ac41783390c82035c09b80a1172230e407b8c3e81af190460d8137014102a61d4824d08a612ac30080a508da)) (q (ReplayFast.packedGroup 6 0x26a5580088317068c00441738b1e02aa0b1c05d00d2229c49683530e1e1d143ba400d8de600320a9c01302a5056e12587c2828307fc04981e8827f18c4000410b82d6122c0c9813f0c8e042a09fc449022e0c043f682a2827b48bc0f4412d856643f42fc91e0823b43ec8e685f723ad022604480008207040c645411980ca2272038c04100e104261508bcc81ef0b943a04071a7460a6c26c4009801201c2072c1090d0601c205dc06d0ae6028427d40ab8032005c0048d6300a602ec24a8019002e02ac1d5812c8157006400b8009017612541238bed188a1cc40728219026a2e1c91b8cdd165230ac1c580ab229623f46c440e58032053c00b40bb8032005c0048d9c8157006400b800900f636742a68019002e014c1a394dd0d4a20c43e58287029e04d46158019002e053c09a8771071612341a380090e6234f45948193036a3a848a588df03e6230c4be8140812f025c0559005063240c2055c317063644da048c90502d62ee2046c08d000100fe01f800080ff006400b407180e2005a02cc4bf0001005e5778091002e2c5c15882aa802f014c0c840018002352c0008d4d1a92005c4128ceb0d0601fc0558215082e02bc57380610f9631b46a3839300b102ae000807f01ca088200bc0011a8a02ac00b8cea815700041178d431a921a0c6a6807f033652ac3d981a3093e126c250922f1962056c5e080f71a8e01ec1488c6c802f00046a6807f0336096400b815b2502351a02cc07f0336000457380c51a9a08840b584490c5e08e40558119110d000609e821702c6000409e809304462bfa000c13d02c652ac0499231000201fc0c587b100b20da418381d70d2e18dc27a82b529021f6c97987c3027e047202cc07f0336016405d813d02c648c43a8817303ce024c64041e7890a0314a7f83e90c8e0134459418b827a058c000805900fe066c10282830472079c1044173827a058c000805900fe066c0b982050472062c0f3c36918f6197462c4173827a058c049800100fe066c0b9818b02d633ea0c5c059027a01fc0cd8283047232fc0058c7882e7058c09e809303ae04f41b492310ea21a0c40b805900fe066c34b86370b5a185c2af85e7039605840d48005047209ac5fb416380b201fc0cd8163120a19f41178d6a82c733e4000c2230002016409e807f033605cc0498aff1aea05b40b1828319020da46b641738002016409e807f03362bf46b9816d03cd00060b98825026a04f410f8afd0316113402c807f0336226c14180c718fe058418683a5088200042578c2d066a112c6f8417380fe066c02c817302c2209409e821f15fa079e141818b8b1e35aa0b9c17303ae05cc09e85ef0f7635fa0b9c13d031617bc3de817283170b8c33f931d0f6a1e8c4a940bb97ae016403f819b03162eac4128bd102da058c5cc8369179e0a0c05d418b80b201fc0cd8483120a05ac33e81e7179e0da45cc80c50177088c5484059827a062c0498207027a062ca5587a901262214489887b1102223403f819b00b220946ba80bb02da19ec2e2864f24fe056c09a821f15fe08ac294826a80b304f40c5809300b233ea115c07f033635d405d8aff185e05b42e44229871a102a0c5c229110222346bf813d17ae48dc663821f03162bf2114c2170279083e1d2824d0c010166114813d110a21ec02c809303ad016609e807f033635dc3178059032a083a114c13d00fe066c44288d10452056c12c822b045f163c09e422b82b61a5c1e3807f033610843d494ab1ae619fc31b85ad00ee0b8435f86bb03b252041aa87de845304f410f813d2502085c5ec8229250204f41e38205110a244c43d8881111a01fc0cd8d7501762bfc1eb82a70c9e30bc294826b109108a609e9281110e21bc03f819b043e163c1148aff1ada031c6bf8323044e020c0d4826b185d08a694082068447087c09e420f842e2f5a105c9c9150104f600c8afb001235ea09cc1cd0c9e04f443c407f80fe04e410c8d4883f316b42f5407f843608740fc807f1a9907e610e8d4a80ff01fc0d1418b81ea12344b081f903d2064c0c5420999ea19746b44205843a0a3a0ebcd4d03ae066c6bc862f1afa081467d816b090611241048bd9032a08a402c846310f235fc46783772955082610b8d7c840b35f41028207842e2f62102c20515fe075c0cd8d790c5e35f40ca8207185e0f8443b8879111a21c44a5845d06ca163c6b642079afa05246648961111e35fca5588250f5209f46ba4205843e35f20ebcd7d043a35320d3c21316ea0314641419b96e62dc45b7809316b9062e940815b9a2a349c69280931a5105463198aea827f13643d684d68273006457d4131a4021bf404c85d10a8e1362048c223045604c458a8139104a114c5848aa30c661cc458b80ed031612a4107877f0c8202445634139962a2a0c56a8b170d5209045848259002e2b84940838e8263014c58a8a83162e124c255819b01da08bc193877115c22c0c03d8ab7194e0e9494a8359154504660c484b4822f169c210410f85f2530c17740c1843e0302086c7af16fd03fe0f680fe82131a0c00440c18182014a083c1d7169d00ce34085450065040e188825700c503962cb8008817f205c165407780920c4a034c70f276d0096107802500d2081403b40bb8c6635d203bc6b1079101a6104802480bf084c09f80c516bd013e08681071695) (q (ReplayFast.packedGroup 6 0x2034015403b8af615cc00e882d13a653e40c240138e6e02fc00c86f50de61bbc37886bb015650742cb8d67246e004c01791b1232a44ac01d82eb05b245bc8aa844f062202cc2178403051a02ec8328813233900ee8ca802f0d320a847e2820d00764672009c6ef0de202aca0e8d670d321cdc05f80190dea1bcc3c98013007a3a3489182eb052a0a5c01dc57b0ae6180c00e89d31059004e37786f1015650742c785970336359c91b869900321bd437987370532004c17582d3075e0c440448dbb1f7a3e940678899251e354c2a78f75065600ec2338acf04b215ec2f880651f7d00ee7e38cf1079e082c7c240138156163c3c986ef0de250746b385970d321cdc05f80190dea1bcc8b391711d8e066c0448faf053602cc217940d19e200ec4328acf00860f3ca2e80130aea1a1484f809d0b9e060a14dc29b01ce40320c2c6990af615cc961882d11f21abc3074043878e1bcc378916722e20f3c84f8043053616c2021cec70dea1bcc377842f281a27240218acf030a15ec2ba85d70139014e3008052839f4a8407a81ce854346948ca82411f890a762bc84ee8537153c18e8c6e852f449c1208f9c852b3e741069124838b1ac47da4121838a0482149c24b251509ae7e09191041a46620e2c1c51fa6081c7ed41c5843209048dd4121a38647441068fe2813b459c8b4820722d500ae35891e480331bbc37882ed005609ac0e2809d02423fa400c86b10ffe3f7a04ec1c504d6027401582d70dde15ec149834d0692458a149c09d0afa0b5c174857b06f21bc439b82930a9a027c2d094ab15910a4e149858f0b2e2b02149c0170b223332135c26b013a00ac17687370f2615f4377819d052509ae37986ef01561ac40e291c10ffe216a04ec0ab013a0bb437986f1052a09ac8dd87ff0d6246d214acfd30ffe1ac47e6426b8e6e1bbc379809d0432071435891c0838b1e4c015409d833a1cdc01586ef05da1e4c135406580ca2a62015c0ab0e6e1bcc17682e9005615f4358822f038a45ea015c6f505d200f416b82ed0de61bbc37887370db20a6405586b1045e3ed48bb802b041a02742bd917a813b00f41179059231245248c3809d23090a4e7bf824120e909ae1358fd9040e3f7a148cbc70326346a147c03f27460a2a086c10d16a50a2e145828f041e088c7ef428f9fb207cc8e7428b9fce477410c91d4850f0a1c7ef8fd104623f9a143c287238207cc8e34287847a09048ee427d84fa3f647ef82071fa109f613591c1043246e2135c241041a473a12cc26b1061095e0b6816f1635091e5bf816b047f341c0b68b5281af0eec03a80d683a3022409441cb845602240e841c98aba174a04bc589274a0a52039c0730432025a0e2cfb5041a45da0d3c25904ae0824118917a832319fc21f85ee82ab1ac409fc13f00b23f3208cc11920d641bc104907282330464834823120e10466103820f20d903f62ba879f025d02b60569033205e081c81540ad815a40a4104902c815b083c1189026813f165c055409d845a1c3c0348745114a22ac07e945e807b067488c822f033a4464056809f007a3e6c0ce91190392444c0e290910232446c2a188030139046601e8f9b033a44640e49113037e432c0e290910232447c1f3829c823306743ff9118813f067488c803d1f3606fc86581c5212205540e49113013e448430c841d1195027e0ce87f3223102769a9911e807b00f429f819d058900f601e80aa80db1c5408c403d833a446401e9117041e446c10391150d6e0644343855d11d60e0c744859d013a01b409e409d8d2e072a036c19d223200f488b8207222a0104123823e807b067488c83831d1201b4055858f0b2e09f488a823122361c6c04f873d05da444c04e819d223200f49c6409f8ae63a240558383033a44642c7827d222a08c488d91070142165c37786f1223a447c2dd809f007640041a2854f1602360c1ae81a6813f067488c8e89070602ac2c7827d222a08c488d86f1223e165c036809f05da201c889427d8082136414486bb0175091e2f8819d048e4462139c7190f3a4fcc56887e2841707c4105423f8cee432a0fac2ed28d5067635880aa82a302347ee4125890a013607a8125056e21a4323804c81c32f145f08be301262f9206bc0e101ad044600b81110282169431481a3055e128456d819d151d044613980170d0616e434d928115b6044453f84752222068c54786f7093e05440c982df03ea1e74415830701a6113c1d786050c2643720fac2bf0d061a6c11f82350aea1e7a088c0170d0609f40fa8111245d07d613e8369155e12149408adb082e07d4547427d95d209f420b83fa84fb005c1398683245e1e743ea8017060e0af4557807b157909cea55801684e32c7c0638bc284d70a2c9234267a27244d4103913084b345e48be82072305095e8bb820f22e902a605491b4848f17d4a048435222d09168d49197040e4682000c5170001090e28c800084831434000423d8a1e0002118c50b0001022e0458000845f18d4000422b8c5a0002111c509000108662838000841f1414000420d8a060002104c5010001081e27f8000840b138c000420189c200020f9c5110001079e3998000825b1cbc000411d825a0472081c341020506f61c281bc83af08340cd41b588a6083a034c05d00d1039607284ac8227044c004419b84022bc20c8c6f30479) (ReplayFast.packedGroup 6 0x12ac12080871866055c2298d2d02163402120c241246e333a120c36f0f9653743b8809f002e0e3407a82530a6a1a54696928103d1026e6a9809f002e3634a6e819d013630cc043844b04820e6c667809f002e085c2548bdf0afe03d47bd80950ea9090604d8c330896027c00b8087046e06749cb804301d205e404a8f7481370e046a9809f002e08dc5bc8d8d29ba1dc41d2826f0086322410b8bdf01ea1234258809a846f05946a9402f852e08dc9e5802f0e9908fe37b879d272603cc3f1423d872a08c60638c050505084e05982ef136d078628d9460820307342318100830b078416040438086061410980c516f108363fe8fe2830b010c1098c88823b37346e082311b9102a63f0811d015209740c2420b813e088209dc2a10275079e2228d19176a0b3468d41bf890229fa045c08b03ce3f720dbd0fb046243ba0d0c1f9013e0b1c131803e806f16bc3ce80368287082c0ff4121847e0f1c0b78246819b08bc12d408f875e113c106407380e6023c79d82411e25023e0f9823d1e1d01ce6e58dc7046236fa034c3bb0d6a16dc6d9400d85822e12003c007001a0674145400d800e00340ce827c801b05cc0038035033a547ca50809f249e0034a00926f011201a43a080b305d226dc15a81b715e6085c125406980e60d14047403582e6001c0ce828b04fa3f7c7ec809f24de02cc14d80cd056a17cc09e4007800e12f410d819d050d001e0b982fb000e3d3478c86f30341001e17d802f0ae6001c184803501420acc93791dd05c609448f74035805e0c24927857d0af61ad417a812102860c0401a4007813e001c0178089033a47040df822b21ea0be41c74035a28241f48f6916123de430c03489230069001e17d802f1fa23f9c6e886f302e6135426c829b000e1e5c96142fb805e0bec7e88dd1060a3fa40b98309855a09642b985d0860b06744018fde860309642b985d285f706740f9857b0f12478a17cc2750af10b3e1678b5682b316b40ac42ef8e2e04aa167c19703262c8210ec2cf05dd083610e9179230609047db414fa1f243c410490fc815302a40a785f30bea43da0a7c35f21dd023e044808e82770a8c14d8044811b1c649fd8fe5011a1c648e993fb1fca08348e2813b227e05cc927413b8e324fec7f2871723d2474c38e915f041a4714a509039078641ec0a782f91e8e3d2417d926f2802003412c85770ba243048f580351132228c4339341068e0fd41ad82170276480c16b42fba3d2159c3c280cc85f31c648e9820d238a1aec15a817309a90bce16990bc859f0b3c8d1820723250b3e26f8209059d0bbe8cd918f04624662171c27509650b5e1f983f707f2440216ad0b92166082485e42d385a6081c11890ba85a742d410790b0859f4644107918e82f30b3c4068178859f40cc405901a81970a8c06542cb854604ac05983e483f316b416240cb853607e2055c0cb015507160e280aa805700ac055415582aa02aa163c64d01550b16a0b80aa83230644055407180e202aa01bc037015505060a080aa80930124055407780ee02aa050c0a1015500ce01980aa844f089c055406180c202aa005c00b01550afe15f80aa855f0abc05541d983b202aa15ac2b50155068e0d180aa84c3098405542bd8bde02aa15bd4ab01550ace30180aa856348c405542ab8bbe02aa153d31d0155024e04980aa85471a5c05542a18c6e02aa14ec63b01550a6e33f80aa852f1a6c05542958d3a02aa108c2110155085e10b80aa851b166405542758d5e02aa135c6ad0155096635580aa84ab1a1405542458d0602aa10fc6810155087610e9177047a3ed210ec1f304623ec210dc71b0255085610f80aa8417085405541e1843602aa0e0d0b521e606ec8df4185841243e20c1c593015500fe2a1803e82cb0874055412b8e82004c39c4121a586001ca004107811204aa06fc08909a5032ea55922f060e1e741ff401f83c6078400f40bb8166059439c40b38e82004c90d40a58d2a532200bc01715d22c1c0498b04813b03749c4408f955e01fe00b8abb01262ae2032c32100261d02029c4a10315010e5828a8501962ae201ec1951f2500ee4328274805719fc31e85db0b9617641e840198baa52f2009c6ef007600ac37886f50032004c01e807f0d6220043ff91a4807700ec37886f50032004c01e807f0b1e1bbc410804300a5015e044805680a701fc41080a50d6208740748c9d01be2034083402b80761bc437a8019002600f403f858f0dde20840158053014a0874074840f1939014e015803b0de21bd400c8013007a01fc2c786ef1042010e1d2825480571bc437a8019002600f403f86ef0e6e1aec8d8885b1ec200bc357802b040e07048ec829d220900ee37886f50032004c01e807f0dde1cdc1aa803b0086216c8ec82070055010e01d80130de21bd400c803d00fe0d542c786ef0de61cdc3588821024209141758601014a112413d403d829e165c029403b802653742bf835500321bd437987370156200401d87ff008600f4358919080871ac48cc403d8d6209ac830912705d60b6404e808f22a100ee009835500321bcc3778737232a467410386b12349004e37786f10e6e02fc00980ab283a359c01e82eb00762004021403b8d3215f401d404381561bc437986b1024100f601e80130f2602ac3788801101a1ac48c4403d8de21bbc00980ab1002)))) (q (q (ReplayFast.packedGroup 6 0x4c5aa8b2f164e2e2c09a882504de09fc5c040138046312460b8b95104a1a540ca80131879008e0ab8023193a318c5d188250d2a06540098c908047121403a802b16322fc468980c507261a540ca8135004609ba015c849070209bc019882515b200ac5d94033961a0384015c0c50d2a0654011c0f5024d00360f4838f1a1a310c00682b1104a04d40ab826f0ea236441c08c97004319ec17e80c500b5007669d8ce9183e35040a48217104a32bc5df827f1a69006600c801d042a0dbc04994dd050e07a4225844508921dc46738ae3183a06d40a48c69195a085c0de8bbc803b0064204801d0316121c41280530fea079a00ec4451a3d006602b80190072126c0c58297003a52bc3fa84390896308c01087d7004500865e58d5f1ab211840104019807252bc3e98819101a2004405843900ae014c1dd82110896308c015814303be2d9c6ac80eb00ea24542c0888b02ee522412f80190066075a015c05303be0a5ca57849b1032066c03c818300d20224028808507a600aa042d4af0fae0a5c40c91df019a01040984079830602ca02bc039055e015a03ac2bb01d5015e2248cf08073085c21c8215012611240ba83bb089607a40b288010fea067401c8a95150a2a940ca869500262c2c03a80f280730a5c00e81350afe05940498057164a2e4c0ab826f174201ec01c4057826a0e0434a8057012602e43aa923701ea302a02bc26f0306015a01cc1730135008e3bb80d680430b345e5400990161fd42228d21089233cc2258c25005220346b3809f033a2bcc00487db23c2046c39a821b011a008465e4009904a356c00487b305621bdc3a8881700460a7c183874b1aaa31dc1ee867901920e4c5e68221079607740c38cbc80531114690844919e60eec2258c250872358401c891d112e01e42df8cbd1ace00243d9802904762f3203cc039123a225c48c8911088a34842248cf30896309440688010fea01e436386cd01ca359a03cc079179a35846b382b10012209437b8d5b01d62da40ee85a503120eec93c823b189e03bc65e848704b206b408d812f01fe331401340799ac208445b480eb1ab620946b340399ac21114690844919e60eec2258c250fea10e46b38817048a0ac400487b3104a356c01c81df052a12641ee802902ba1d2c058827702960a1406a8173126d00e65e68109014900a624c80291261004e04280ea8007027c051805127f60bb416c800305de004c2fe94f28027000c02880b302e60dbc09586c505de00e404f80a300260b6417282ed27f60a4c2ab8d6f00f208ac15c826905ae32ba03cc185027a10942fe92a48073027c051805127f62124001c09f0526028c028801305da02ec04f81ff0456028c02882d905ca0bb49fd8299035e06cc87c90f121ba439486790d7040200e43768079114a492c0019143019e43fc7ff83110ad6039a03cc09f01460a6443381db068e0b6a035c213007d017604f808e80ab017402a820f0446371a02ecf3b1b96086479540559e4e07cc6e14051833a01441c0809f007e015402e81ff28ca212417b806b05a606ec0db820f040e0702035c09f007e01740ff946500a20e0442482f7042e061402a82d5029e06e4167821d02d6114c5d6819319c50176115809f007e0174149946500aa0b540a7806b0372065c0ca821d08a212945de81a3015101ae04f803f00ba0a4c0a7819508b62f2c1578bcc80bb085c04f827502e600fc108842504b602b202ac03f00a2027c9c4805d00aa00fc131822b029e0654108938900ce04640b281f1015a047c5474055807e027c9c480dd02a6209402a8d67136a088202ac051007e519404f938900d6017411582630702085c02a845309561254054405d830a07a40a9882501b9014604f827d033a00fc06d81ff00ba519414c82dd0456027c01f8935043a0534405803f2712019c08c806b00a2099c8e691bf21fa456c11686ed0072242c45288a9245a492c067824906220f1c1c485b909961534073818f015a029c1f6405d813e036c0ff819d007e09f41159465126a0a6416e82d1043a071c09b82930cee080c0d8811907ea017485982092171017603c91b5226645640ea870b00ba25e203cc2090e120814897915700f209e20e3c03f28ca0a648e69139237e0bcc8ad81d50372226487e88a30cee4d041fa81b081b7067401f827d013e24d410e80db042e0a4c0e3813721fa06e417941c7838e0b4a09bc137041242e40dc90f8826f43c40dc90b281b7067401f827d029a085c04f9389126a0874a3283a505a20594253813702a60374056882501b607a4115824b05e10a1e3ce82a684fb06740d3425b84b6005c12881be84b7017c128c405015e075a125c195032e0df45cb80c5163901b603693408367116c14841759a26027c56b816516a6085c5d881751a161a540b992371a020aa46504175833a344ca6e82971032027c56b810d0b5a027c14d81830aea0b2c09680890276372c33a410d82ca067409081811a0e1dbc31990bf042a043456b838d214612a440090a8821b328491b8d128183043422881b3072a0e2c3d780c0821b05940ba810c81834a840608cd482eb1ebc0ba821717c505d60858174848f0a6c2ba94e2848315d4a6e4237a49a0d1204dc19d046e027c00b8d531b1a2de404d821717be09040218c8901d20e4c8088183045d090604f8017092a) (ReplayFast.packedGroup 6 0x1b615085ad059602840f68dcd023a1bf407d4055854216b42bd85750a3a021c050806d00a9031e64e84850052031a056c0d50159038e11a89b680db14cc132400580da0012008c011000900ae0158004813f027c128409d813e0272006c09f0019037e04f829281bb09640e440db813e04ea06bc2710009022e045800481570964055403b813e00ea06ac09f0849034e0838004819f072c00240cd84b203f2032c25900c9032e04f81028113022400240c9813e0502063c4650009031604f945c8187027c0be40c1813e0b22022c09f04b20112041c083000902f604f81fe8177027c0f440b984b2034a05bc259033d02c604f855680df096403740af88d20012054c25902fd028e1418004813309643cf407f818a001203ac0f50009018e08f80048087031c00240298726001200cc2290009005e0828056800b027c00c804301522c6410b8a9705621d440b98165150e00a41c7807515b2112400b8b0d044e06a40028147154e12a46f8815700c5005e04f825902e602a400b804302ca2a1c33e807515b2241444289130906112458c8217152e00a41c782b70f5209142dc837301e20aaca80818900b20a740554075813e02a40218b19042e2a5c0b28a8700520e3c0b980170cfa00644128135161a18cc03a844b154e055c137807b00fd01d604f82b70f6611343d482b1102e01d40c4815f0fb602f4183874b01d2040c6f884ae80eb05b43be81cd08ba21e44fa81fc8033027c02180a91632085c54b82b70f5205cc00b8ae50032122c0c98165150e19f40858ad9104a2c34319816d027207f2021c09f01520dbc03a87d9071e18bc04992370086055c5528731013e060c0ce821301460542021c09f015201d40b2809300fe027c0b980e90ed606945648043070e405400483ad08a2407a03ac0a900ea060c109822f025a085c12c818324f6067404c8f3b048d01d60549237013e024c0b28ae306de1f2c10b809f088a2a145858ac9152a18cc24480748153027c579809f033604445758183104a48dc55e822f060601041c7809f02222bac4128acd02e6005c0548a7f0cfa128c03d8a8f010a2aba054c09f02222bac4128acd08ea068c547849b02462b6a020c06104220b7c04f8259102e16b414d8041044219d488887490319018604f8060814f12f41624087810e0142052c4bd048500a604f8029161a0adc41287a915b205ac00d4099813e0e3c0d7837d045643f203ac19300e900e601c81d8811f0a84065408d84d6181a043c2a10341021612280ae81030a840fc400b86d2002a03cc21f0ae10056122801480eb05b4061405f813e017c0df801680470af413082a1099a146c3e1802280db027c008829b078e2c9403c81e9054216b4015807502c201b43d4804904c20b8428d802280f31a545c58183246e02241298b4680eb0a842d6802b03f206440f0406d813e004410b8b25003607a40c1802a80371124112862f032a1174080401180220f1c090876f03021ebc0ce80e280230f1c090876f0302360c5bf84490cfa01b461d8011022e42bc2288d328023027c1e381211b062dfc0368c3b0892060400d8115002209bc10b81ce80370f1c1c9838d0182323c1618cd48023027c0638231213e3fd403e8451042e0674008801a80db021c11e4069886a014202dd0330ffa40da02bc05700b62fac0c98d3a80b7097402bc1af0fc2060c117819d220101367be8fa902c63f82020c09f09e100e614d8579056900ce04f938a805f07ac001402b813e16b41508089045e04b409d82cb1fb900a634a81950c5e05b433d81fb08ba01d43be87ef0101008e0ac851c80431764156401d853609b2009c0b7120d003602089fa8013027c004800d05462034009829b054216b400e82130a4a14c414694610bca179c37882330042078c237867311f20afc787935f013605c401740218b5a0a6c15180210e9a537200ec80b0fea2004406800d0012004c150829b23be478479d87d5003a003400980090fea2034150880b23c220048ef829b1e76538c2d685e7048200862d6829b25020a8c20487bd02f608cc110874d01d9007622b8098802700340049281101a2004405844b088a112400e809300260d1c1b787d529ba4a042f8818304260d543bb819d23be473404c806d007e2ffc8ad401399ce004c60e401d888a00340049281081203e468f818b00a60ac4243849f176a1d4465180f5071a060c04480df02521944323886b02e6239468b84190aa1004e0a48cac8013004c0048019842a112c2228449183e35045728ce9042e0ac417f882502922efc3a88b5b1a6a32bc0b6867b071a00646358369081634ba00cc2fd018a07ba009c009042a085c225844902ca004c5f88b95164e2ecc54b82b102ae04d4412875117460e04137802101c1004e00481650892112c10a8013154e2a1c56c8157026a2aec137807b02e62c1a009c0090872123c0b284490896004c5aa8b2f026a0eec0ab838104de0a0407a82fd0d4e21a40c181d08027002421c848f0892112c00c8c491a26055c09a83bb0026327200cc173091e10e42558381042a05940c18089003230d40ab826f02060494645401981120e041588751081608c4137816d182e209461e4013870209bc17e80c5090a03d402686a70386220411c400d803200a400c88010fea08542258445089200740b28217001a)) (q (ReplayFast.packedGroup 6 0x114c1f3874100b500160c19465000a0bac173822f001204b40054005801a001c00280db0022003c1b7821313a601a40b983b4802351944248006801f015c00082a517d500160038165000200340708007013a0014049800f000219eca32822f001a01f4003800901b202445d9848508a600b41268ba2801f0004593400580120004006800f013a2c94000800d01c25194117807d000e05b406c8005090a21e40868ba110e2114c12f80b50355003e000809d001a038411783c7089205bc3d7876f217e42bc0fa812d218d003610b8007802608440c18013001e1284008822f01120194003803f0942019400689b5010e4f8c21a8988800f003c008800700c22d9a007c0130422003a009c18300022f340008013002220945d48449025a00ac157821308aa06cc0d790e6802700045e54011800200445e58011000e08445b34011800205cc00980470022091488887070dee1ecc10880e117862f3400a81830226038c16f803b0c0a02e200ac0010022004c1088bcd02e6011c38387b322221bdc08980e3047e09cc392818300a1004e008800700022c7c0298b688023004410581dd02e60914009870722225404a5d94e5060e01bc04c8575136d004e0008bcd002308440b9800f010a05140c0800716c2013c02f8633033a3fea007cb69000f060c00780bd0c5e001c0968089002200d4004821302e6355433e809119e620941b380148023003c00380bd0c5e05cc000824503ca0354009821327f600cc5e681e500260bbc004801120421e348064013800204b4021801101ad003e003824503ca05cc0c1812d045e003c00b80d5002600440214017830600ac044822f025a05cc01a821324de355400ac0731ab5004e0c1800f04360bbc0124011813e017a005c19d2345001e0c18001179604b411780891ace128403280ed082e001c04b8051001a00d2003c001000e2f2c11780891ace105c076871f001204b401587d11ab205b4002887910fa21c447480a304be090c04d80b5097a10042a28078800f00040038bcb1ace31d40768417094201fc0148183025a08bc04480d300ca025c436808711ce0292003c0010b0231d40b980091796356404d837300f606242b68cba800b08bc010400383060222000c19d0306000405581730012002c0fb822f0112000c0028dc71f8237240318451000e024c1588751002e16b400e82cb008a4bcc1474007800208bc044800500c602ac0048fc108a2000c01581f7035e00f405d4005800608bc00080ab02e6002400581f728ca036c06f8007017600140ca845321c9001ea32817301260ac4038802f004e055c00b4005801607dc0028174800702241178001015605cc004800b03ee001c04983670022004c0018b7a80270adc1559501006200ba008c17306ce0adc1588dc71f8212a4252806308a60aac00a9501066604ac00c4007811208bc00080ab02e6002404d8011021a000c7e0845300c5000e14494650012002c0fb814908a602c4830919100ea01645a04001801209540ee8183000606740b280bf045e02240038d67104a0adc000818501b600e400e84231f8100066b387b70f5202241178009032a004c06780ef00ea21f4679812d197a23a400d8001019a090c0b084df0332029a003c18300060674044822f0012084c00381950096033c25e887d010e23a409684df0001001e91b821302e602241178165017e07740c280c30082023c2d680db00aa4a042bb80070886022c026404b811208bc0ca80cf10fa23a4096824280070674001818302ca05cc6b3809b045e0224109804b05120ab402dc20d0069012e6ac80591ace084c117812d237d000e0c181f702ca444415b83150dee012c1099237033a000c035805d0eb202a2001c255000500ee04482550075012e0b2817301120c5412a8d55033a356c01dc13f000700ec06080670096000a010c08903a5002e005818302e602dc010808903ca04b4065805b0562031c6c6405b845e0514a858043833a40ca010c089045e07940a280930ed6084c004809b0cfa010c048802104f604b481d4021842606740bc8f7708a65192007c1e50415002e0c18173016e002c1178089001e00841d2806c8043002c0078089045e008401fc12d006b06747ee4021801e022411781c5025610a43c9803480330674057857d007d003e0f2946501aa0e9400780190042093412780c5010e00440ba402183ca03540079465074a08bc1a284270dee067404d804300b500669278236801f51941d280f70679002e0c180b7011208bc158875f056e024c005802106ce04cc1da9365104a3e1c7bb816b0086340a005c183016e022411782b10ea2002c04981e503ee00c400c800f02ae01b60ce80638e8204b47ee400f83ee003a00cc1f728ca055c007c057001e006465787cd19b500c6158875100621d7c00582b7102e0254031808d00d900c6044808300620e949e2409581121d0404a80b302560e9401c950108a60934016809d021d018e0ce803f28ca02b405883a50232018c0d340a9857e09142bd8573015226da05bc1e5015707dc10540a1842e4a045f8409581060254018407381120552036c4f5048a205c2bc80aa809709540b9870722220f3405b86f70cee1da405586210e3e0f22022c08905360a8402285ad059615cc27a84f700da020c00f80731b8e12a402580d11b75) (q (ReplayFast.packedGroup 3 0xdbc01b82a680030004003821701c2000c0c18633033a001c10b800b000a0224008800d1f0d000e319819d000a00240018fc0801b114c0064011800a08bc044806c801b0004003816504ad002e00382170002002c006815303020014003801102b6004c007809329ba032431781830112084c9f18bbd00a2065c2ed8f928027060c0ce8009011208bc00280071f82472401f40118002002c0068181000a001c1508011030608bc0448dc7044e0282008c00b001a06041508153000e48f416393bd0e4a05a41aa81530302059c216804904c2008c03b801f01b900360b280068017060c0ce8089045e001400380091f82) (ReplayFast.packedGroup 1 0x4005800301020af437e819d000e085c00981730306011426c92f3058d000e000819d000e085c009800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36824 : (runProg 6 (evenMask 217) (s36824,get4 s36824 0) p36824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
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
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h60 h64 h76 h80 h94 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s36824 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u60 Z3065 60) 64),Z6947,(R u1 Z4 1)⟩,⟨Z750,(R Z4404 u48 48),Z750,Z750⟩,⟨Z1377,Z5327,Z1377,Z1377⟩,⟨Z2214,Z6078,Z2214,Z2214⟩⟩,⟨⟨(R u12 Z149 12),Z3451,Z7165,(R u12 Z149 12)⟩,⟨Z969,Z4758,Z969,Z969⟩,⟨(R u29 Z1505 29),(R Z5472 u63 63),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6280,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3651,Z7381,(R Z326 u39 39)⟩,⟨(R u29 Z1056 29),Z4869,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1821,(R Z5623 u62 62),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4138,Z7657,(R Z508 u76 76)⟩,⟨Z1201,(R Z5177 u63 63),Z1201,Z1201⟩,⟨(R u103 Z2015 103),(R Z5797 u48 48),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2835 u120 120),Z6748,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u94 94) u128 128),Z6988,(R u65 Z32 65)⟩,⟨(R u80 (R Z824 u76 76) 80),(R Z4494 u48 48),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1401,(R (R Z5368 u32 32) u48 48),Z1401,Z1401⟩,⟨Z2239,Z6142,Z2239,Z2239⟩⟩,⟨⟨(R Z191 u76 76),Z3496,Z7229,(R Z191 u76 76)⟩,⟨Z993,Z4793,Z993,Z993⟩,⟨(R u93 Z1595 93),(R Z5519 u62 62),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),Z6402,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z359,Z3763,Z7510,Z359⟩,⟨Z1117,Z5067,Z1117,Z1117⟩,⟨Z1848,(R (R Z5662 u32 32) u63 63),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6560,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z551,(R Z4210 u32 32),Z7702,Z551⟩,⟨Z1233,(R Z5220 u62 62),Z1233,Z1233⟩,⟨(R (R u104 Z2082 104) u120 120),Z5954,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u113 Z2928 113),Z6801,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,Z7056,(R u65 Z65 65)⟩,⟨Z900,(R (R Z4546 u32 32) u62 62),Z900,Z900⟩,⟨(R u12 Z1421 12),(R Z5406 u62 62),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6194,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩⟩,⟨⟨Z258,Z3539,Z7276,Z258⟩,⟨Z1009,Z4817,Z1009,Z1009⟩,⟨Z1729,Z5544,Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z6440,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3866,Z7552,(R u104 Z392 104)⟩,⟨(R Z1145 u94 94),Z5108,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1864,(R (R Z5707 u62 62) u63 63),Z1864,Z1864⟩,⟨(R (R Z2679 u120 120) u124 124),Z6636,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4276,Z7749,(R u12 Z575 12)⟩,⟨(R u93 Z1292 93),(R Z5258 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R Z2994 u124 124),Z6832,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3382,Z7121,(R u1 Z102 1)⟩,⟨Z931,(R Z4656 u48 48),Z931,Z931⟩,⟨(R u29 Z1470 29),(R Z5441 u62 62),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6246,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z293,Z3578,Z7340,Z293⟩,⟨Z1029,(R Z4844 u48 48),Z1029,Z1029⟩,⟨Z1773,(R Z5587 u32 32),Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z6480,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z4011,Z7618,Z459⟩,⟨Z1177,(R Z5141 u32 32),Z1177,Z1177⟩,⟨Z1956,(R (R Z5742 u32 32) u63 63),Z1956,Z1956⟩,⟨Z2779,Z6680,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4351 u48 48),Z7821,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1343,(R Z5293 u48 48),Z1343,Z1343⟩,⟨Z2180,Z6034,Z2180,Z2180⟩,⟨(R Z3048 u124 124),Z6865,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3069 60) 64),Z6956,(R u65 Z20 65)⟩,⟨(R u80 Z758 80),(R Z4426 u32 32),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1383,(R Z5335 u48 48),Z1383,Z1383⟩,⟨Z2223,Z6094,Z2223,Z2223⟩⟩,⟨⟨(R u12 Z159 12),Z3456,Z7177,(R u12 Z159 12)⟩,⟨Z979,Z4768,Z979,Z979⟩,⟨(R u29 Z1564 29),(R Z5479 u62 62),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z6354,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3674,Z7489,(R u103 Z335 103)⟩,⟨(R u93 Z1077 93),(R Z4884 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z5638 u48 48),Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6528,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z512,Z4156,Z7670,Z512⟩,⟨Z1207,(R (R Z5186 u48 48) u63 63),Z1207,Z1207⟩,⟨(R u103 Z2022 103),(R (R Z5809 u48 48) u62 62),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6759,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3254,Z6994,(R u1 Z37 1)⟩,⟨(R u80 (R Z828 u76 76) 80),(R Z4512 u63 63),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1405,Z5375,Z1405,Z1405⟩,⟨(R u60 Z2245 60),Z6150,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3505,Z7241,(R u1 Z207 1)⟩,⟨Z997,Z4799,Z997,Z997⟩,⟨(R u80 Z1649 80),Z5526,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2424 109),Z6408,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3774,Z7516,(R (R Z378 u16 16) u40 40)⟩,⟨Z1122,Z5073,Z1122,Z1122⟩,⟨Z1852,(R Z5671 u63 63),Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6576,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z558,Z4216,Z7715,Z558⟩,⟨Z1241,(R Z5236 u32 32),Z1241,Z1241⟩,⟨(R u45 Z2095 45),Z5962,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,Z6811,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,Z7061,(R u65 Z69 65)⟩,⟨Z907,Z4556,Z907,Z907⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5417 u62 62) u63 63),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2298 45),Z6206,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z263,Z3550,Z7285,Z263⟩,⟨Z1017,(R Z4824 u62 62),Z1017,Z1017⟩,⟨Z1736,(R Z5550 u63 63),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6452,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3978,Z7571,(R u80 Z396 80)⟩,⟨Z1154,(R Z5114 u63 63),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5712 u32 32) u48 48),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6648,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4295 u48 48),Z7760,(R u12 Z585 12)⟩,⟨Z1321,(R (R Z5263 u32 32) u48 48),Z1321,Z1321⟩,⟨Z2162,Z6004,Z2162,Z2162⟩,⟨(R Z2998 u124 124),Z6837,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,Z7128,(R u65 Z116 65)⟩,⟨Z936,(R (R Z4701 u48 48) u62 62),Z936,Z936⟩,⟨(R u29 Z1483 29),(R Z5452 u62 62),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6251,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z297,Z3595,Z7348,Z297⟩,⟨Z1033,(R Z4850 u32 32),Z1033,Z1033⟩,⟨(R Z1788 u39 39),(R Z5597 u63 63),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6488,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,(R Z4030 u48 48),Z7634,Z466⟩,⟨Z1181,(R (R Z5147 u32 32) u63 63),Z1181,Z1181⟩,⟨(R u104 Z1963 104),Z5754,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2783 u120 120),Z6684,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4368 u63 63),Z7828,(R Z693 u16 16)⟩,⟨Z1353,(R Z5301 u62 62),Z1353,Z1353⟩,⟨Z2185,Z6046,Z2185,Z2185⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6875,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3076 60),Z6975,(R u65 Z24 65)⟩,⟨(R u80 Z807 80),(R Z4452 u48 48),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1389,Z5345,Z1389,Z1389⟩,⟨Z2230,Z6114,Z2230,Z2230⟩⟩,⟨⟨Z173,Z3463,Z7203,Z173⟩,⟨Z984,Z4774,Z984,Z984⟩,⟨(R u93 Z1581 93),(R Z5493 u63 63),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),Z6366,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z343,Z3708,Z7496,Z343⟩,⟨Z1095,(R Z4892 u62 62),Z1095,Z1095⟩,⟨Z1838,(R (R Z5646 u48 48) u63 63),Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6544,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4172 u48 48),Z7690,(R u12 Z517 12)⟩,⟨(R u56 Z1214 56),(R Z5203 u48 48),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z5842 u63 63),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u56 Z2853 56),Z6770,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3260 u128 128),Z7004,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4518 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1409,(R Z5385 u48 48),Z1409,Z1409⟩,⟨(R u12 Z2257 12),Z6172,(R u12 Z2257 12),(R u12 Z2257 12)⟩⟩,⟨⟨(R u65 Z239 65),Z3512,Z7248,(R u65 Z239 65)⟩,⟨Z1001,Z4803,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5532 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6416,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨Z382,Z3830,Z7525,Z382⟩,⟨Z1128,Z5089,Z1128,Z1128⟩,⟨(R u104 Z1856 104),(R Z5688 u48 48),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6584,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4250 u63 63),Z7724,(R Z562 u76 76)⟩,⟨(R Z1252 u120 120),(R Z5245 u62 62),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z2116 109),Z5974,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z6819,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z7100,Z88⟩,⟨Z922,(R Z4588 u63 63),Z922,Z922⟩,⟨Z1444,Z5425,Z1444,Z1444⟩,⟨(R u45 Z2303 45),Z6214,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z270,Z3566,Z7320,Z270⟩,⟨Z1021,Z4829,Z1021,Z1021⟩,⟨Z1755,(R Z5558 u63 63),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6460,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3992,Z7581,(R u1 Z408 1)⟩,⟨Z1165,(R Z5122 u48 48),Z1165,Z1165⟩,⟨(R Z1945 u40 40),(R (R Z5720 u32 32) u48 48),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2734,Z6660,Z2734,Z2734⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4310 u63 63),Z7779,(R (R u12 Z590 12) u16 16)⟩,⟨Z1328,Z5270,Z1328,Z1328⟩,⟨Z2170,Z6012,Z2170,Z2170⟩,⟨Z3037,Z6843,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,Z7139,(R u65 Z126 65)⟩,⟨Z953,(R (R Z4705 u48 48) u63 63),Z953,Z953⟩,⟨(R u93 Z1492 93),(R Z5458 u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6258,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z303,Z3633,Z7355,Z303⟩,⟨Z1037,(R (R Z4857 u32 32) u62 62),Z1037,Z1037⟩,⟨(R u103 Z1798 103),(R (R Z5606 u32 32) u62 62),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),Z6500,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z476,(R Z4043 u62 62),Z7640,Z476⟩,⟨Z1192,(R Z5155 u62 62),Z1192,Z1192⟩,⟨Z1975,(R Z5769 u48 48),Z1975,Z1975⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z708 80),Z4382,Z7835,(R u80 Z708 80)⟩,⟨(R Z1358 u94 94),(R (R Z5312 u62 62) u63 63),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6903,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3147 93) 109),Z6980,(R u65 Z28 65)⟩,⟨(R u80 Z817 80),(R Z4471 u32 32),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨Z2235,Z6128,Z2235,Z2235⟩⟩,⟨⟨Z186,Z3488,Z7215,Z186⟩,⟨Z989,Z4784,Z989,Z989⟩,⟨(R u93 Z1591 93),(R (R Z5501 u48 48) u62 62),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6382,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z347,Z3718,Z7505,Z347⟩,⟨Z1108,(R (R Z4903 u62 62) u63 63),Z1108,Z1108⟩,⟨(R Z1844 u40 40),(R Z5656 u32 32),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2603 113),Z6552,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z524,Z4194,Z7698,Z524⟩,⟨Z1228,Z5212,Z1228,Z1228⟩,⟨(R u104 Z2067 104),(R (R Z5856 u48 48) u63 63),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2893,Z6793,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z7020,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4531 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1413,(R Z5398 u48 48),Z1413,Z1413⟩,⟨Z2270,Z6187,Z2270,Z2270⟩⟩,⟨⟨Z250,Z3531,Z7258,Z250⟩,⟨Z1005,(R Z4811 u62 62),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5537 u32 32) u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3858,Z7546,(R u80 Z387 80)⟩,⟨Z1137,(R Z5097 u48 48),Z1137,Z1137⟩,⟨Z1860,(R Z5696 u62 62),Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z6596,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4258,Z7736,(R u12 Z568 12)⟩,⟨Z1278,Z5252,Z1278,Z1278⟩,⟨Z2136,Z5984,Z2136,Z2136⟩,⟨Z2990,Z6826,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7111,(R u1 Z92 1)⟩,⟨Z926,(R Z4615 u62 62),Z926,Z926⟩,⟨(R (R Z1464 u76 76) u124 124),Z5433,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z289,Z3572,Z7332,Z289⟩,⟨Z1025,(R Z4837 u63 63),Z1025,Z1025⟩,⟨Z1761,(R Z5575 u62 62),Z1761,Z1761⟩,⟨Z2522,Z6472,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z441 65),(R Z4007 u32 32),Z7598,(R u65 Z441 65)⟩,⟨Z1171,(R Z5133 u48 48),Z1171,Z1171⟩,⟨Z1949,(R (R Z5736 u32 32) u62 62),Z1949,Z1949⟩,⟨Z2769,Z6668,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4332,Z7788,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1336,(R Z5276 u63 63),Z1336,Z1336⟩,⟨Z2176,Z6020,Z2176,Z2176⟩,⟨Z3044,Z6851,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,Z7155,(R u65 Z130 65)⟩,⟨Z960,(R (R Z4730 u62 62) u63 63),Z960,Z960⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6270,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3642,Z7363,(R Z322 u39 39)⟩,⟨Z1041,Z4862,Z1041,Z1041⟩,⟨(R u103 Z1810 103),(R Z5615 u62 62),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),Z6510,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z502,Z4130,Z7646,Z502⟩,⟨Z1197,(R Z5163 u62 62),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5778 u63 63),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2829 103),Z6736,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z745 u16 16),Z4396,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1369,Z5318,Z1369,Z1369⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨(R u60 Z3061 60),Z6908,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3066 60),Z6948,(R u1 Z8 1)⟩,⟨(R u80 Z755 80),(R Z4414 u62 62),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1380,Z5328,Z1380,Z1380⟩,⟨Z2217,Z6080,Z2217,Z2217⟩⟩,⟨⟨(R u12 Z150 12),Z3452,Z7174,(R u12 Z150 12)⟩,⟨Z970,(R Z4763 u48 48),Z970,Z970⟩,⟨(R u29 Z1506 29),Z5474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z6284,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3654,Z7386,(R u103 Z330 103)⟩,⟨(R u29 Z1057 29),(R Z4871 u48 48),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,(R Z5624 u63 63),Z1822,Z1822⟩,⟨Z2575,Z6520,Z2575,Z2575⟩⟩,⟨⟨(R Z509 u76 76),(R Z4146 u32 32),Z7667,(R Z509 u76 76)⟩,⟨Z1202,(R Z5181 u62 62),Z1202,Z1202⟩,⟨(R u103 Z2016 103),(R Z5800 u62 62),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2841 56),Z6752,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3207 u94 94) u128 128),Z6989,(R u65 Z34 65)⟩,⟨(R u80 (R Z825 u76 76) 80),(R Z4495 u48 48),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1402,(R (R Z5371 u32 32) u62 62),Z1402,Z1402⟩,⟨Z2240,Z6144,Z2240,Z2240⟩⟩,⟨⟨(R Z192 u76 76),Z3498,Z7231,(R Z192 u76 76)⟩,⟨Z994,(R Z4794 u48 48),Z994,Z994⟩,⟨Z1637,(R Z5521 u32 32),Z1637,Z1637⟩,⟨(R u109 Z2421 109),Z6403,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z365,Z3765,Z7512,Z365⟩,⟨Z1118,(R Z5068 u48 48),Z1118,Z1118⟩,⟨(R u104 Z1849 104),Z5666,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2614 113),Z6562,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z555,(R Z4211 u32 32),Z7712,Z555⟩,⟨Z1235,(R Z5221 u63 63),Z1235,Z1235⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6806,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7057,(R u65 Z66 65)⟩,⟨Z901,(R (R Z4550 u32 32) u63 63),Z901,Z901⟩,⟨(R u60 Z1422 60),(R Z5407 u63 63),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6196,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨Z259,Z3540,Z7278,Z259⟩,⟨Z1014,Z4819,Z1014,Z1014⟩,⟨Z1733,Z5545,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6442,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3868,Z7559,(R u80 Z393 80)⟩,⟨(R Z1146 u94 94),Z5109,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1868,(R Z5708 u32 32),Z1868,Z1868⟩,⟨(R (R Z2680 u120 120) u124 124),Z6640,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4278,Z7751,(R u12 Z579 12)⟩,⟨(R u93 Z1293 93),(R Z5259 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z5994,Z2158,Z2158⟩,⟨(R Z2995 u124 124),Z6833,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3384,Z7122,(R u1 Z103 1)⟩,⟨Z932,(R Z4666 u62 62),Z932,Z932⟩,⟨(R u29 Z1473 29),(R Z5442 u63 63),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6247,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z294,Z3589,Z7341,Z294⟩,⟨Z1030,(R Z4847 u62 62),Z1030,Z1030⟩,⟨Z1774,Z5592,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6482,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z460 12),Z4012,Z7623,(R u12 Z460 12)⟩,⟨Z1178,(R Z5142 u32 32),Z1178,Z1178⟩,⟨Z1960,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1960,Z1960⟩,⟨Z2780,Z6681,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4352 u48 48),Z7823,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1347,(R Z5296 u62 62),Z1347,Z1347⟩,⟨Z2182,Z6035,Z2182,Z2182⟩,⟨(R Z3049 u124 124),Z6866,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3070 60) 64),Z6959,(R u65 Z21 65)⟩,⟨Z776,Z4442,Z776,Z776⟩,⟨Z1384,(R Z5338 u62 62),Z1384,Z1384⟩,⟨Z2224,Z6102,Z2224,Z2224⟩⟩,⟨⟨Z160,Z3458,Z7181,Z160⟩,⟨Z980,Z4770,Z980,Z980⟩,⟨(R u29 Z1565 29),(R Z5480 u63 63),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6356,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3675,Z7490,(R u103 Z336 103)⟩,⟨(R u93 Z1082 93),(R Z4887 u62 62),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R Z5641 u62 62),Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6534,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z513 12),Z4162,Z7671,(R u12 Z513 12)⟩,⟨(R u56 Z1208 56),(R (R Z5192 u62 62) u63 63),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u103 Z2029 103),(R (R Z5810 u48 48) u63 63),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 Z2847 56),Z6766,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3255,Z6995,(R u1 Z38 1)⟩,⟨(R u80 (R Z829 u76 76) 80),(R Z4514 u32 32),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1406,(R Z5377 u48 48),Z1406,Z1406⟩,⟨(R u12 Z2246 12),Z6154,(R u12 Z2246 12),(R u12 Z2246 12)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,Z7242,(R u65 Z221 65)⟩,⟨Z998,Z4800,Z998,Z998⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5527 u48 48),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6410,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3810,Z7517,(R (R Z379 u16 16) u40 40)⟩,⟨Z1124,Z5081,Z1124,Z1124⟩,⟨Z1853,(R Z5675 u48 48),Z1853,Z1853⟩,⟨Z2626,Z6578,Z2626,Z2626⟩⟩,⟨⟨(R Z559 u76 76),(R Z4234 u48 48),Z7716,(R Z559 u76 76)⟩,⟨Z1244,Z5237,Z1244,Z1244⟩,⟨(R u45 Z2096 45),Z5964,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z2950 60),Z6812,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,Z7083,(R u65 Z70 65)⟩,⟨Z908,(R Z4583 u62 62),Z908,Z908⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5418,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2299 45),Z6208,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z267,Z3555,Z7308,Z267⟩,⟨Z1018,(R Z4825 u63 63),Z1018,Z1018⟩,⟨Z1737,Z5553,Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6454,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3986,Z7572,(R u104 (R u80 Z397 80) 104)⟩,⟨Z1155,(R Z5116 u32 32),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5715 u32 32) u62 62),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6654,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4296 u48 48),Z7761,(R (R u12 Z587 12) u16 16)⟩,⟨Z1322,(R (R Z5266 u32 32) u62 62),Z1322,Z1322⟩,⟨Z2164,Z6006,Z2164,Z2164⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,Z7130,(R u65 Z117 65)⟩,⟨Z941,(R (R Z4702 u48 48) u62 62),Z941,Z941⟩,⟨(R u93 Z1489 93),(R Z5453 u63 63),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6252,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z298,Z3613,Z7349,Z298⟩,⟨Z1034,(R Z4852 u32 32),Z1034,Z1034⟩,⟨Z1789,(R Z5598 u32 32),Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6494,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4031 u48 48),Z7636,(R u12 Z471 12)⟩,⟨Z1184,Z5148,Z1184,Z1184⟩,⟨(R u104 Z1966 104),(R Z5759 u62 62),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2784 u120 120),Z6692,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4378 u32 32),Z7830,(R Z694 u16 16)⟩,⟨(R Z1354 u94 94),(R Z5302 u63 63),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2186,Z6050,Z2186,Z2186⟩,⟨(R u60 Z3054 60),Z6876,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3124 29) 45),Z6976,(R u65 Z25 65)⟩,⟨(R u80 Z811 80),(R Z4462 u62 62),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1390,(R Z5347 u48 48),Z1390,Z1390⟩,⟨Z2231,Z6118,Z2231,Z2231⟩⟩,⟨⟨Z177,Z3464,Z7204,Z177⟩,⟨Z985,Z4778,Z985,Z985⟩,⟨(R u93 Z1582 93),(R Z5494 u48 48),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩⟩,⟨⟨(R u103 Z344 103),Z3710,Z7501,(R u103 Z344 103)⟩,⟨Z1096,(R Z4893 u63 63),Z1096,Z1096⟩,⟨(R Z1840 u40 40),(R (R Z5652 u62 62) u63 63),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2590 49),Z6546,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4182 u62 62),Z7691,(R u12 Z518 12)⟩,⟨(R u56 Z1217 56),(R Z5206 u62 62),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5845 u48 48) u62 62),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6772,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3261 u128 128),Z7016,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4519 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1410,(R Z5388 u62 62),Z1410,Z1410⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6178,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩⟩,⟨⟨Z244,Z3527,Z7250,Z244⟩,⟨Z1002,Z4806,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5533 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3832,Z7532,(R u104 Z383 104)⟩,⟨Z1131,(R Z5091 u32 32),Z1131,Z1131⟩,⟨(R u104 Z1857 104),(R Z5691 u62 62),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u60 Z2648 60),Z6586,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4254,Z7725,(R Z563 u76 76)⟩,⟨(R Z1253 u120 120),(R Z5246 u63 63),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6820,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,Z7107,(R u1 Z89 1)⟩,⟨Z923,Z4593,Z923,Z923⟩,⟨Z1450,(R Z5426 u48 48),Z1450,Z1450⟩,⟨(R u45 Z2304 45),Z6218,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z276,Z3568,Z7321,Z276⟩,⟨Z1022,Z4831,Z1022,Z1022⟩,⟨Z1756,(R Z5567 u48 48),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6466,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z429,Z3994,Z7582,Z429⟩,⟨Z1167,(R Z5125 u62 62),Z1167,Z1167⟩,⟨(R Z1946 u40 40),(R (R Z5723 u32 32) u62 62),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2750 56),Z6662,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4314,Z7780,(R (R u12 Z591 12) u16 16)⟩,⟨Z1330,Z5271,Z1330,Z1330⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z3038,Z6845,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,Z7152,(R u65 Z127 65)⟩,⟨Z954,(R (R Z4706 u48 48) u63 63),Z954,Z954⟩,⟨(R u93 Z1493 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6260,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z306,Z3635,Z7356,Z306⟩,⟨Z1038,(R (R Z4858 u32 32) u63 63),Z1038,Z1038⟩,⟨Z1799,(R (R Z5607 u32 32) u63 63),Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6506,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z478,(R Z4046 u63 63),Z7641,Z478⟩,⟨Z1193,(R Z5156 u63 63),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5772 u62 62),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u56 Z2791 56),Z6719,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u80 Z712 80),Z4383,Z7844,(R u80 Z712 80)⟩,⟨(R Z1359 u94 94),Z5313,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2197,Z6060,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6904,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3150 93) 109),Z6985,(R u65 Z29 65)⟩,⟨(R u80 Z818 80),Z4474,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1395,(R Z5358 u48 48),Z1395,Z1395⟩,⟨Z2236,Z6130,Z2236,Z2236⟩⟩,⟨⟨(R Z188 u76 76),Z3489,Z7216,(R Z188 u76 76)⟩,⟨Z990,Z4785,Z990,Z990⟩,⟨(R u93 Z1592 93),(R (R Z5502 u48 48) u63 63),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z6386,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z353,Z3719,Z7506,Z353⟩,⟨Z1111,Z5060,Z1111,Z1111⟩,⟨(R u104 Z1845 104),(R Z5657 u32 32),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2604 113),Z6554,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z525,Z4198,Z7699,Z525⟩,⟨Z1229,Z5213,Z1229,Z1229⟩,⟨(R u104 Z2069 104),(R (R Z5862 u62 62) u63 63),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u49 Z2895 49),Z6794,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,Z7022,(R u65 Z62 65)⟩,⟨Z883,(R (R Z4534 u32 32) u48 48),Z883,Z883⟩,⟨Z1415,(R Z5401 u62 62),Z1415,Z1415⟩,⟨Z2273,Z6188,Z2273,Z2273⟩⟩,⟨⟨Z251,Z3533,Z7259,Z251⟩,⟨Z1006,(R Z4812 u63 63),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5540 u32 32) u62 62),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3859,Z7547,(R u104 (R u80 Z388 80) 104)⟩,⟨Z1140,(R Z5100 u62 62),Z1140,Z1140⟩,⟨(R u104 Z1861 104),(R Z5697 u63 63),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6630,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4265,Z7738,(R u12 Z569 12)⟩,⟨(R u93 Z1281 93),(R Z5253 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z5986,Z2150,Z2150⟩,⟨Z2991,Z6827,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,Z7112,(R u1 Z99 1)⟩,⟨Z927,(R Z4619 u63 63),Z927,Z927⟩,⟨(R (R Z1465 u76 76) u124 124),Z5434,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z6238,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z290,Z3574,Z7334,Z290⟩,⟨Z1026,(R Z4838 u32 32),Z1026,Z1026⟩,⟨Z1762,(R Z5576 u63 63),Z1762,Z1762⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u32 32),Z7612,(R u65 Z446 65)⟩,⟨Z1172,(R Z5137 u63 63),Z1172,Z1172⟩,⟨(R Z1950 u40 40),(R (R Z5737 u32 32) u63 63),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2770,Z6674,Z2770,Z2770⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4334,Z7789,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1337,Z5279,Z1337,Z1337⟩,⟨Z2177,Z6022,Z2177,Z2177⟩,⟨Z3045,Z6853,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z139,Z3434,Z7156,Z139⟩,⟨Z962,(R (R Z4731 u62 62) u63 63),Z962,Z962⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6272,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3644,Z7364,(R Z323 u39 39)⟩,⟨Z1042,(R Z4863 u48 48),Z1042,Z1042⟩,⟨Z1815,(R Z5616 u63 63),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z4132,Z7653,Z504⟩,⟨Z1198,(R Z5164 u63 63),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5781 u48 48) u62 62),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2830 103),Z6737,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4401 u48 48),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1370,Z5320,Z1370,Z1370⟩,⟨Z2211,Z6068,Z2211,Z2211⟩,⟨(R u60 Z3062 60),Z6910,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3067 60),Z6950,(R u1 Z18 1)⟩,⟨(R u80 Z756 80),(R Z4415 u62 62),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1381,Z5330,Z1381,Z1381⟩,⟨Z2218,Z6082,Z2218,Z2218⟩⟩,⟨⟨(R u12 Z152 12),Z3454,Z7175,(R u12 Z152 12)⟩,⟨Z971,(R Z4766 u62 62),Z971,Z971⟩,⟨(R u29 Z1508 29),Z5475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6288,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z332,Z3656,Z7389,Z332⟩,⟨(R u93 Z1070 93),(R Z4874 u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R Z5633 u48 48),Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6523,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z510,(R Z4147 u32 32),Z7668,Z510⟩,⟨Z1204,(R Z5182 u63 63),Z1204,Z1204⟩,⟨(R u103 Z2019 103),(R Z5805 u62 62),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6753,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3208 u94 94) u128 128),Z6990,Z35⟩,⟨(R u80 (R Z826 u76 76) 80),(R Z4496 u48 48),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1403,(R (R Z5372 u32 32) u63 63),Z1403,Z1403⟩,⟨Z2241,Z6146,Z2241,Z2241⟩⟩,⟨⟨(R Z193 u76 76),Z3500,Z7232,(R Z193 u76 76)⟩,⟨Z995,(R Z4797 u62 62),Z995,Z995⟩,⟨(R u80 Z1638 80),Z5522,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6404,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3767,Z7513,(R Z374 u16 16)⟩,⟨Z1119,(R Z5071 u62 62),Z1119,Z1119⟩,⟨(R u104 Z1850 104),(R Z5667 u48 48),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2615 113),Z6564,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z556,Z4213,Z7713,Z556⟩,⟨Z1238,Z5229,Z1238,Z1238⟩,⟨(R u45 Z2084 45),Z5958,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z6807,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z7058,(R u65 Z67 65)⟩,⟨Z904,(R (R Z4551 u32 32) u63 63),Z904,Z904⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5410 u48 48) u62 62),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6198,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩⟩,⟨⟨Z261,Z3542,Z7279,Z261⟩,⟨Z1015,Z4820,Z1015,Z1015⟩,⟨Z1734,(R Z5546 u48 48),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3875,Z7567,(R u104 (R u80 Z394 80) 104)⟩,⟨(R Z1147 u94 94),(R Z5110 u48 48),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5710 u32 32),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z6644,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4293 u48 48),Z7752,(R u12 Z580 12)⟩,⟨Z1304,(R Z5261 u32 32),Z1304,Z1304⟩,⟨Z2159,Z5996,Z2159,Z2159⟩,⟨(R Z2996 u124 124),Z6834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,Z7123,(R u1 Z104 1)⟩,⟨Z933,(R Z4668 u62 62),Z933,Z933⟩,⟨(R u29 Z1474 29),Z5448,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6248,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z295,Z3591,Z7346,Z295⟩,⟨Z1031,(R Z4848 u63 63),Z1031,Z1031⟩,⟨(R Z1786 u39 39),(R Z5593 u48 48),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z6484,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z462 12),Z4016,Z7625,(R u12 Z462 12)⟩,⟨Z1179,(R (R Z5143 u32 32) u48 48),Z1179,Z1179⟩,⟨(R u104 Z1961 104),(R (R (R Z5746 u32 32) u48 48) u63 63),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2781 u120 120),Z6682,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z671,(R Z4362 u62 62),Z7824,Z671⟩,⟨Z1348,(R Z5297 u63 63),Z1348,Z1348⟩,⟨Z2183,Z6036,Z2183,Z2183⟩,⟨(R Z3050 u124 124),Z6867,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3071 60) 64),Z6971,(R u65 Z22 65)⟩,⟨(R u80 Z805 80),(R Z4450 u48 48),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1385,(R Z5339 u63 63),Z1385,Z1385⟩,⟨Z2225,Z6104,Z2225,Z2225⟩⟩,⟨⟨(R u12 Z161 12),Z3460,Z7182,(R u12 Z161 12)⟩,⟨Z981,Z4772,Z981,Z981⟩,⟨(R u29 Z1567 29),(R Z5489 u48 48),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6358,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z340,Z3679,Z7494,Z340⟩,⟨(R u93 Z1083 93),(R Z4888 u63 63),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R Z5642 u63 63),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4170 u48 48),Z7680,(R u12 Z515 12)⟩,⟨(R u56 Z1211 56),Z5193,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5816 u62 62) u63 63),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6767,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3258 u128 128),Z7002,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4515 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1407,(R Z5380 u62 62),Z1407,Z1407⟩,⟨(R u12 Z2251 12),Z6156,(R u12 Z2251 12),(R u12 Z2251 12)⟩⟩,⟨⟨(R u65 Z226 65),Z3508,Z7243,(R u65 Z226 65)⟩,⟨Z999,Z4801,Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5530 u62 62),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2472 104),Z6412,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z380,Z3821,Z7518,Z380⟩,⟨Z1125,(R Z5083 u48 48),Z1125,Z1125⟩,⟨Z1854,(R Z5678 u62 62),Z1854,Z1854⟩,⟨Z2628,Z6580,Z2628,Z2628⟩⟩,⟨⟨(R Z560 u76 76),(R Z4236 u48 48),Z7718,(R Z560 u76 76)⟩,⟨(R Z1250 u120 120),Z5241,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u109 Z2110 109),Z5966,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2961 60),Z6813,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z7084,(R u65 Z71 65)⟩,⟨Z920,(R Z4586 u63 63),Z920,Z920⟩,⟨Z1440,(R Z5420 u32 32),Z1440,Z1440⟩,⟨(R u45 Z2300 45),Z6210,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z268,Z3563,Z7309,Z268⟩,⟨Z1019,(R Z4827 u32 32),Z1019,Z1019⟩,⟨Z1753,(R Z5554 u48 48),Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6456,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3988,Z7575,(R u104 Z398 104)⟩,⟨Z1158,Z5117,Z1158,Z1158⟩,⟨Z1924,(R (R Z5716 u32 32) u63 63),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6656,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4306 u62 62),Z7776,(R (R u12 Z588 12) u16 16)⟩,⟨Z1323,(R (R Z5267 u32 32) u63 63),Z1323,Z1323⟩,⟨Z2165,Z6008,Z2165,Z2165⟩,⟨(R u60 Z3009 60),Z6841,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3394,Z7131,(R u65 Z118 65)⟩,⟨Z942,(R (R Z4703 u48 48) u62 62),Z942,Z942⟩,⟨(R u93 Z1490 93),(R Z5454 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6254,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z299,Z3620,Z7351,Z299⟩,⟨Z1035,(R Z4853 u32 32),Z1035,Z1035⟩,⟨(R Z1791 u39 39),(R Z5601 u32 32),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z6496,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4032 u48 48),Z7637,(R u12 Z472 12)⟩,⟨Z1187,Z5150,Z1187,Z1187⟩,⟨Z1967,(R Z5760 u63 63),Z1967,Z1967⟩,⟨Z2785,Z6694,Z2785,Z2785⟩⟩,⟨⟨(R Z695 u16 16),(R Z4379 u32 32),Z7833,(R Z695 u16 16)⟩,⟨(R Z1355 u94 94),(R (R Z5305 u48 48) u62 62),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2187,Z6054,Z2187,Z2187⟩,⟨(R u60 Z3055 60),Z6894,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3125 29) 45),Z6977,(R u65 Z26 65)⟩,⟨(R u80 Z812 80),(R Z4466 u63 63),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1391,(R Z5350 u62 62),Z1391,Z1391⟩,⟨Z2232,Z6122,Z2232,Z2232⟩⟩,⟨⟨Z179,Z3465,Z7209,Z179⟩,⟨Z986,(R Z4782 u62 62),Z986,Z986⟩,⟨(R u93 Z1583 93),(R Z5497 u62 62),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6374,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3715,Z7502,(R u103 Z345 103)⟩,⟨Z1106,(R (R Z4896 u48 48) u62 62),Z1106,Z1106⟩,⟨(R Z1841 u40 40),(R Z5653 u32 32),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2591 49),Z6548,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4183 u62 62),Z7692,(R u12 Z519 12)⟩,⟨(R u56 Z1220 56),(R Z5207 u63 63),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5846 u48 48) u63 63),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6773,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3263,Z7017,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4526 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1411,(R Z5389 u63 63),Z1411,Z1411⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6182,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩⟩,⟨⟨Z247,Z3528,Z7251,Z247⟩,⟨Z1003,Z4807,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5535 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6424,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3854,Z7533,(R u80 Z384 80)⟩,⟨Z1133,Z5092,Z1133,Z1133⟩,⟨Z1858,(R Z5692 u63 63),Z1858,Z1858⟩,⟨Z2664,Z6588,Z2664,Z2664⟩⟩,⟨⟨Z564,Z4256,Z7734,Z564⟩,⟨Z1254,(R Z5247 u32 32),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z6822,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,Z7108,(R u1 Z90 1)⟩,⟨Z924,(R Z4603 u48 48),Z924,Z924⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5429 u62 62),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2306 45),Z6220,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z285,Z3569,Z7323,Z285⟩,⟨Z1023,(R Z4833 u48 48),Z1023,Z1023⟩,⟨Z1759,(R Z5570 u62 62),Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z6468,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3998,Z7583,(R u65 Z434 65)⟩,⟨Z1169,(R Z5126 u63 63),Z1169,Z1169⟩,⟨(R Z1947 u40 40),(R (R Z5724 u32 32) u63 63),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2759 u62 62),Z6664,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z618,Z4316,Z7782,Z618⟩,⟨Z1333,(R Z5272 u48 48),Z1333,Z1333⟩,⟨Z2172,Z6016,Z2172,Z2172⟩,⟨Z3042,Z6849,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3401,Z7153,(R u65 Z128 65)⟩,⟨Z957,(R (R Z4707 u48 48) u63 63),Z957,Z957⟩,⟨(R u93 Z1494 93),(R (R Z5462 u32 32) u62 62),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6266,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z308,Z3639,Z7357,Z308⟩,⟨Z1039,Z4859,Z1039,Z1039⟩,⟨(R u103 Z1808 103),Z5608,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z6507,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,(R Z4047 u63 63),Z7643,Z491⟩,⟨Z1195,Z5158,Z1195,Z1195⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5773 u63 63),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6720,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4384,Z7846,(R Z722 u94 94)⟩,⟨Z1360,Z5314,Z1360,Z1360⟩,⟨Z2198,Z6062,Z2198,Z2198⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6905,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3151 93) 109),Z6986,(R u65 Z30 65)⟩,⟨(R u80 Z819 80),Z4476,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1396,(R Z5361 u62 62),Z1396,Z1396⟩,⟨Z2237,Z6134,Z2237,Z2237⟩⟩,⟨⟨(R Z189 u76 76),Z3491,Z7221,(R Z189 u76 76)⟩,⟨Z991,Z4789,Z991,Z991⟩,⟨(R u93 Z1593 93),(R (R Z5508 u62 62) u63 63),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6390,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z354,Z3724,Z7507,Z354⟩,⟨Z1114,Z5061,Z1114,Z1114⟩,⟨Z1846,(R (R Z5658 u32 32) u48 48),Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6556,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z531,Z4202,Z7700,Z531⟩,⟨Z1230,Z5216,Z1230,Z1230⟩,⟨(R u104 Z2071 104),(R (R (R Z5868 u48 48) u62 62) u63 63),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2921 113),Z6795,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z7029,(R u65 Z63 65)⟩,⟨Z894,(R (R Z4535 u32 32) u48 48),Z894,Z894⟩,⟨(R u12 Z1416 12),(R Z5402 u63 63),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2279,Z6190,Z2279,Z2279⟩⟩,⟨⟨Z255,Z3536,Z7272,Z255⟩,⟨Z1007,(R Z4815 u32 32),Z1007,Z1007⟩,⟨Z1712,(R (R Z5541 u32 32) u63 63),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3860,Z7548,(R u104 Z389 104)⟩,⟨(R Z1142 u94 94),(R Z5101 u63 63),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1862 104),(R (R Z5700 u48 48) u62 62),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2677 u120 120),Z6632,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4270 u32 32),Z7739,(R u12 Z573 12)⟩,⟨(R u93 Z1286 93),(R Z5256 u62 62),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z5988,Z2151,Z2151⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,Z7113,(R u1 Z100 1)⟩,⟨Z929,(R Z4654 u48 48),Z929,Z929⟩,⟨(R u29 Z1468 29),Z5436,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6242,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z291,Z3575,Z7336,Z291⟩,⟨Z1027,Z4839,Z1027,Z1027⟩,⟨Z1763,(R (R Z5579 u48 48) u62 62),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6475,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4009,Z7614,(R u65 Z447 65)⟩,⟨Z1173,(R Z5138 u32 32),Z1173,Z1173⟩,⟨(R u104 Z1951 104),(R (R Z5738 u32 32) u48 48),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2777,Z6676,Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4336,Z7818,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1341,(R Z5280 u48 48),Z1341,Z1341⟩,⟨Z2178,Z6024,Z2178,Z2178⟩,⟨(R Z3046 u124 124),Z6863,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3436,Z7158,Z141⟩,⟨Z967,Z4755,Z967,Z967⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6274,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z324 u39 39),Z3645,Z7377,(R Z324 u39 39)⟩,⟨(R u29 Z1044 29),(R Z4866 u62 62),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6514,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4134,Z7654,(R Z506 u76 76)⟩,⟨Z1199,(R Z5173 u48 48),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5782 u48 48) u63 63),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2832 103),Z6741,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4402 u48 48),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1374,(R Z5322 u48 48),Z1374,Z1374⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6912,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3068 60),Z6952,(R u65 Z19 65)⟩,⟨(R u80 Z757 80),(R Z4418 u63 63),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1382,Z5333,Z1382,Z1382⟩,⟨Z2220,Z6086,Z2220,Z2220⟩⟩,⟨⟨(R u12 Z158 12),Z3455,Z7176,(R u12 Z158 12)⟩,⟨Z972,(R Z4767 u63 63),Z972,Z972⟩,⟨Z1553,(R Z5476 u48 48),Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z6350,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z334,Z3672,Z7390,Z334⟩,⟨(R u93 Z1076 93),(R Z4875 u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R Z5636 u62 62),Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6524,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z511 u76 76),Z4152,Z7669,(R Z511 u76 76)⟩,⟨(R u56 Z1205 56),(R (R Z5185 u48 48) u62 62),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2021 103),(R Z5806 u63 63),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2844 56),Z6757,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3209 u94 94),Z6992,(R u1 Z36 1)⟩,⟨(R u80 Z827 80),(R Z4510 u63 63),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1404,Z5373,Z1404,Z1404⟩,⟨Z2242,Z6148,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z195 1),Z3501,Z7238,(R u1 Z195 1)⟩,⟨Z996,(R Z4798 u63 63),Z996,Z996⟩,⟨(R u80 Z1640 80),Z5523,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6406,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3773,Z7515,(R (R Z377 u16 16) u40 40)⟩,⟨Z1121,(R Z5072 u63 63),Z1121,Z1121⟩,⟨(R u104 Z1851 104),(R Z5670 u62 62),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2616 113),Z6574,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,Z4214,Z7714,Z557⟩,⟨Z1239,(R Z5230 u48 48),Z1239,Z1239⟩,⟨(R u45 Z2090 45),Z5960,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2942,Z6809,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,Z7059,(R u65 Z68 65)⟩,⟨Z906,Z4553,Z906,Z906⟩,⟨(R u12 Z1427 12),(R (R Z5411 u48 48) u63 63),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2297 45),Z6200,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z262,Z3547,Z7280,Z262⟩,⟨Z1016,(R Z4821 u48 48),Z1016,Z1016⟩,⟨Z1735,(R Z5549 u62 62),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6450,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3881,Z7568,(R u104 Z395 104)⟩,⟨Z1148,(R Z5113 u62 62),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z5711 u32 32),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6646,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4294 u48 48),Z7754,(R u12 Z581 12)⟩,⟨Z1307,(R Z5262 u32 32),Z1307,Z1307⟩,⟨Z2161,Z6002,Z2161,Z2161⟩,⟨Z2997,Z6836,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,Z7125,(R u65 Z115 65)⟩,⟨Z934,(R Z4675 u48 48),Z934,Z934⟩,⟨(R u29 Z1477 29),(R Z5449 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6250,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z296,Z3593,Z7347,Z296⟩,⟨Z1032,(R Z4849 u32 32),Z1032,Z1032⟩,⟨(R Z1787 u39 39),(R Z5596 u62 62),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),Z6486,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z465,Z4024,Z7633,Z465⟩,⟨Z1180,(R (R Z5146 u32 32) u62 62),Z1180,Z1180⟩,⟨(R u104 Z1962 104),(R (R (R Z5752 u32 32) u62 62) u63 63),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2782 u120 120),Z6683,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4366 u63 63),Z7825,(R Z692 u16 16)⟩,⟨Z1349,(R Z5298 u48 48),Z1349,Z1349⟩,⟨Z2184,Z6038,Z2184,Z2184⟩,⟨Z3051,Z6869,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3072 60),Z6973,(R u65 Z23 65)⟩,⟨(R u80 Z806 80),(R Z4451 u48 48),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1388,(R Z5341 u32 32),Z1388,Z1388⟩,⟨Z2229,Z6106,Z2229,Z2229⟩⟩,⟨⟨Z164,Z3462,Z7183,Z164⟩,⟨Z983,(R Z4773 u32 32),Z983,Z983⟩,⟨(R u93 Z1580 93),(R Z5492 u62 62),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z6362,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3707,Z7495,(R u103 Z341 103)⟩,⟨Z1091,(R Z4889 u48 48),Z1091,Z1091⟩,⟨Z1834,(R (R Z5645 u48 48) u62 62),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6542,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4171 u48 48),Z7688,(R u12 Z516 12)⟩,⟨Z1213,Z5198,Z1213,Z1213⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5838 u48 48),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6768,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3259 u128 128),Z7003,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4516 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1408,(R Z5381 u63 63),Z1408,Z1408⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6160,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3510,Z7245,(R u65 Z232 65)⟩,⟨Z1000,(R Z4802 u32 32),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5531 u63 63),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6414,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨(R u80 Z381 80),Z3829,Z7524,(R u80 Z381 80)⟩,⟨Z1127,(R Z5087 u63 63),Z1127,Z1127⟩,⟨(R u104 Z1855 104),(R Z5679 u63 63),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6582,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4246 u62 62),Z7719,(R Z561 u76 76)⟩,⟨(R Z1251 u120 120),(R Z5242 u48 48),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2115 109),Z5968,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),Z6818,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z87,Z3341,Z7095,Z87⟩,⟨Z921,(R Z4587 u63 63),Z921,Z921⟩,⟨Z1441,Z5424,Z1441,Z1441⟩,⟨(R u45 Z2302 45),Z6212,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z269,Z3564,Z7313,Z269⟩,⟨Z1020,Z4828,Z1020,Z1020⟩,⟨Z1754,(R Z5557 u62 62),Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6458,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3990,Z7576,(R u104 (R u80 Z399 80) 104)⟩,⟨Z1160,Z5120,Z1160,Z1160⟩,⟨Z1943,(R Z5719 u32 32),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6658,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4308 u62 62),Z7777,(R u12 Z589 12)⟩,⟨Z1327,Z5268,Z1327,Z1327⟩,⟨Z2166,Z6010,Z2166,Z2166⟩,⟨(R Z3025 u63 63),Z6842,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,Z7138,(R u65 Z125 65)⟩,⟨Z943,(R (R Z4704 u48 48) u62 62),Z943,Z943⟩,⟨(R u93 Z1491 93),(R Z5455 u32 32),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6256,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z300,Z3632,Z7353,Z300⟩,⟨Z1036,(R (R Z4854 u32 32) u48 48),Z1036,Z1036⟩,⟨(R u103 Z1796 103),(R (R Z5603 u32 32) u48 48),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),Z6498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4042 u62 62),Z7638,(R u12 Z475 12)⟩,⟨Z1190,(R Z5152 u48 48),Z1190,Z1190⟩,⟨Z1969,Z5768,Z1969,Z1969⟩,⟨(R Z2786 u120 120),Z6696,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z696,Z4381,Z7834,Z696⟩,⟨(R Z1356 u94 94),(R (R Z5306 u48 48) u63 63),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2188,Z6055,Z2188,Z2188⟩,⟨(R u60 Z3056 60),Z6895,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3141 93) 109),Z6979,(R u65 Z27 65)⟩,⟨(R u80 Z813 80),(R Z4470 u32 32),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1392,(R Z5351 u63 63),Z1392,Z1392⟩,⟨Z2233,Z6126,Z2233,Z2233⟩⟩,⟨⟨Z183,Z3467,Z7212,Z183⟩,⟨Z988,(R Z4783 u63 63),Z988,Z988⟩,⟨(R u93 Z1590 93),(R Z5498 u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6378,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3716,Z7503,(R u103 Z346 103)⟩,⟨Z1107,(R (R Z4897 u48 48) u63 63),Z1107,Z1107⟩,⟨(R Z1843 u40 40),(R Z5654 u32 32),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4187 u63 63),Z7694,(R u12 Z522 12)⟩,⟨(R Z1222 u32 32),Z5210,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5855 u48 48) u62 62),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u56 (R Z2863 u40 40) 56),Z6774,(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z7019,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4530 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1412,Z5397,Z1412,Z1412⟩,⟨Z2269,Z6186,Z2269,Z2269⟩⟩,⟨⟨Z249,Z3530,Z7254,Z249⟩,⟨Z1004,(R Z4808 u48 48),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5536 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),Z6426,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3856,Z7534,(R u104 Z386 104)⟩,⟨Z1134,Z5093,Z1134,Z1134⟩,⟨Z1859,(R Z5693 u48 48),Z1859,Z1859⟩,⟨Z2670,Z6592,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z567 12),Z4257,Z7735,(R u12 Z567 12)⟩,⟨(R u29 Z1255 29),Z5248,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5982,Z2133,Z2133⟩,⟨Z2989,Z6823,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7109,(R u1 Z91 1)⟩,⟨Z925,(R Z4604 u48 48),Z925,Z925⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5430 u63 63),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2307 45),Z6224,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z287,Z3570,Z7325,Z287⟩,⟨Z1024,(R Z4836 u62 62),Z1024,Z1024⟩,⟨Z1760,(R Z5572 u48 48),Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4006 u32 32),Z7590,(R u65 Z440 65)⟩,⟨Z1170,Z5132,Z1170,Z1170⟩,⟨(R Z1948 u40 40),(R (R Z5733 u32 32) u48 48),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2768,Z6666,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4326 u32 32),Z7785,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1335,(R Z5275 u62 62),Z1335,Z1335⟩,⟨Z2175,Z6018,Z2175,Z2175⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3432,Z7154,(R u65 Z129 65)⟩,⟨Z959,(R (R Z4708 u48 48) u63 63),Z959,Z959⟩,⟨(R u93 Z1495 93),(R (R Z5463 u32 32) u63 63),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6268,Z2329,Z2329⟩⟩,⟨⟨Z321,Z3641,Z7360,Z321⟩,⟨Z1040,Z4861,Z1040,Z1040⟩,⟨(R u103 Z1809 103),Z5610,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6508,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z4126,Z7645,Z492⟩,⟨Z1196,(R Z5160 u48 48),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5777 u62 62),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u103 Z2827 103),Z6724,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨Z1368,Z5317,Z1368,Z1368⟩,⟨Z2199,Z6064,Z2199,Z2199⟩,⟨(R u60 Z3060 60),Z6906,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3201,Z6987,(R u65 Z31 65)⟩,⟨(R u80 Z823 80),Z4492,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1400,(R Z5362 u63 63),Z1400,Z1400⟩,⟨Z2238,Z6136,Z2238,Z2238⟩⟩,⟨⟨Z190,Z3495,Z7227,Z190⟩,⟨Z992,Z4792,Z992,Z992⟩,⟨(R u93 Z1594 93),(R Z5516 u48 48),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6394,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z356,Z3756,Z7509,Z356⟩,⟨Z1116,(R Z5062 u32 32),Z1116,Z1116⟩,⟨Z1847,(R (R Z5661 u32 32) u62 62),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6558,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z550,Z4206,Z7701,Z550⟩,⟨Z1232,(R Z5217 u48 48),Z1232,Z1232⟩,⟨(R u104 Z2074 104),Z5915,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2927 113),Z6800,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,Z7047,(R u65 Z64 65)⟩,⟨Z898,(R (R Z4536 u32 32) u48 48),Z898,Z898⟩,⟨(R u60 Z1417 60),(R Z5403 u48 48),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2290 u76 76),Z6192,(R Z2290 u76 76),(R Z2290 u76 76)⟩⟩,⟨⟨Z256,Z3538,Z7275,Z256⟩,⟨Z1008,Z4816,Z1008,Z1008⟩,⟨Z1723,Z5542,Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3861,Z7550,(R u80 Z390 80)⟩,⟨(R Z1143 u94 94),(R Z5104 u32 32),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1863 104),(R (R Z5701 u48 48) u63 63),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2678 u124 124),Z6634,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4274,Z7748,(R u12 Z574 12)⟩,⟨(R u93 Z1287 93),(R Z5257 u63 63),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z5990,Z2152,Z2152⟩,⟨(R Z2993 u124 124),Z6830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,Z7115,(R u1 Z101 1)⟩,⟨Z930,(R Z4655 u48 48),Z930,Z930⟩,⟨(R u29 Z1469 29),(R Z5438 u48 48),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6244,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z292,Z3577,Z7337,Z292⟩,⟨Z1028,Z4843,Z1028,Z1028⟩,⟨Z1765,(R (R Z5580 u48 48) u63 63),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z4010,Z7616,Z455⟩,⟨Z1175,(R Z5139 u32 32),Z1175,Z1175⟩,⟨(R u104 Z1953 104),(R (R Z5741 u32 32) u62 62),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2778,Z6678,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4350 u48 48),Z7820,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1342,(R Z5283 u62 62),Z1342,Z1342⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨(R Z3047 u124 124),Z6864,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3437,Z7160,(R u12 Z146 12)⟩,⟨Z968,(R Z4757 u32 32),Z968,Z968⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5471 u62 62),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2356 109),Z6278,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3649,Z7378,(R Z325 u39 39)⟩,⟨(R u29 Z1050 29),(R Z4867 u63 63),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1820,(R Z5620 u48 48),Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4136,Z7655,(R Z507 u76 76)⟩,⟨Z1200,(R Z5176 u62 62),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5788 u62 62) u63 63),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2833 103),Z6743,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4403 u48 48),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1375,(R Z5326 u63 63),Z1375,Z1375⟩,⟨Z2213,Z6076,Z2213,Z2213⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6925,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36824 ok36824)
