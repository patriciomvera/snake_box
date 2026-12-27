import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s39572 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2089211) (lf 96766553096206) (lf 90117)) (node (lf 90673421238059478307651620) (lf 963877533110681628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013061) (lf 774704903049543708) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 1130517865075179532) (lf 1876069) (lf 1876069))) (node (node (lf 4899020807) (lf 3162407) (lf 8707908119275567382548) (lf 4899020807)) (node (lf 12953460909) (lf 1116992774085738550) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 7527136367765052981292) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905372803273) (lf 16845684774) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5704687637) (lf 3359067) (lf 9076843009546522525732) (lf 5704687637)) (node (lf 1007677) (lf 1144050657881211000) (lf 1007677) (lf 1007677)) (node (lf 12618104422856248672278) (lf 9371765743541136310324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372026984762366017710) (lf 5460866824533992112136) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10773348927599370608674) (lf 13087637548) (lf 129755526299716) (lf 10773348927599370608674)) (node (lf 614467) (lf 123157516910646) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 1144019866924728384) (lf 6241820701) (lf 6241820701)) (node (lf 136905641205941) (lf 78074720927756) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1335443) (lf 14093884496544902398014) (lf 129751902421006) (lf 1335443)) (node (lf 130304812884109) (lf 94568939372588) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 9297969746852769595420) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 1130538755930636302) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888523) (lf 3391803) (lf 7305793441184017317910) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 1135012670153392192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 1135001672419491884) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727060930637) (lf 1044942873944719428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5838659603) (lf 3260771) (lf 114360350015526) (lf 5838659603)) (node (lf 1126004373065187498) (lf 136349911810076) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 135804653068439) (lf 9298077846437966217268) (lf 135804653068439) (lf 135804653068439)) (node (lf 13577312605488510795824) (lf 7231799291609604079624) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 56628540203047) (lf 13422362691) (lf 134153707094086) (lf 56628540203047)) (node (lf 112713432342661) (lf 13422411848) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338127) (lf 1080976068271784012) (lf 6510338127) (lf 6510338127)) (node (lf 66528440279127) (lf 7305658327697637818380) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 7674593213570546450452) (lf 11074084997)) (node (lf 61026049777679) (lf 107214061289518) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 8855355975473992138780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 9932333076) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 3342661) (lf 8707908120375079010326) (lf 112711552966797)) (node (lf 1098981675319574676) (lf 1080976073842098252) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 9371765740242601426990) (lf 1744981) (lf 1744981)) (node (lf 132507057823917) (lf 1130538759688732742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 237595) (lf 3277173) (lf 8707800048277673082928) (lf 237595)) (node (lf 12685058221) (lf 139649520484396) (lf 12685058221) (lf 12685058221)) (node (lf 136903762026697) (lf 9150485880549023481910) (lf 136903762026697) (lf 136903762026697)) (node (lf 1085497268139327664) (lf 7674728314962298044424) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8486322024707295297670) (lf 15033172035) (lf 1071986468182671468) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 14227767374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 193520556818512) (lf 9372081008709192351820) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310421719) (lf 1044953870201847820) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 8560181044298291658772) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 963877534721294388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 783720898397323308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282160193960349040712) (lf 1130500274499485732) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95667109314694) (lf 3211601) (lf 7305793448880598712356) (lf 95667109314694)) (node (lf 1107986125593821334) (lf 1117009268907638868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311307415701) (lf 1116988373153202222) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826572574767) (lf 1769595) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1564815) (lf 3506557) (lf 108864805060676) (lf 1564815)) (node (lf 1581247) (lf 109963242962996) (lf 1581247) (lf 1581247)) (node (lf 1810635) (lf 9371909859828724056118) (lf 1810635) (lf 1810635)) (node (lf 68727597867109) (lf 1071975467697684488) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 127555161325704) (lf 774704902311346204) (lf 127555161325704) (lf 127555161325704)) (node (lf 57729259986953) (lf 138552827412566) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1130511267736879112) (lf 1892581) (lf 1892581)) (node (lf 8121147497) (lf 82472901722126) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1106053) (lf 14020088513050675347548) (lf 107761669537806) (lf 1106053)) (node (lf 97318390292621) (lf 1116978477548462108) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 6715398554930970476572) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 1130538755796418572) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004101) (lf 3309863) (lf 134150351650836) (lf 13490004101)) (node (lf 1080969475564880044) (lf 1135007169977540662) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 9298023798844391161900) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150666052579048063176) (lf 138003206242352) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136283283) (lf 3539291) (lf 134151425392676) (lf 117110136283283)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 119311441748167) (lf 9150449850652492824628) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144045712696983726) (lf 7231763262812585050120) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12148121765) (lf 12080021539) (lf 8781587036667273412678) (lf 12148121765)) (node (lf 1663171) (lf 139650191573046) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 9150548936441364922432) (lf 15101305045) (lf 15101305045)) (node (lf 139104664330421) (lf 7674512144379207122956) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 1148555360443678910) (lf 7231799298206673846292) (lf 872488965)) (node (lf 8707709976289488486540) (lf 1008900885470511148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 9297978754052024352796) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 1130494775867523092) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3350935) (lf 7674737329858134196246) (lf 42334217805837)) (node (lf 3557072917) (lf 918844288233209928) (lf 3557072917) (lf 3557072917)) (node (lf 131956429430988) (lf 9298122878036193493036) (lf 131956429430988) (lf 131956429430988)) (node (lf 68726792429613) (lf 1130537660042870852) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 3211625) (lf 1108004266729979942) (lf 14429642899)) (node (lf 4362575901) (lf 98967589650476) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061571222) (lf 9150539922645040398388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192074449) (lf 8559964864919107715080) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10847144912192639614982) (lf 13691805772) (lf 14497218640) (lf 10847144912192639614982)) (node (lf 8412670172896167502018) (lf 131954818023496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604047) (lf 7896161338824648720460) (lf 8523604047) (lf 8523604047)) (node (lf 69826975031351) (lf 96766418878476) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7674638249566820237332) (lf 13221601413)) (node (lf 97318524510351) (lf 1144009973803499566) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 954848888547295260) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 1130500273559961622) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707914) (lf 3293511) (lf 134150485868566) (lf 918828892453707914)) (node (lf 1499191) (lf 1144026468625399884) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9371810776238875213870) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590605) (lf 1130531063778312272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164980977407000588) (lf 3211639) (lf 1062968271127281712) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 109962840309806) (lf 16980091053) (lf 16980091053)) (node (lf 1117012018962530504) (lf 7822338321638029361206) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 7986896979) (lf 107761266884616) (lf 7986896979) (lf 7986896979))) (node (node (lf 11879637129) (lf 16107044931) (lf 16376332404) (lf 11879637129)) (node (lf 127008023044231) (lf 16643981390) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101321425) (lf 1144052852273938510) (lf 15101321425) (lf 15101321425)) (node (lf 140204310323383) (lf 8707908114877520871436) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 8560226080294565445652) (lf 9597689991)) (node (lf 35737416622125) (lf 1116999922052169780) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 7379508371979579588652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803303) (lf 1130533259848810532) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82814444134824463330082835) (lf 3162451) (lf 972886382169604132) (lf 82814444134824463330082835)) (node (lf 450613) (lf 1117010368419266646) (lf 450613) (lf 450613)) (node (lf 134704470204565) (lf 9298113871936450363438) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826438291535) (lf 1130538761970434152) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1843393) (lf 3408255) (lf 8781587035567761784900) (lf 1843393)) (node (lf 17114325175) (lf 117659824472116) (lf 17114325175) (lf 17114325175)) (node (lf 2056415) (lf 9150485886046581620800) (lf 2056415) (lf 2056415)) (node (lf 68727329169461) (lf 127552476479496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11611234443) (lf 864780749122306076) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 138553498501216) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 118756382826504) (lf 1876131) (lf 1876131)) (node (lf 136905775456473) (lf 7305649321597894688782) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1597573) (lf 139104664527037) (lf 8707800029585975410702) (lf 1597573)) (node (lf 130303739125901) (lf 1144000075715338268) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 7822203199355556839452) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564549) (lf 1130494775464869902) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3457327) (lf 7305649325995941199894) (lf 9597722763)) (node (lf 7717969971) (lf 105558351282211) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192781) (lf 7896125292435443646508) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 1130537658700693552) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 3440993) (lf 7305793449980110340134) (lf 117110136283269)) (node (lf 1548459) (lf 105563585773596) (lf 1548459) (lf 1548459)) (node (lf 122610110881943) (lf 7822320306140008218676) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946225) (lf 8707502788712033533960) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15369412773) (lf 12215148598) (lf 1071975471858434118) (lf 15369412773)) (node (lf 55531042086981) (lf 116561118134336) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 9372062987713613070400) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040563618382004) (lf 8781316788803793485836) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 8559964871516177481748) (lf 1409392645)) (node (lf 61026184060971) (lf 1116999921515298860) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710789) (lf 7822284264148849655836) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986815079) (lf 1130512368053829652) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121271134789642) (lf 3506497) (lf 972891878788300822) (lf 9887797121271134789642)) (node (lf 99517816152213) (lf 1117002671837872200) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 9297969756748374245422) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091627) (lf 16845930564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429905047) (lf 3178861) (lf 130853024677926) (lf 14429905047)) (node (lf 8389107765) (lf 112161729380396) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509781) (lf 7379562420672666271798) (lf 123709622509781) (lf 123709622509781)) (node (lf 132507057856689) (lf 90169080578056) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15503581351) (lf 1597518) (lf 8781713142954398154832) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 13690847308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 8855401037858544992332) (lf 17114587351) (lf 17114587351)) (node (lf 136905775538391) (lf 8781532961585907662860) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 7674728321559367811092) (lf 7231862348606289805445)) (node (lf 131403519221903) (lf 864790088998453300) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 9298113862040845713436) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781959) (lf 1130517865746268182) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536651) (lf 3375437) (lf 972868789983297572) (lf 43433863536651)) (node (lf 65424633159703) (lf 136352529055822) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 9371846805035894243374) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298240007368016167116) (lf 1130538760359821392) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537312397) (lf 3449251) (lf 129754184122416) (lf 10537312397)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311)) (node (lf 761939) (lf 9298077847537477845046) (lf 761939) (lf 761939)) (node (lf 16577880275) (lf 108860778528776) (lf 16577880275) (lf 16577880275))) (node (node (lf 15637815461) (lf 16644595832) (lf 134155988795496) (lf 15637815461)) (node (lf 8486466154191170060422) (lf 123159530176596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 137998641618964) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9372063017957968363702) (lf 134149814779916) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 9076734914359372414996) (lf 10134610055)) (node (lf 1369155862660497452) (lf 1144021519816441908) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 61028197556295) (lf 9371756731943835041836) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712016103) (lf 1130512369261789222) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 3391829) (lf 114360215797796) (lf 12013723795)) (node (lf 991287) (lf 1144037459110920259) (lf 991287) (lf 991287)) (node (lf 9002984002601856041108) (lf 7379517383576880857140) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735787) (lf 16846258284) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 319523) (lf 3539327) (lf 1044953873959944260) (lf 319523)) (node (lf 1581121) (lf 138550545711156) (lf 1581121) (lf 1581121)) (node (lf 1126021967398977738) (lf 8855355995265201438784) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905641320629) (lf 130851011411976) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15771984011) (lf 918820090991370268) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 139654083887216) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 136905708437720) (lf 9002749776382260445198) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 1597575) (lf 1139548160517701820) (lf 1071975468100337678) (lf 1597575)) (node (lf 130304007577741) (lf 878307491996762156) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 7379508363183486566428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 1130517865209397262) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3326257) (lf 7305658333195195957270) (lf 13624270987)) (node (lf 16308936883) (lf 1008911880586788928) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078771784) (lf 9371864818334892130348) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9224444023324234301610) (lf 1130512371275055172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087049461892) (lf 3539297) (lf 107763280150566) (lf 954862087049461892)) (node (lf 2056383) (lf 116558702215196) (lf 2056383) (lf 2056383)) (node (lf 135804116164807) (lf 7822338320538517733428) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129722695729) (lf 8559955857719852957704) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 125906229436549) (lf 12886237248) (lf 9076843028238220197958) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 136352327729216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832738461) (lf 1144024264971239496) (lf 14832738461) (lf 14832738461)) (node (lf 2023543) (lf 972867688861040652) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3260675) (lf 7305649324896429572116) (lf 4630683653)) (node (lf 25841409253391) (lf 864786790262095907) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 7822320292945868685340) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 1130533258775068692) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3195205) (lf 9076734915458884042774) (lf 112711552835723)) (node (lf 134702859460773) (lf 954875276826345539) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639725) (lf 1130531063107223622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 188437) (lf 3408241) (lf 972886382974910512) (lf 188437)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 136904298930391) (lf 9298023804341949300790) (lf 136904298930391) (lf 136904298930391)) (node (lf 1085498367919587504) (lf 91268592222216) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 100617059360903) (lf 14362001443) (lf 135253889826896) (lf 100617059360903)) (node (lf 56630687948871) (lf 131955086458956) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457348688) (lf 9150666036628746534988) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672183) (lf 8560226075896518934540) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 9076680871163843870740) (lf 2617319431)) (node (lf 131403384938639) (lf 918841538447507508) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 9372080982320913285148) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3539277) (lf 7305703376888051138596) (lf 9961593105863866925062)) (node (lf 135801968320663) (lf 139651063988302) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 9150503890549486485550) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298226494919463764140) (lf 138004682965102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 990895282651824268) (lf 3391869) (lf 972886384317087812) (lf 990895282651824268)) (node (lf 8523341879) (lf 138550143057966) (lf 8523341879) (lf 8523341879)) (node (lf 680011) (lf 1135007169977630774) (lf 680011) (lf 680011)) (node (lf 2007157) (lf 8781587002582412951560) (lf 2007157) (lf 2007157))) (node (node (lf 127555161342116) (lf 17046986878) (lf 135255768875116) (lf 127555161342116)) (node (lf 57729259987013) (lf 139652204838996) (lf 57729259987013) (lf 57729259987013)) (node (lf 942183) (lf 1130485978969063432) (lf 942183) (lf 942183)) (node (lf 9372058511608756486326) (lf 7674512145478718750734) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 1071975468502990868) (lf 13355901063)) (node (lf 132503030849709) (lf 954863182198366262) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465358) (lf 7896026213243641315372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145189) (lf 1130533259983028262) (lf 16175145189) (lf 16175145189))) (node (node (lf 1946329107) (lf 3408215) (lf 14496858148) (lf 1946329107)) (node (lf 991297) (lf 1135043456478969976) (lf 991297) (lf 991297)) (node (lf 65426781003847) (lf 7896026217641687826484) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203907735727) (lf 1130538762775740532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1368227) (lf 10469531676) (lf 14497120324) (lf 1368227)) (node (lf 106115624304816) (lf 112162400469046) (lf 106115624304816) (lf 106115624304816)) (node (lf 8389402717) (lf 954868679756595264) (lf 8389402717) (lf 8389402717)) (node (lf 139104933028069) (lf 6051171644292049518604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26941055082509) (lf 954852741669879836) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 6641602571436743295004) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 1130484879725854732) (lf 1990851) (lf 1990851)) (node (lf 2056315) (lf 972868788506902542) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155653) (lf 2056435) (lf 7305793436785970806798) (lf 155653)) (node (lf 90673421238059478307651596) (lf 1008892084880957468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 9150359765465805717532) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 138003205947404) (lf 7315726437) (lf 7315726437))) (node (node (lf 4899020805) (lf 3211559) (lf 9003056024455457079316) (lf 4899020805)) (node (lf 16174686381) (lf 1116992771199623222) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 864785691690139692) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712081641) (lf 1130511270421233712) (lf 16712081641) (lf 16712081641))) (node (node (lf 46732801187861) (lf 3391835) (lf 127554355527716) (lf 46732801187861)) (node (lf 516147) (lf 1144052854756982908) (lf 516147) (lf 516147)) (node (lf 12618104419007622332438) (lf 7379562419573154644020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1080995317913796782) (lf 7305541231908302716936) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10773348923200854310916) (lf 11677319203) (lf 972891882009526342) (lf 10773348923200854310916)) (node (lf 680003) (lf 131953610063926) (lf 680003) (lf 680003)) (node (lf 8389369933) (lf 9150539929242110165056) (lf 8389369933) (lf 8389369933)) (node (lf 136905641074869) (lf 6124985642184786214924) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 130851414065166) (lf 1597587)) (node (lf 6936768500368374268044) (lf 107213927071788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 7527091322972686172188) (lf 7181279307) (lf 7181279307)) (node (lf 15906676901) (lf 16845488142) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3440955) (lf 7674728322658879438870) (lf 42333143932939)) (node (lf 1482805) (lf 1135012667535679552) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1144008871808450604) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930605) (lf 1130531062973005892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838659591) (lf 3309923) (lf 1044953871946678310) (lf 5838659591)) (node (lf 1548349) (lf 138548935098396) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 9371864822732938641460) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107241) (lf 7305586267904576503816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10846928735012479320070) (lf 13423370312) (lf 135253218738246) (lf 10846928735012479320070)) (node (lf 125907571875973) (lf 116561655005256) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523620447) (lf 1117004865827618892) (lf 8523620447) (lf 8523620447)) (node (lf 66528440148023) (lf 91268860657676) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 8560036929110215540756) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 1080959579020197934) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 9150503880653881835548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 9933119508) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 3162439) (lf 127553416003606) (lf 774704907278172292)) (node (lf 1098977826827436180) (lf 1117004870861127756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 46734814781461) (lf 7527136368864564609070) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104396091597) (lf 13288562758) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 221203) (lf 3309941) (lf 8781587024572645507120) (lf 221203)) (node (lf 12685058205) (lf 98967723868206) (lf 12685058205) (lf 12685058205)) (node (lf 136904298930377) (lf 9298059833138968330294) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986913395) (lf 972885280778911752) (lf 7986913395) (lf 7986913395))) (node (node (lf 11879637157) (lf 15033983072) (lf 1099008065946943596) (lf 11879637157)) (node (lf 127008023060679) (lf 14362001486) (lf 127008023060679) (lf 127008023060679)) (node (lf 193520556802128) (lf 1135023662652096590) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204310421687) (lf 1062968268711362572) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617434119) (lf 3522835) (lf 8781541973183208931348) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 1080962874132037667) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 7822203208151649861676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282196222757368004680) (lf 1130511269615927332) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 3244369) (lf 972885282657959972) (lf 1204243)) (node (lf 1107989974220062870) (lf 1135023665269669972) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704738771093) (lf 1135002771931119662) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856700463) (lf 2056408) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 122058542596238) (lf 3539325) (lf 972891881875308612) (lf 122058542596238)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (node (lf 2056413) (lf 9372026953419035902006) (lf 2056413) (lf 2056413)) (node (lf 68727597867093) (lf 1108004264716713992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1400875) (lf 878296495806578716) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 139652339056726) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 891787497707888648) (lf 1925349) (lf 1925349)) (node (lf 8121131113) (lf 6125057700878335901710) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1138821) (lf 14020088513050675216444) (lf 7674737325460087685134) (lf 1138821)) (node (lf 130304007577771) (lf 1116999920441557020) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 7084333436405832597532) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 16845471756) (lf 7852630117) (lf 7852630117))) (node (node (lf 109960357789828) (lf 3326247) (lf 135249863294996) (lf 109960357789828)) (node (lf 1466419) (lf 1144014371850010678) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 9371810775139363586092) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449976939) (lf 1130531061630828592) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 3318163) (lf 972874287675736102) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 95667980976156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415315) (lf 9298023803242437673012) (lf 135804250415315) (lf 135804250415315)) (node (lf 1974385) (lf 7305550239107557474312) (lf 1974385) (lf 1974385))) (node (node (lf 11611185285) (lf 12080930868) (lf 9076734941847163109446) (lf 11611185285)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 15101305037) (lf 9371909865326282195008) (lf 15101305037) (lf 15101305037)) (node (lf 134705544077493) (lf 972858892767887372) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1409359877) (lf 1148555360443547838) (lf 7305586274501646270484) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 1080958479508570156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9371765730346996776988) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 1130500273425743892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887652997285959254020) (lf 3375425) (lf 972886381230080022) (lf 9887652997285959254020)) (node (lf 7852171301) (lf 109964249645128) (lf 7852171301) (lf 7852171301)) (node (lf 131956429430984) (lf 9372062976718496792620) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792233005) (lf 1130538759554515012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145171) (lf 3228009) (lf 14496874534) (lf 118209782145171)) (node (lf 8389140541) (lf 100067101294636) (lf 8389140541) (lf 8389140541)) (node (lf 9076770979996205891734) (lf 9298113875234985246772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192074417) (lf 8707538817509052563464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88859811120685952352403462) (lf 639011) (lf 8707908152260916215888) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 136352864600136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 9150539935839179931724) (lf 15101321431) (lf 15101321431)) (node (lf 65427854778423) (lf 7305793435686459179020) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 972874286467776532) (lf 11074183301)) (node (lf 131403519221931) (lf 1144021519413788718) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871749) (lf 1144000075715428380) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 882787994900324374) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 135249997512726) (lf 7527046286980775231620)) (node (lf 3691307031) (lf 116561319460942) (lf 3691307031) (lf 3691307031)) (node (lf 12544308438262509879364) (lf 900815588220796974) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104127590573) (lf 1130533262801600592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606868) (lf 3252619) (lf 1071975470382039088) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 112161863598126) (lf 16980091037) (lf 16980091037)) (node (lf 1117015867454570696) (lf 7896125297933001785398) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577896691) (lf 7674737322161552801800) (lf 16577896691) (lf 16577896691))) (node (node (lf 15637815463) (lf 16107724912) (lf 16510550134) (lf 15637815463)) (node (lf 1035945575462789314) (lf 16912449614) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101305049) (lf 9150666041026793046100) (lf 15101305049) (lf 15101305049)) (node (lf 140204310192311) (lf 127552744914956) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 8707800032884510294036) (lf 10134560903)) (node (lf 62125695688749) (lf 1135006073083625524) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028331806791) (lf 7527082324569524437036) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789404873) (lf 16845668388) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3277139) (lf 8560181053094384680996) (lf 10134659219)) (node (lf 8120623157) (lf 1135024764781297750) (lf 8120623157) (lf 8120623157)) (node (lf 9003002018649834406084) (lf 9298122879135705120814) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438291503) (lf 16846225512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15101075613) (lf 3441023) (lf 9002947964452679057476) (lf 15101075613)) (node (lf 1564847) (lf 123157382692916) (lf 1564847) (lf 1564847)) (node (lf 1728715) (lf 918839882334961728) (lf 1728715) (lf 1728715)) (node (lf 112434528969722038816768052) (lf 8781713103371979554824) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15772000427) (lf 864776894858919964) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077006856) (lf 139653010145376) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1925351) (lf 138003205914632) (lf 1925351) (lf 1925351)) (node (lf 136905641238745) (lf 972867688995258382) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138823) (lf 1139548161054703836) (lf 114358739402766) (lf 1138823)) (node (lf 97318390243469) (lf 783720904101576748) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 9150368772665060474908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 1130500273023090702) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3178801) (lf 8560027923010472411158) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 954868685058244672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 8855355984270085161004) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943819) (lf 1130538758212337712) (lf 16040943819) (lf 16040943819))) (node (node (lf 810733704834072708) (lf 3473761) (lf 7674728331454972461094) (lf 810733704834072708)) (node (lf 2056381) (lf 109961632350236) (lf 2056381) (lf 2056381)) (node (lf 135804250415303) (lf 8855337974269622157364) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856913489) (lf 78074452492296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15369281669) (lf 12214362166) (lf 1108004268877463622) (lf 15369281669)) (node (lf 46734412128261) (lf 117660629778496) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353237) (lf 9372081002112122585152) (lf 16980353237) (lf 16980353237)) (node (lf 9150688575524852891828) (lf 81373255860236) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 82473304375316) (lf 2483134469)) (node (lf 26941189316623) (lf 1135001675037114412) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 9150449837458353291292) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274567) (lf 1130517865612050452) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121271134789636) (lf 3522881) (lf 8560226081394077073430) (lf 9887797121271134789636)) (node (lf 134702322573477) (lf 1135017070347386952) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 7084369475098456277038) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873101) (lf 1130517868967493702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145159) (lf 3244397) (lf 135251071254566) (lf 118209782145159)) (node (lf 4094009373) (lf 11543363628) (lf 4094009373) (lf 4094009373)) (node (lf 119311441764553) (lf 7527136373262611120182) (lf 119311441764553) (lf 119311441764553)) (node (lf 132507057660081) (lf 7305658325498614562824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282290311) (lf 14228414548) (lf 129756331606096) (lf 12282290311)) (node (lf 1630279) (lf 116561923440716) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 9150548943038434689100) (lf 1827031) (lf 1827031)) (node (lf 136905775538359) (lf 107761535320076) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1105927) (lf 3326217) (lf 972885281584218132) (lf 1105927)) (node (lf 96218744414351) (lf 900818892459933748) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 9150666010240467468316) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 138003206029334) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863536647) (lf 3391821) (lf 8560036937906308562980) (lf 43433863536647)) (node (lf 135801968418983) (lf 138549404860494) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771155) (lf 918829986730311726) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007368016167084) (lf 16846028880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14832345237) (lf 3187075) (lf 130853695766576) (lf 14832345237)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 761931) (lf 9371864823832450269238) (lf 761931) (lf 761931)) (node (lf 16577880243) (lf 972891877848776712) (lf 16577880243) (lf 16577880243))) (node (node (lf 15637717129) (lf 16912769148) (lf 135255500439656) (lf 15637717129)) (node (lf 1035945575395639430) (lf 131955623329876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843877) (lf 138005084799003) (lf 843877) (lf 843877)) (node (lf 9372063017957968232630) (lf 135249326424076) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 114359142055956) (lf 11208351879)) (node (lf 1369155863667154990) (lf 864791194952532022) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 61028197523471) (lf 7084369473998944649260) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638257865) (lf 1130517866820010022) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3424597) (lf 1044953871812460580) (lf 14161207443)) (node (lf 532533) (lf 1135039058432458864) (lf 532533) (lf 532533)) (node (lf 9003002017000365523092) (lf 7527091336166825705524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192090799) (lf 1130537662861443182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 352291) (lf 1597475) (lf 1062968272469459012) (lf 352291)) (node (lf 1441187619047702576) (lf 139650057355316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810525) (lf 9150503900445091135552) (lf 1810525) (lf 1810525)) (node (lf 139104664576213) (lf 134149546344456) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8633859947400709554314) (lf 918841536836894748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 138555109113976) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 1130537656016338952) (lf 1990891) (lf 1990891)) (node (lf 1121531563521933528) (lf 9076536752677232869390) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 1108004265119367182) (lf 1204363)) (node (lf 103915460010125) (lf 900827139401121836) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769480) (lf 7527082315773431414812) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 138003205963790) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3277107) (lf 91269531746326) (lf 13624500363)) (node (lf 12282388627) (lf 1080971125838446656) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 954857684640317484) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1941613) (lf 1130517868833275972) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248516) (lf 3162467) (lf 8707755006783841157158) (lf 954862087519248516)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 118211661586583) (lf 7896125296833490157620) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129722499121) (lf 8781316786604770230280) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8412526040113556504708) (lf 12885450816) (lf 127556637229126) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 138551351017536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353181) (lf 9150666034429723279432) (lf 16980353181) (lf 16980353181)) (node (lf 69827109511271) (lf 8560027917512914272268) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 972867689397911572) (lf 4630814725)) (node (lf 61026049810471) (lf 864786796906020910) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 918820091125661724) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 1130534358286712852) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 3227973) (lf 114359276273686) (lf 95118293049477)) (node (lf 134702322458773) (lf 954875284275494988) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 8855256906177794457646) (lf 14430134419) (lf 14430134419)) (node (lf 130307900154029) (lf 1130533262130511942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 188425) (lf 3457393) (lf 8707755012281399296048) (lf 188425)) (node (lf 12953559213) (lf 131952938975276) (lf 12953559213) (lf 12953559213)) (node (lf 136903762043081) (lf 9371810780636921724982) (lf 136903762043081) (lf 136903762043081)) (node (lf 8892402629997261095088) (lf 972874285662470152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 127005875364007) (lf 14362001475) (lf 1062977069904658536) (lf 127005875364007)) (node (lf 47834057990151) (lf 136353133035596) (lf 47834057990151) (lf 47834057990151)) (node (lf 1585320401457348688) (lf 9298239989218691383372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440087) (lf 8707800028486463782924) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 107762072190996) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 954862087988478004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 6641611587432091074604) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642313) (lf 1130537656955863062) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1216014783430647814) (lf 3359055) (lf 972874287541518372) (lf 1216014783430647814)) (node (lf 855784546461073558) (lf 1008922877850550356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134705007239381) (lf 9298077843139431333934) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007367613317292) (lf 138005085618292) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1237135) (lf 3416479) (lf 8560181070686570725444) (lf 1237135)) (node (lf 8523341871) (lf 139649654702126) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608356753915930) (lf 9371900852629469298742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727597867123) (lf 114358336749576) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1044931881714614408) (lf 17046683715) (lf 135256305746036) (lf 1044931881714614408)) (node (lf 40136939708425) (lf 123159664394326) (lf 40136939708425) (lf 40136939708425)) (node (lf 843843) (lf 1130493675550572552) (lf 843843) (lf 843843)) (node (lf 2039929) (lf 8559955861018387841038) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 1098997066267262996) (lf 13356032135)) (node (lf 12953460911) (lf 963870386754863158) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929432590) (lf 9150404810258172526636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5704425491) (lf 3424599) (lf 8707908128071660404772) (lf 5704425491)) (node (lf 516157) (lf 1135043453861691459) (lf 516157) (lf 516157)) (node (lf 65426780905495) (lf 8855256909476329340980) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773485231) (lf 16846323828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1400995) (lf 13087506460) (lf 8707908145663846449220) (lf 1400995)) (node (lf 1597507) (lf 12214452278) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 1080969471202017344) (lf 6510321693) (lf 6510321693)) (node (lf 139104933028053) (lf 6124958620587021942796) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 59926672416805) (lf 954848888547205148) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 6715389547731715719196) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990819) (lf 1130485979237498892) (lf 1990819) (lf 1990819)) (node (lf 1024123) (lf 8707610878401625505806) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155659) (lf 2056427) (lf 7674728318260832927758) (lf 155659)) (node (lf 90673421238057828838834188) (lf 1080949679992627228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455598217) (lf 9371720694350722990108) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 1130533258238197772) (lf 7852597349) (lf 7852597349))) (node (node (lf 1188989884648439812) (lf 3227943) (lf 127553281785876) (lf 1188989884648439812)) (node (lf 132504104607917) (lf 1116999922186387510) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 7822284272944942678060) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175145161) (lf 1130512369932877872) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626131) (lf 3440987) (lf 9076861023945032040484) (lf 99516339626131)) (node (lf 516139) (lf 1144052852273938499) (lf 516139) (lf 516139)) (node (lf 12618104422856248573974) (lf 7527136372163099492404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1144046262788374702) (lf 8707493781512778776584) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10773348927598900822020) (lf 11678277678) (lf 8560226107782356140102) (lf 10773348927598900822020)) (node (lf 1614019) (lf 136351656640566) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 9298113881832055013440) (lf 6241755165) (lf 6241755165)) (node (lf 139104664461525) (lf 7231790286609372577804) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 115457101795695841518534718) (lf 135249460641806) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 954857684640227372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 7822239228152575868956) (lf 5167996939) (lf 5167996939)) (node (lf 16443547845) (lf 1130485979774369812) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888517) (lf 3506491) (lf 8560172038198548529174) (lf 24740957888517)) (node (lf 64324987412517) (lf 1135014321366990912) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734856) (lf 9150539918246993887276) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722466349) (lf 1130533261996294212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838921751) (lf 3342691) (lf 1062968270456193062) (lf 5838921751)) (node (lf 4362575925) (lf 139648446742556) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061571270) (lf 1116991671688085556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107217) (lf 7674521149379438624776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10847144912193109418018) (lf 13691543628) (lf 1044953874765250640) (lf 10847144912193109418018)) (node (lf 125908377247941) (lf 117661166649416) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054863) (lf 1135019264605536332) (lf 6376054863) (lf 6376054863)) (node (lf 69826975260759) (lf 7305703363693911605260) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 8707610881700160389140) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1080971124630487086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 9298077833243826683932) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 16845537300) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 3211591) (lf 129752439291926) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 1135019267223158860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 864786791201767470) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104396091565) (lf 16845946950) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 221195) (lf 3342709) (lf 114361021104176) (lf 221195)) (node (lf 16980091061) (lf 100067235512366) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905638600) (lf 9371846809433940754486) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7852679251) (lf 8560172030501967134728) (lf 7852679251) (lf 7852679251))) (node (node (lf 11208532105) (lf 16107044899) (lf 15839461484) (lf 11208532105)) (node (lf 118210990497927) (lf 15033172046) (lf 118210990497927) (lf 118210990497927)) (node (lf 123710025179345) (lf 1135024762163740750) (lf 123710025179345) (lf 123710025179345)) (node (lf 135805995245751) (lf 1108004264985149452) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 108861583835156) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1116991674574110772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 9150368781461153497132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282196226605860044872) (lf 1130512369127571492) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3422724115) (lf 3293521) (lf 8560172045895129923620) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1135023667417153620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 1144009971320078382) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438324303) (lf 1130533264412213352) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1581213) (lf 3359103) (lf 8560226106682844512324) (lf 1581213)) (node (lf 12819292335) (lf 12080234548) (lf 12819292335) (lf 12819292335)) (node (lf 1827027) (lf 9298276005921082507318) (lf 1827027) (lf 1827027)) (node (lf 68727597867061) (lf 14496628744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154485291) (lf 810737553593761820) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 131956428636256) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 1130512367248523272) (lf 1990885) (lf 1990885)) (node (lf 136905775554793) (lf 6493992582353198022670) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1204357) (lf 14020088513050138345532) (lf 8560181040999756775438) (lf 1204357)) (node (lf 95119232770189) (lf 1134992876326379548) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 7527055294175667142684) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 1130484879860072462) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3457325) (lf 6125057705276382412822) (lf 1138699)) (node (lf 3691421747) (lf 1144021519950659638) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 9150485875051465343020) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 1130533260654116912) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670533) (lf 3375457) (lf 9076590809066900946982) (lf 117108525670533)) (node (lf 1564861) (lf 98966515908636) (lf 1564861) (lf 1564861)) (node (lf 119311441748119) (lf 7527172400960118521908) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856946281) (lf 7674485120582419595272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15369347237) (lf 12080144436) (lf 114362497499206) (lf 15369347237)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 9372026958916594040896) (lf 16980386013) (lf 16980386013)) (node (lf 9298276040563618513108) (lf 8559955859918876213260) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2483101701) (lf 1148555359906676926) (lf 7674521155976508391444) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 1080971124496269356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 7527136358968959959068) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892455) (lf 882786895388696596) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 3408193) (lf 8560181045397803286550) (lf 9887797112474035109892)) (node (lf 7852171285) (lf 963880284506996808) (lf 7852171285) (lf 7852171285)) (node (lf 1728595) (lf 7527082325669036064814) (lf 1728595) (lf 1728595)) (node (lf 110016824881924623630630988) (lf 13153894427) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12282159239) (lf 3309929) (lf 8707908129171172032550) (lf 12282159239)) (node (lf 4094074925) (lf 105564659515436) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 9150666023434607001652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507191877809) (lf 82472499068936) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282355879) (lf 1335374) (lf 9076843033735778336848) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 138551887888456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114603743) (lf 9298113888429124780108) (lf 17114603743) (lf 17114603743)) (node (lf 113038991888536552793096246) (lf 7674728317161321299980) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 96766955749396) (lf 13221666949)) (node (lf 97318524477583) (lf 819754099167117364) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 8855392004271011168284) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 1130511268676403222) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707908) (lf 3424585) (lf 7231871364596804927524) (lf 918828892453707908)) (node (lf 7986405415) (lf 117660831105102) (lf 7986405415) (lf 7986405415)) (node (lf 12544200348022960848916) (lf 8855337970971087274030) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 130307497500845) (lf 1130534362313244752) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 3277175) (lf 1108004267401068592) (lf 10478164998020038606860)) (node (lf 9298023808193998979228) (lf 11677581358) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1117015867454554312) (lf 8855355989767643299894) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16443662547) (lf 972886380290555912) (lf 16443662547) (lf 16443662547))) (node (node (lf 15637733513) (lf 16644333688) (lf 129757942218856) (lf 15637733513)) (node (lf 963880284776317062) (lf 17046683726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305041) (lf 9298276022413756923988) (lf 15101305041) (lf 15101305041)) (node (lf 135805189939383) (lf 129751768203276) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 8781587009179482718228) (lf 11208302727)) (node (lf 62126769446959) (lf 1135006070465912884) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523106831) (lf 810742496161595436) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175145191) (lf 1130500274633703462) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013707411) (lf 3293523) (lf 8781541981979301953572) (lf 12013707411)) (node (lf 532535) (lf 1117015865977405536) (lf 532535) (lf 532535)) (node (lf 8117540287063797563540) (lf 9298276001523035996206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 61029808201775) (lf 1130534364192292972) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 15033958556) (lf 3473791) (lf 9076734940747651481668) (lf 15033958556)) (node (lf 17114325167) (lf 131953475846196) (lf 17114325167) (lf 17114325167)) (node (lf 2056403) (lf 7822338327135587500096) (lf 2056403) (lf 2056403)) (node (lf 139104933028083) (lf 9003074032256896827400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745452171) (lf 878307490923020316) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 136355548954736) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 1130531058946473992) (lf 1990887) (lf 1990887)) (node (lf 1121531563521933528) (lf 8560027918612425900046) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204359) (lf 1139548161054703804) (lf 1044953870336065550) (lf 1204359)) (node (lf 130304007577765) (lf 810742501865848876) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 9297942725255005323292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 1130511268139532302) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3211569) (lf 90170020102166) (lf 13624254603)) (node (lf 12282405043) (lf 954868679756505152) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298487368) (lf 9150503889449974857772) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16040943787) (lf 16845766704) (lf 16040943787) (lf 16040943787))) (node (node (lf 954848892909928580) (lf 3490145) (lf 972885282792177702) (lf 954848892909928580)) (node (lf 1564851) (lf 112160655638556) (lf 1564851) (lf 1564851)) (node (lf 119311441649815) (lf 9150485879449511854132) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856913457) (lf 7231790284410349322248) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99517413499013) (lf 13087719478) (lf 14497136710) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 123158187999296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 8855355999663247949896) (lf 14832803997) (lf 14832803997)) (node (lf 9298262528114529304756) (lf 82472767504396) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 6125057704176870785044) (lf 4630618117)) (node (lf 61026184060967) (lf 1135014320024813612) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 9298023790048298139676) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 138003206012948) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3547567) (lf 8707800033984021921814) (lf 95118293049483)) (node (lf 134702322573461) (lf 1144024269602144328) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 7379517380278345973806) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873069) (lf 118760543928347) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870385950048390) (lf 3285391) (lf 972885283463266352) (lf 963870385950048390)) (node (lf 8389107757) (lf 116559775957036) (lf 8389107757) (lf 8389107757)) (node (lf 136903762043093) (lf 864791189248278582) (lf 136903762043093) (lf 136903762043093)) (node (lf 132506789224625) (lf 972868788104249352) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15503646887) (lf 14227767363) (lf 130855843250256) (lf 15503646887)) (node (lf 47834058006599) (lf 117661435084876) (lf 47834058006599) (lf 47834058006599)) (node (lf 2089183) (lf 9298122895628379537484) (lf 2089183) (lf 2089183)) (node (lf 140204444672231) (lf 972886380558991372) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 8560172037099036901396) (lf 1006706695)) (node (lf 131403384971431) (lf 900827139937992756) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 9298275991627431346204) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 1130531059885998102) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997189164187654) (lf 3457357) (lf 91270471270436) (lf 1215997189164187654)) (node (lf 135801968418967) (lf 138546787237955) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530389) (lf 7822338317239982850094) (lf 119311307530389) (lf 119311307530389)) (node (lf 8855504637150434525356) (lf 138004280311912) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12684861581) (lf 3219847) (lf 135251742343216) (lf 12684861581)) (node (lf 8523358271) (lf 131953073193006) (lf 8523358271) (lf 8523358271)) (node (lf 778323) (lf 1080963973643878454) (lf 778323) (lf 778323)) (node (lf 16309182643) (lf 8560226073697495678984) (lf 16309182643) (lf 16309182643))) (node (node (lf 15637815433) (lf 16912449603) (lf 130857722298476) (lf 15637815433)) (node (lf 1646665) (lf 136353669906516) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 2056219) (lf 827459) (lf 827459)) (node (lf 9150697582724241866934) (lf 5534689832924518449166) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 1044953870738718740) (lf 13355835527)) (node (lf 11879702701) (lf 864791188510081078) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 7379517379178834346028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803301) (lf 138003206160422) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 945853788350218387) (lf 3539285) (lf 1062968270321975332) (lf 945853788350218387)) (node (lf 8120705077) (lf 1135039060579942512) (lf 8120705077) (lf 8120705077)) (node (lf 9003002018649834291348) (lf 819754093462863924) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735783) (lf 1130538762373087342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 417827) (lf 112163272884259) (lf 1071975471724216388) (lf 417827)) (node (lf 12953575601) (lf 105565330604086) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 9298077853035035983936) (lf 6510321749) (lf 6510321749)) (node (lf 139104664576181) (lf 135249057988616) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1417261) (lf 85767142006812) (lf 1417261) (lf 1417261)) (node (lf 119311039013063) (lf 139654620758136) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925315) (lf 1130538755527983112) (lf 1925315) (lf 1925315)) (node (lf 136905708339416) (lf 90169483231246) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 1335435) (lf 2089087) (lf 14496677902) (lf 1335435)) (node (lf 130304812884133) (lf 918828887084204067) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 7822230220953321111580) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 1130531059349127182) (lf 15638241445) (lf 15638241445))) (node (node (lf 909820592747806859) (lf 3309875) (lf 9076590800270807924758) (lf 909820592747806859)) (node (lf 16308953267) (lf 1116998271643877440) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 963864884029276204) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792478797) (lf 118760409694235) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 3195235) (lf 108862791794726) (lf 1237015)) (node (lf 2056371) (lf 123155772080156) (lf 2056371) (lf 2056371)) (node (lf 135804116164759) (lf 8855355988668131672116) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129454063665) (lf 81372987424776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1368103) (lf 13087801408) (lf 129755660517446) (lf 1368103)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 9372026963314640552008) (lf 1826911) (lf 1826911)) (node (lf 69827109511255) (lf 90169349013516) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 8560027921910960783380) (lf 9463472261)) (node (lf 34637770711055) (lf 900827139535339566) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 7822338307344378200092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 1130537656821645332) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 3260741) (lf 1062968269382451222) (lf 112710479093893)) (node (lf 846776247694688404) (lf 963882483530252364) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16309182611) (lf 9150404811357684154414) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091621) (lf 1130534361642156102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 172041) (lf 3482023) (lf 108863462883376) (lf 172041)) (node (lf 12953559197) (lf 136350985551916) (lf 12953559197) (lf 12953559197)) (node (lf 123709622493385) (lf 7896107283534492270646) (lf 123709622493385) (lf 123709622493385)) (node (lf 1085498367919390896) (lf 96766150443016) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 127005338427527) (lf 14362894422) (lf 1071984269159415912) (lf 127005338427527)) (node (lf 98531217785703672605851654) (lf 138552156323916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 193520556818524) (lf 9298276018015710412876) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775440055) (lf 9002947933666353479692) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 7674737328758622568468) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 954862082686738484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 6715398563727063498796) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487820872) (lf 1130538756467507222) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745222795) (lf 3457359) (lf 8560081973902582349860) (lf 11745222795)) (node (lf 1107989974220161190) (lf 1080980466318344259) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510599237781) (lf 9371864819434403758126) (lf 121510599237781) (lf 121510599237781)) (node (lf 1957999) (lf 138005219836022) (lf 1957999) (lf 1957999))) (node (node (lf 1564823) (lf 3441021) (lf 8707755023276515573828) (lf 1564823)) (node (lf 12953575607) (lf 100067638165556) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 8855401025763917086774) (lf 1827037) (lf 1827037)) (node (lf 68727329415253) (lf 1044953869933412360) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 127554490237064) (lf 17047249022) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874311) (lf 131955757547606) (lf 57729796874311) (lf 57729796874311)) (node (lf 942147) (lf 1130494775062216712) (lf 942147) (lf 942147)) (node (lf 66528440393833) (lf 81373390077966) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 1108004265522020372) (lf 7305658333200028598407)) (node (lf 16174686383) (lf 963877534855512118) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644899552838074382) (lf 9297978762848117375020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712016101) (lf 1130537658029604902) (lf 16712016101) (lf 16712016101))) (node (node (lf 3557007381) (lf 3490135) (lf 8781695104366632828964) (lf 3557007381)) (node (lf 499763) (lf 1135043458626453624) (lf 499763) (lf 499763)) (node (lf 12618104422856248672326) (lf 9150404814656219037748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140203773452463) (lf 16846340214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1466531) (lf 11544059948) (lf 9076843027138708570180) (lf 1466531)) (node (lf 565315) (lf 116560447045686) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1116998268757852224) (lf 6241820749) (lf 6241820749)) (node (lf 139104933028021) (lf 7231763265011608305676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 59926672416781) (lf 954870333855924252) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125705) (lf 7084324429206577840156) (lf 119310502125705) (lf 119310502125705)) (node (lf 1597603) (lf 1130494775330652172) (lf 1597603) (lf 1597603)) (node (lf 1040507) (lf 91268994875406) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 972885281181564942) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 1080971123422527516) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 6641611578635998052380) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 1130537656284774412) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004103) (lf 3260711) (lf 129752305074196) (lf 13490004103)) (node (lf 16174817457) (lf 1135007172595253302) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412361) (lf 9150449846254446313516) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712016073) (lf 1130517867491098672) (lf 16712016073) (lf 16712016073))) (node (node (lf 117108525670547) (lf 3473755) (lf 129753378816036) (lf 117108525670547)) (node (lf 516123) (lf 1144052856904466556) (lf 516123) (lf 516123)) (node (lf 103367511432038389123694614) (lf 7822284277342989189172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1144046262788341934) (lf 76974940848136) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 88255274414894044026257412) (lf 13087653934) (lf 8707800060372300988486) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 138550679928886) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 9371900858127027437632) (lf 8389369885) (lf 8389369885)) (node (lf 139104664461493) (lf 7305577262904345001996) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 1148555360443678942) (lf 6493929535256949604372) (lf 1089541)) (node (lf 8707655931444491223180) (lf 954870334929666092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99740291179273090748661770) (lf 9150404801462079504412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 1130493676355878932) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932933) (lf 3522875) (lf 107762206408726) (lf 42333143932933)) (node (lf 64324987412501) (lf 1144019866924638272) (lf 64324987412501) (lf 64324987412501)) (node (lf 131955422757064) (lf 9371900847131911159852) (lf 131955422757064) (lf 131955422757064)) (node (lf 68726792429645) (lf 1130534361507938372) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159251) (lf 3178857) (lf 1071975469710950438) (lf 12282159251)) (node (lf 4362575917) (lf 95669054717996) (lf 4362575917) (lf 4362575917)) (node (lf 8191327264458147414166) (lf 1135006070466002996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107185) (lf 972859992011096072) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10847144907794593103878) (lf 13690830915) (lf 1062968273274765392) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 123158724870216) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604055) (lf 1144026463994495052) (lf 8523604055) (lf 8523604055)) (node (lf 69826975162455) (lf 972874285930905612) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 91269397528596) (lf 11074117765)) (node (lf 97318524510375) (lf 1116988376039227438) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323595) (lf 9371864809538799108124) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257863) (lf 1130494776001740822) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3227975) (lf 130851950936086) (lf 918828891447050372)) (node (lf 1098981675319459988) (lf 1135019269370642508) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 51132995510293) (lf 9298023799943902789678) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057627309) (lf 138003206504528) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1286173) (lf 3162487) (lf 1044953872617766960) (lf 1286173)) (node (lf 12684992669) (lf 105564793733166) (lf 12684992669) (lf 12684992669)) (node (lf 1117015867454570708) (lf 918834384776822838) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 7852679219) (lf 8707745983091911983112) (lf 7852679219) (lf 7852679219))) (node (node (lf 15637733541) (lf 16107462768) (lf 15973679214) (lf 15637733541)) (node (lf 127007083520135) (lf 16107044942) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101321433) (lf 1135043453861691470) (lf 15101321433) (lf 15101321433)) (node (lf 140204310323415) (lf 14496661516) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4765048839) (lf 3522841) (lf 972891878654083092) (lf 4765048839)) (node (lf 1450033) (lf 1116991671687995444) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 9371729710346070769708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196226605860028488) (lf 1130531060825522212) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5570207763) (lf 3342673) (lf 107763145932836) (lf 5570207763)) (node (lf 4362526773) (lf 1008923977362178134) (lf 4362526773) (lf 4362526773)) (node (lf 121510330671253) (lf 9150539919346505515054) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438324271) (lf 1130534363923857512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1843357) (lf 3383707) (lf 8707800059272789360708) (lf 1843357)) (node (lf 1564855) (lf 116560312827956) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 9372080996614564446262) (lf 1827019) (lf 1827019)) (node (lf 66528305913909) (lf 8707908112678497615880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745468587) (lf 878301993364799516) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 136354475212896) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 1130517864806744072) (lf 1876163) (lf 1876163)) (node (lf 136905775554777) (lf 7231862345302922264590) (lf 136905775554777) (lf 136905775554777))))) (node (node (node (node (lf 1335429) (lf 114852565098911132447113276) (lf 108861181181966) (lf 1335429)) (node (lf 130303739125925) (lf 1135014318951071772) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 783712102304301084) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 1130485979371716622) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3359023) (lf 6493992586751244533782) (lf 1006739467)) (node (lf 3691405331) (lf 918841539252813888) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 918828887218683948) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726091) (lf 1130534360165761072) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136348821) (lf 3408225) (lf 96768163708966) (lf 117110136348821)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 900818886755680308) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946257) (lf 972855593964519432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12148056197) (lf 13087703092) (lf 1044953874094161990) (lf 12148056197)) (node (lf 46734412161093) (lf 12885540928) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304989) (lf 9298276011418640646208) (lf 15101304989) (lf 15101304989)) (node (lf 9298276040563618513076) (lf 8707529812508821061644) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 972859992816402452) (lf 4630585349)) (node (lf 1433647) (lf 1116987276527599660) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 864776895597117468) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 1130511268542185492) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270128132100) (lf 3473729) (lf 108861718052886) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 1080973874818842696) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 8855247898978539700270) (lf 5839167571) (lf 5839167571)) (node (lf 110016382146554406048989228) (lf 13154345028) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14429642887) (lf 3342697) (lf 129753513033766) (lf 14429642887)) (node (lf 4094074909) (lf 109962706092076) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856721) (lf 8707601867903835865096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745419399) (lf 639043) (lf 127557308317776) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 139651399532616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843423) (lf 9371900864724097204300) (lf 1843423) (lf 1843423)) (node (lf 140204444672243) (lf 972885281047347212) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 7305793440084505690132) (lf 13221798021)) (node (lf 131403519221927) (lf 864790095440904244) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 9150539909450900865052) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3244363) (lf 7305658340891777351716) (lf 1171471)) (node (lf 7986405399) (lf 131954482479182) (lf 7986405399) (lf 7986405399)) (node (lf 12544308438262509879316) (lf 9150485876150976970798) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104127393965) (lf 1130537660848177232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663780156267462668) (lf 3342711) (lf 14496956464) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 9150503894947532996662) (lf 778333) (lf 778333)) (node (lf 16443662515) (lf 8560181037701221892104) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879620745) (lf 16643981379) (lf 130857453863016) (lf 11879620745)) (node (lf 1035937878814244998) (lf 117661971955796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101272273) (lf 9372081032898448162936) (lf 15101272273) (lf 15101272273)) (node (lf 9372063017957968363734) (lf 130851279847436) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 9002947938064399990804) (lf 13355786375)) (node (lf 62126769446957) (lf 1144013272338382900) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806735) (lf 7822230229749414133804) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835915977) (lf 1130511269750145062) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3375445) (lf 108862657576996) (lf 14161191059)) (node (lf 8120705079) (lf 1135030259721961539) (lf 8120705079) (lf 8120705079)) (node (lf 9003002018649834406036) (lf 7084369478396991160372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438094895) (lf 1130537662727225452) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 303139) (lf 3506559) (lf 114362363281476) (lf 303139)) (node (lf 2089151) (lf 136351522422836) (lf 2089151) (lf 2089151)) (node (lf 2056395) (lf 7896125303430559924288) (lf 2056395) (lf 2056395)) (node (lf 136905641320661) (lf 129751499767816) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15772016811) (lf 900827138327379996) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 138554572243056) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892547) (lf 1130533257969762312) (lf 1892547) (lf 1892547)) (node (lf 136905708437736) (lf 8781388847497343172622) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 1335431) (lf 1139548161054572732) (lf 1062968268845580302) (lf 1335431)) (node (lf 103915728511117) (lf 864785690750451747) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560226109437932765320) (lf 7084360458003596869660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 1130512367651176462) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3244337) (lf 6494001593950499291158) (lf 11476787339)) (node (lf 12148170899) (lf 963875884313002048) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292552) (lf 9298077842039919706156) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15772246187) (lf 891820483057057819) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087519248530) (lf 3514795) (lf 8707745999584586399782) (lf 954862087519248530)) (node (lf 1564843) (lf 10469621788) (lf 1564843) (lf 1564843)) (node (lf 135804250415255) (lf 918833285265195060) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722695761) (lf 7674512142180183867400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 125906229502117) (lf 12885426211) (lf 8707908146763358076998) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 131954281152576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353229) (lf 1080973869248528456) (lf 16980353229) (lf 16980353229)) (node (lf 9298276040562678857908) (lf 7305649320498383061004) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 61026184060943) (lf 1144008874291871788) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 9371810766343270563868) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 1130531059751780372) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 3178821) (lf 9002947939163911618582) (lf 112710479093899)) (node (lf 103915996881045) (lf 112163272900684) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 7527091332868290822190) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639757) (lf 138003206422598) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675913) (lf 3375473) (lf 107763951239216) (lf 1543675913)) (node (lf 8389107741) (lf 117659287601196) (lf 8389107741) (lf 8389107741)) (node (lf 123709622509769) (lf 9150449851752004452406) (lf 123709622509769) (lf 123709622509769)) (node (lf 1085498367919587536) (lf 8707610875103090622472) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15503515783) (lf 14228676692) (lf 134154378182736) (lf 15503515783)) (node (lf 56630687899719) (lf 123158993305676) (lf 56630687899719) (lf 56630687899719)) (node (lf 1843297) (lf 9371909871923351961676) (lf 1843297) (lf 1843297)) (node (lf 140204444672215) (lf 108861046964236) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 9002893894868871446548) (lf 1543577607)) (node (lf 131403384971407) (lf 918833285130780707) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 9372062967922403770396) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266164902) (lf 1130533258909286422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1216014781350232070) (lf 3490125) (lf 7231916400593078714404) (lf 1216014781350232070)) (node (lf 135802505322663) (lf 138551552344142) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 8855355985369596788782) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007368015970476) (lf 138004548747372) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14832345229) (lf 3375485) (lf 7674737355146901635140) (lf 14832345229)) (node (lf 4228309039) (lf 136351119769646) (lf 4228309039) (lf 4228309039)) (node (lf 778315) (lf 1116992771199713334) (lf 778315) (lf 778315)) (node (lf 9224480056519836713138) (lf 8707800026287440527368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96768164659336) (lf 16913031292) (lf 134156257230956) (lf 96768164659336)) (node (lf 44535120453701) (lf 138552693194836) (lf 44535120453701) (lf 44535120453701)) (node (lf 876647) (lf 1130484879457419272) (lf 876647) (lf 876647)) (node (lf 9372063017957162926262) (lf 6051198666989325418510) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 1062968269248233492) (lf 11208417415)) (node (lf 106114751783085) (lf 900827140072210486) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364581849158054887438) (lf 7527091331768779194412) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132506789388489) (lf 1130531060959739942) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3359063) (lf 1108004266595762212) (lf 1220629)) (node (lf 991285) (lf 1144046257687216240) (lf 991285) (lf 991285)) (node (lf 1761367) (lf 7822239241346715402292) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 16846274670) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1351843) (lf 10940022812) (lf 1108004268743245892) (lf 1351843)) (node (lf 12953559217) (lf 109963377180726) (lf 12953559217) (lf 12953559217)) (node (lf 6510321741) (lf 9371864829330008408128) (lf 6510321741) (lf 6510321741)) (node (lf 134706483601589) (lf 5460875833932270125068) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 59926403964941) (lf 107212853329948) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 139654889193596) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 16845438984) (lf 1925283) (lf 1925283)) (node (lf 136905574121688) (lf 7231871352502177021966) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 1597579) (lf 14093884496544902529118) (lf 127552879132686) (lf 1597579)) (node (lf 130303739076749) (lf 918841537910636588) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 9150395794262824747036) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1130534357884059662) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3359035) (lf 96767089967126) (lf 1155085)) (node (lf 16308920467) (lf 1116998268757762112) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 1116987273641574444) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792478765) (lf 138003206406212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3691175955) (lf 3228003) (lf 8707800042780114944038) (lf 3691175955)) (node (lf 2056363) (lf 131951865233436) (lf 2056363) (lf 2056363)) (node (lf 135804653068487) (lf 9150503893848021368884) (lf 135804653068487) (lf 135804653068487)) (node (lf 13577312605488510992464) (lf 6124994647185017716744) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 30239724199943) (lf 13423108168) (lf 130855172161606) (lf 30239724199943)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338135) (lf 963882476215320652) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511223) (lf 7231871351402665394188) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 9002749779680795328532) (lf 10000343173)) (node (lf 61027123585063) (lf 95668451000366) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827885064449117683724) (lf 7896125283639350624284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798631) (lf 1130538756333289492) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 3293509) (lf 14496743446) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 1008918479804039244) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8929188018558074372242) (lf 9297978763947629002798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057823949) (lf 1130537660177088582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 153933104447496) (lf 3178869) (lf 972891880533131312) (lf 153933104447496)) (node (lf 16980123837) (lf 138550008840236) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930389) (lf 8855337975369133785142) (lf 136904298930389) (lf 136904298930389)) (node (lf 1085498367650955440) (lf 7305793433487435923464) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 127005875298439) (lf 15033720928) (lf 15571026024) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 139651667968076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348688) (lf 9372062994310682837068) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775308983) (lf 114358605185036) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 972886381095862292) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 954870335466537012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 7084333445201925619756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605860044900) (lf 16845553686) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745222791) (lf 3178833) (lf 96768029491236) (lf 11745222791)) (node (lf 1107989974220161174) (lf 1117009266760155220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771141) (lf 954858784151945262) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574799) (lf 1769499) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1826967) (lf 3473789) (lf 9076689904751377694788) (lf 1826967)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 1810643) (lf 9298122883533751631926) (lf 1810643) (lf 1810643)) (node (lf 68727329415221) (lf 1062968268442927112) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 127555161342088) (lf 774708756574732316) (lf 127555161342088) (lf 127555161342088)) (node (lf 44535120453641) (lf 136353804124246) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 882780298318929928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8121147509) (lf 6051207674188580175886) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1122313) (lf 3326245) (lf 14496727060) (lf 1122313)) (node (lf 132504104607919) (lf 1080971125167358006) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 9371765739143089799212) (lf 1712209) (lf 1712209)) (node (lf 15638241481) (lf 1130538757541249062) (lf 15638241481) (lf 15638241481))) (node (node (lf 5704491029) (lf 3539287) (lf 9003056033251550101540) (lf 5704491029)) (node (lf 499739) (lf 1144050655733727352) (lf 499739) (lf 499739)) (node (lf 12617996332616565440534) (lf 9297978767246163886132) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1144046262788374758) (lf 5239505895649074839560) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1351717) (lf 11543273516) (lf 127556503011396) (lf 1351717)) (node (lf 581699) (lf 117659958689846) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 1135012667535769664) (lf 8389369941) (lf 8389369941)) (node (lf 136905641205973) (lf 7305550241306580729868) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 59926403915789) (lf 963856087936163868) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 7527046286976412385308) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 1130512367516958732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072827) (lf 972874286065123342) (lf 2072827) (lf 2072827)))))))
set_option maxRecDepth 524288 in
private def p39572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6e32587d90a2317cc384450d8a2214342b853598cc64c349abd2e5124d4d5611a81a6a6a717cc3c652f397922fb436f8bf48a5b0e1c1f992f28a5714ac2b2852ca4db01ec9365351896614a29a7c74b0c4a17fa9a6c62509be4bd248dc38512354d2e168933e925f22a4497865ea69318f427d83be90a3242c42842e38ca201bc1e842e185c20c541715347807a1f5a96ac16f25a94cfe0b8933ea68b05c416681a925f619929a1c0d526832214430c94b10c14cfe31a806303510f2e1c383caa67b01d41e742c7831e0444161c2c7061e0b0a99dc51307951e5e07581128f231da43b28c4e8db71e5c2f287908daf1b6c2f186d6911b24f444653398eca1d9c6c253378c66198a99ac62903354cce26c8570a6630244061532f8e961e3a996c74b0c4a1e3a995c36505b54ca6454892e830705bc01981ff03054c9e0758118a64b043c16053238d1a1b623ebc091018d1f4e3e985ed0fad4c860bc81c18ca60702221c35f08854c7e07081e9012208aa98ec3850b12162c1d848a7861622d4453531b8b66149298cc09101894c5e25a8756a62b05ec0f4802492cb016c4b25313859a06a2988c0170bfd4c3e320930d86fe0ef297fc02d25fd4c2e1bf8067077d21ee43d8941926a2502984c29506414c1e0268114a60b05e432785fe90971c1c425530381e6143425f5301a6022dc43b18b66a6031d943b38bd6a5ff05bc1ef8059030621de042887725fb255442648979296225a97dc707124d239648588e4a5f3254c44948dfa5ca237a4b2c37f077a02144618953109523be4b2896711dd4bde0f3825a91e7254447949398ff624e297ac38508124bce02183aea5e317fc40187510ae1256617882f91a6121064ac884125df243c2de52ed8af22022975c37d072d4ba6019803b1f094b9e43a92e592a6230a971c16f03054b86035808aa5bf190c344474d90061d3296ec37d0c0e0f8c1cb52db90b221e296cc70303ce0c8296bc20b06411d363a68570a5ab0aa4304803703094b4e3c48816a5a303ac08a40cd8b6a0dbc41640c98192002c06652c1a58216f2967c591073a1182966c8010b621f2c41552cb8d02127c3a052c986c620043d7882aa5330d4c94c47738f0a1dcc2ff52c78ffa1e7440f52c5866a1aac40652c38b7e4b061b98915122e22c240cc80106c616b4415864b067e163440c868d02354afe2d692b88887079c13b8260887f10fc2a98442a57b15d42dc52bb8ffe164c3bd881aa57320041b1882ca56f165c40c52b589164ace36f91b482371ffc40b88190e96187c2ff411784fe1ce2002c117001a046a001c005000610dc0564837809a0eaa41ac007106e20d2958c69308590f4e03c83d2a55f20043d7882b0aca1d5a956c5bf10464aae8f6890c90cb254443243d3870e148c32883d2a5530db441752a78c360ea2952c7150c5e1992951c609030549ee1c3927a89cb0da441444d789ae13942b852a1853a0c8294fc59108c94a7614a82dca537013408c529986560dca94bc953124d4a560758134905f200441743cd870e0f32949c4b30ae14a461f8927c9287188422c83b0907b20f44a1528f8a3615c2946ce1f0ae14a2e9418928a51318a402783aca50f242c45f528582ca0a22941c95510ed4a063a587d4879b14541fa83cca4ff0fdc93ec64724e949ee28a83f507a149e6076832090ff03ac02582bb023120fe41f887ea4ef0e1c1e65275870e0f3a936c38724d90ace15986270e9e1e52939c18b004947d631186d490131fec40448dda3ea2372938c68d0dfd49be40081c10c9e194c417526d8caa0f3a935c179038149a60f3827504c1499e0a3816ca4cb04340838024a4c716442765261870e0f4a92fd2410b7d49761c3865507a5496e0bc8655038149163639244a4b3162c24e8460a4af0cec1bc48599296216246dc96711b524ce4a58932a4ab1d2c3c652538b161182928c58d249f0d14926c7ff1031492e4aa88b8a49324cc4a588baa48f243447bc96711ed491624f8462a48721ac4874845908a2372920d1ef121d23f648b88fc9087210c47d523f84f60de291ec8bf121621f291dc33b243520a64008828a47322e44aa8928a46f1d94198880aa46b1a343694937926e1c82919c1e704b948c63228688a45f17843e8522d8bda17cc37f522b8bc2178c37f5229908e2582913c09f0d36486a912c64b0fa124de4b28967126d24ee422893aa4030ccc9005223a3da255a910c7fd0b521b7c40f5213865e484a90fc2e50636099290ec17b02fa0c8290dc1e70451479e3fe86df23cd48664408953116d485e2158570a42b1ffc1a486cf103547de3fd91f6a4271fec2c3876510154846456886b92b621aa907c189241b0d04111520b87120e2c2b85209889215c2903c4af099d48162578500a40703dc3ac84eea403161c351880ca3ff0a548fec1e706820c828fdc1410b0e052a8fcd1ef115947de2c3880a923718941d748b390ea1c1e4a988808e0b1c142f587069093212445948339066246c2ef51f5927a25b2448c24512da24f4448488f92ce223a8f9c4b309dd47c60c781dc92731c84406893923df256c4ac51ed92ce25928f5c09f045147a61a08224a3cf0d542d4882323cb0dcc8f1c96512ce22aa423c84710e1478659e80a91775477e24585a10b7d47760a0857b0652052a2e1c42908bd17062e1854f0b81) (ReplayFast.packedGroup 6 0x4f8e7f683e31fcd4f5e319871d261a4d0646f849881b7017c11981a72682036a9dfd30f275b4d8c9ba53a981aa4d040d15399886e4b729b7c7f70e961fd29a7c3dd07ae43929a4c061268b1904119888b91164c3a96fc6050fc6199a969c621075940de33e87e90fd61d5c2ff5035a7de40dc7eb9035258f4fcc320823311154b1691687cea57f48ac96f52a392d247bc48248cba1d20f74879488b9196222c0d3526fa1d20f5c8715237a07a0f7481c52018caa0f424b3c64707a122fe30f88be92b715ec2de4955a4164f5a4a9c6352689254630193be929b18d49f1494b8c724dba49ec17924dd24d61c293ec918701dc4614925859a4ea2491c385269d24860339398923f0dfc9a4491780ce4eb248ac16f2545242e3fd92c492131ffc969481990324afa483c5a7258d052e0a0814a901f1fec407418182de06020c3c16f030d06160b78184829b05040a6414f8282053a0a4c14102910e561be839487370df41cd41ab82e206aa0d1c17103450efe1bf83be834f05c40d341a582e20692412c7fd104920863fe8820903f1ff440f49058ff6480245ac7fb246d202e3fd880a87830dfc1e0480d8ff62032411c7fd104503a645a80e890e722d44394867916a219a46bc917122922a648b88d6913322a444c48539152214a450c90b114120ee485883a9193242c464485b9216216a46ac93d11a923364a888cc9147256c451486392b6218a469c95b11a522964b388a4913b24d444e4839926a20e2481c9351299109e4a5842691c7252c471485792aa215a258c953096120c64a988308bbf24942ef49019246177a476c9210bbd23ae48f85de8ab724242ad48e9920a156a467c9070ab52296480855a9147240c2ad44b191d212c2450c8ed0961227647584b0884f233c213430b914a0c2a44dc8a30615218e450830a85272274149483991360a4a074c86301d1001e41c8006906320c4003483b9076001a9fac5f30da54fce320806708da4c329f8c64d07954ece03093b2a6eb019c9ba42e3870e0b8a99ec38726794cd60bb9334a62f200c98b41838c1e060a981c38b26054c3e033930ea5d300dc97452b187124ac295bc7ff256d20de1c28836879b01e41e64943870a250a953c385254d49ee03c927a8eaf200c3ab41f382f607ca413c801104d20ae400882a905b2004416442d871210b20cdc17703350eae1c283aa87630e141d84699900a1a6240bc7ff102d20563ff881490271ffc40943d1870e0f42150c17d054112fe1c584be90371ffc40d51f7866e47da1d6c38507590ea61c283a8a77b19449de52cd86d24b32066c8010199496e03d925aa5130e1494452158b2e48529f7c06100ce3f8a9f6c45507594fae18d831705b94f8638586fe845b1d2c3ec41a98c6a05c49f081a8844f089c188822ca7d301bc93a53e780de4e5e3269274a7030ff41c3851305c54d9634686d0a52f4d9498648818c66220494b9336a3ff18849cb48fb86ca47fa438c8710616245c45248c381d623ea445c8a9111522060b8837f1102230c0d49381077d4f9627b813491f70b6409a48b9807e4b82263c42b08c9130e034808a877b002c0704399a5f619821cbc03906fe220c4458955115222e4465839707320efc1de84c709861694210855b11f614029f1c7e126264f8697d8662a7bf4d5c33052818fce4a0269ec2cf09f634f29eec41d24e94f6e04b80e0a677194499d53d9921e23c64ad88f0a7af1d342b880f3097d4cce2739332a7ab05c412081a6a7a70d0c0b653d186fa0e629e7c17103514e760b8863527394dbe0b893b304824dba0e0c07702f20b640e053cd8b1217429aac17126a94f2e270854891f723ec4a88904a79301d493053c78c0e18bc38a8660a6e74dcc47853c58d1e15c292ec07b24b94f0e2d9852ea653214c9948660a7834ca442953bf8e3219829cac51f2729135626a8570a77b0e1c03c852307a14ea602c863f0fbe4ea2956c5a325594eee30884c90ed521764a9885ca5f34be413853718c364dc29dcc7430fbe2516445876b115225129b8c4e126e1227e4b3889f06154ede0608114a76b1d2c3e753b38c7211cc98653b18be61c0a9d7c34505794eb61659374a75700fc04543cf870e191c1ff83cea7534c4c3a1894f8f5a253c44544f589c61532278c4f10abe13d29d3c33b04454e963df852a875f0e141d740d9a61a03649d1c861118d4e862f18702a5f34be4440539f807a022a9cec2cb03514e5e1c28049272d4c4e0b89312a7371a2c357539986fe0b449a4937526c74d8c464539788ba0eb222dc45b089a15c29cac5190ae14e4e11780e0a723054402280c4a5af1ebc2ff42d785a60b5c190494f9152253a48ec955123a177a45fc6d10daa204496b483d907a22fa4a3c7ad127e254c4a3538f812203829c6c04502a2024c10480c2a71705c402c93138c7e4c4a9c4c68d0da94e1e1be802f07314e163468702a7071c8c3218702a70313dc9bfc2c902694df63919270a6e30e149b8537ba6a61b429bcc1ef06414bf697e88b8a6ef05c431f82d103514dc60269370a6eb05c432081a8a6e7256c48785baa6e3101c1d7536f91924d8c0d3536d82a20114968492f925e222a9b5c0090032189426f83aea6d3002400a84e102294d9e10b820906414d9692588c4a6c7242c44453618ace117a9afc21908ba031a9aec6030cc5)) (q (ReplayFast.packedGroup 6 0xb2c9e751058a2a504a474c8f311d1440e01d83d9030a4a2c99b51018aba14a287fc5e124e943f623693d6a1e7230441f8184a1d70d1c11250e98082022a873c61525c648f49e843cf80de0f3a872c06f24f9438e1fc808aa1c30944070446984a24e3a231c4630ac211a286bc70721ae4dd400d937ea1bb1904033823508d6222a86bc64100ce1c1c9c981a6a1a30964327926aa07350147f944dd86ce0b7a26ac4dd09a90176329805c9feb1db42ff405d85b24a02001cff50006073402e4fdf84221a4481c486186ba0de2171c5bd1146243a02ed0f921e20b8c1ea886121a21024881806108da18cc98692e5124e3f7c38e805ca1a703ac94d50d18392000a463c295057909ce176827290c30b8c43088c721d12e8e0f785fe80bb437486b8633261a01749728ba2a19f237c98650cd89d20ec281dc6330c0e4d6281cc09303e53fc632592c49fdb13ac08c4feb886a4b727f4c5af0ba13f9e1b483209fcb48b43ec4fe38b1a204a7ebc64d24c13de6031939c80070b8c1ea800307fe075486a8ff521e2437c7bc90ee9f3716242764f7980be4b1a001c00303b12e8e49393f880bb1c7486f400385c60f54878800300ba3fb48698f79174643aa7bcc46d28412e8e1fe90f2918b0544002405d9fea000c17190f121aa01741ea939d111223249f990f910c30ff487740039fea4254171808701120f548788003118e3e6c2098ba321d6434c872846d00c24fcc4a593bf118a43f416482cd249604d488080eb207a00e443084c921fe1f9c1788bc89747435491b805f21e22e8c09a82c91ef12e8e02f90f1003603c40758ba3279e069c98982c9045e3f5c7f193f325ca249c331860721cd3f8e73290e12072181c01c866312520574925936725d610bc0634fd7a1e243bc9f992e5124e3f5c7efd3f921cd3f5e3ed90f10e161c5c7ef87d310020dbc9b38fd69fbf441410c8fd7a50a030a7cdc8c700060b8c20490f321aa1024043808907aa43c491b90e908da4fcc9df92e50592249c09a801b26be43d430187170cc13de69e78ba3911223249f990ee918f0b8c1fe90f890c30e549e8842f086a180487d82190e4e4e22071c58b08bd000e171808707aa43c400188c717463e7407190cf252e4332071c17110c2038c1be90e081c7023c02f923710c2438401a80e297470f5420490e921a221847cc48c7a1d6434c7cd886180be023c23693f310c2231a001c2e3010e43c41fe83f321c6000c0758135059243447cc90f300be18d47f99219279d000e1be90d120763e64879817100be00c40478ff3116e22ec418885901f2000a071cff3116e1c1c41893cf01c64dfa171d0f117460b8c7f1933f1fbe01b49008fe9039a07247f68fe50c661c747f889291256492c4718feb273e3de47f98fe7008604e47eb84e10a8a0eac2db842f09353fc633093f90c0a3f9c7f8934d1fd54cfe87882e31fc601b4900940b21dd43b608480f4a11b18143f186629fe700d49cc4fe39fea3f8c1718ba321e23fcc84650918c224f42846d09108da4234a1090d4a12350448774ff383aa3f8e7f18ff49fdf13841d74fe3a8260b8c5d190f1212a01747f1846d21da43ac867939d05961c1c4938b7705c2192c1b382db02c60a742d785b50f9e2e9c3ed848b0cc93f8e1718ba0919708cc0d342e3a1e242441718fe300da48040e693ee85c72e8c8488fdf21e2232c171941128064dc409c8fd685c74fbc7f693e300de0b8c9fb8635269a3fcc7f78ff105a21f743898605125e4cfa848d091039a4244036920121e243bc1ee9102a69f010c9a2c61b0759424686a90f1282642440ea90ef08da43bc32080db21bd48de31a864121d54246878941311964d3c0218ba3011642449a7923709c24da40b38544a46f04e491b4967852a0afa465d0f11196259c7f548cb80da48040e688ca92cf43c44b388cb03aa436c874846d27f643424b3c967211f010c037808aa11b01848469345211d508616593bea83f0a5c07a541d8c8a1f949da541b853603d2a0cc4ed0ad6118294bc63308da018401a92972731505e47188baa4df181c4a64967a4de01bc4b390e307c643ca333c26f23cd199633385d30cc943b6237846d21d95056274891aa82701bc93b49538fc2254aa08c06f12cd503e14f80f4a81b26b424389bea80f1f543e78367243f16d40b1509388560272848d09307ba424281ac365243d3e5e21b92ea974701ac970800d026a0b24a038ba312ce00fc01e8043004e43c40ea81cd281a3e5c23690351ef23f9c7f1843726ea220c9258feb072a130407f85452753059c5894f979fd23e5c86c93a9219d50365d0940780d62e8c4b392e1008643c487783d721cd4ea6047805f04664ea2a01cfe907ae3f9a5d1d2e1007a010c013800d00d643c409a82c92806501c5d18fed1fd23de47f38633273222dc925870712524dd49fc8fe30e3a07247f24ba3a80e43c403592e1008600f40068135280600fc5d1940b88da2e825d1c02721d63e5c8709039011e10dc9cc88bb10b202b407e80ff16c22e8c14a82bd058e0ce43c18b8b28130be45d5540780d649daa02d23927f1500e93b934fa69e43ac1f190e090c3218406b5401a7f2181c01c892924964f429ffc63326194ff602f82330c6a069a9fdc64101b52396472892ca7f3181c33053f78c9a0f429f7cfed07ba3fa29f6c7dd0cbd) (q (ReplayFast.packedGroup 6 0x4332872c40b21c955fe01d861527a155f60359294aaf7193437f537b8c3e4deaabcc2af030955de0339296aaeb002493a5573a6d649d21ccc399034d55c637f87b728b155be16581a8aadb114c36855318c2a54c2445c067111554c601d95309297019c4a5556b8076185497155698d8e0312ab3c43716f14c4600c9310aa634bac91e92e28807100ca98488b8c82222a91bc615246d559608080ff1619558e2368964aac3181c97543ed87da54c292fd25f1019557e920880c849f1c9c12753bb8f960b9241ec83d2775093e327824f2709557639886170da9556e3258702aab300fc08a5557815a21644275555965202a45b15553807a0312aa8c615007621de43b92e2aa9f505c975554d8c061982aa5c587066e2032aa4c587101922be44688aea84b478459050fd87ba43f244ad425112a09c29c9c3df27254be611a92f926a9551e21988a4aa8b1edc2924a4188e62902a96c62100861014a9653838d1a4e0aaa1cb9f162602a459755418eda1d5aa9fc76d102d54eea9d953d165a09ac5cb553d84d209b459d553b96aa2c9c1378b46815f4b6c057550180965402a9cc6430dfd54de2f986d8a653016c99440d980c203623cbc04d0f2d54d602d83beaa671a3498255318c4254b2a97c621080254b622983acaa571dec40b5529859a2932a93c5eb0db1549639484a6aa47023c05755218c321fac344551f88760f9c975551da5d64bf40424895a5062252a8dd3c1010924262c9834512115466054814c8d671acc35f85feaa2f0e2c1c38526aa2b188430f84eaaa2716cc3df81310a5154461a5859b29be49343b694f8aa1f20143498570aa1b15eca2a550b825204bc0125509893e1b0c2cb84b30a660e74a7684eb0b861dcaa83c5a30ffa05042bd88a2aa0b14ac29784b30a99540e259853309d9540615d94daa9ff07b413054fd870a0e2422f54fb8aee5282a7cc6bd0d6217faa7bc7750f0e17faa7ac5a3054a4aac2de4d8b8b3e168c6c554f38bda17843c954f18d86119a152c359054953be92185bea9db19ac1e18412a9d718949f183af29d302f40ac54e78ad6159c29454e58956118a7aad1651eaa0f6c8c254e38b2a1deca6f54e18d1e10b2a6fc34b102d53769588570a94b166ca5254d5864e09a4a6a54db8c4e066aa6cc36d29af1edc131c5b11055097e131831704bd242e2bb925f121553560f28202a9a71b0c22f54d1895e2292a67c1ad05c1531637c94c4a99b00942fb842c99e3533468a82ef19e1533617a82e71a81532e0d693eb04b953263ce9204a98f16b4a62c36d1059530e8f18820a983163492648918dde224441254bf8af222d2a5ec4bb01e952ee19f924ca9734ef490082dca96f15bc190549da93a2572a32c0f728c952d62c1880ca96703bca58c751097d51861359460a95f1d4ca1a54ad8efa0afaa53c7b91055053ea539229029d52ae313862310350a962d182a4a95307941358202a94f1aac2c1880ea94b0d2c92654a38b06242aa50c4210881527e3be8816a713187c9c4493786aa1b7c2d48936a93b23cc267549b823a1402a4cc1b92655525e41d8900a92b1b0435a85fea8db169ca36549386aa2082a48c68d0c3e1b42a37c5a928dd523e4b1944aa91b0cc43b4880aa91723f428048ef895e1e7426788ef104151d61a49474a9130ecc292548783120af2a42c6e11045520e14a82c0a9031deca3c547f8c420ebaa3ec1b305b551ee8fc880ca8f30d24454c58d102d10f6454843ca8ef108421e54758b1a517aa39c625075951c68f6882291eb21cc47a546f8dbe208aa36c79d104151ae19b85870d362032a34c189057d519e2598526a8cb1d641605463884211e2a30c6e1126d517e362924ca8bb235c2dc4937926e208a7f2c64b1fc9516e32587cea8b319441e548dd91ba11d2a2bc6ef1045515607e814aa8a725a48f788b4a8a3208c46e8478a89f0c6c112544d8afe1d8c405544b8ec647da269c4d30ae151263d48820a88f0d64152c79f104108161528204865b0cb42be80a9288b040c0a7544391aa21ba47ec8fd12dd510632893e8915322a44b0543f885a15c2a1ec95f11aa1102a1dc1eb0da1426627186da9e6706b412d4f2380f249da78fd0991e46019c0328f1e9e47426479980631e45426602b805900b64262a1cc615250150de32081a6a86b03b415050d180e64342a19c36f105550c62d6882aa85f01d49cb5091899242421cbc2c9072e4f3a467c479108a233a49ac629080224d2a16d3c10cc54ec62f693b0a80718a4a01542b8a2a4982a14c321284f1d3c1504fef87de3fbaa12c6092501508e314804f07614ac604a92b0a65318cc1f0802d0c124ca2a0ac1f30641504634a81f2a81717cc2f18792a80b00a402a8084a807013c1d75329a6520212287c50f0a1215c29fdc4450ae14fde2708836a52f18bc389846b252d4fbe30d840312694f8e0269414926b012449a52c78c364b1a9aac63b26a94f7e0a89330a7af0114061529180f64a429ccc2ab27314efe03c927ca73b1854975533f8c8e4cfa9acc63b00524d629ccc61303093e5e30a8f96a72718e4014846b12c94dfe2148698a6d30a5416f50e787aa439a9afc15101854d6612080851097212c0d3533f87ee4cf2963c3f107594b161de808aa52f4f7c9865285a5d648e43305281806607e4971523780720aa40c2521980c6) (ReplayFast.packedGroup 6 0x5bce2d9813102c55bc61b18378addf1a0c3a056c590e65b12b76c61f0c321cdab75c56d0ac613b2b74c5b524155b0e32196c2adcf1b14a5256e58ca61fbab6ec5812db95b8e02c93ceadc352940b6560382be04b40939602a8a316a4a2856df8b020ca4b6ec0ff02955b6e034806d04b559ce3ff9433019a16d43259672adb30a04b4d56d781fe481ab6ac341032a5a52b69c5ef0bea1bfab68c01100460452b67c3410f0e1b2c40a56cd866e47eab65c4b90f621dc4b174f4b87b23d2ab64c29505b55b1e2af8158abef01acafb559582a25652b0fc3372c3d3cf679e806920015ace04f96b2acd30cdc2c39668ad8b258c4075569aad2088ab61c645105d5b0618d8222abaf1654aeb56b98b0e56a407f96b8ad7f03dc15e56bd8c8a1f42a47c33723f621cca4756bb897e15c2b5cc8f5240d5ade1ad946cad6b0ac41904441883e1102b59c8472b1d5ac60ad809cad5f0d040ca810b05795ab685f96ab82763d92b54c2952d4f1ee416e5689ad125a960358134ad470d7c1bc56a1832e513ab4fc06902c55a760068134ad370d841bc532183c207640369320ad3300fc161547d825a51f2b4bc36b23f956fe36095bead2b02ec11156938f7e5a4609882dead1f0304b3d55e98b2a57a2b46c58308722032b3ec2952cca23ec401967cad171c8c0ec561fa3f647dc07b961e90f721ec3b5493d8b6a0dbc49e5689852e03ac15e568786360b12b42c32b10155a0e3e5882ead031df4a6f567f8d8a565ab3ec29511f60d9440295caab8b0d04ae282bcacf706241418226acf31e040c882c2acef1b1c1135585819a1bc4ac256758c460b12a4dc799293559ce905811aac83063c15e493d927a5904af556718d864adaa2bc5a928ad59be34387f6acdb157c2b58466acd705f4b135669901a48a4ac75667900a07ac19056658682065c3c082beacc71b7439d562181825882b30c75928d1597e341828303120762b2ed4650516227ab2dc29723f9595e2c383372cae052ab19c0df2c65596608594e8acaf48a48fb54d5a9aa5956446886eaca70d043609651832e08aaa6ec15701825372b27c78d0581492692486aeac9b04140858024ac971e341615649a4220dcab23c39d08c54c961a19324ac8b0d0418d82b10445590e087816c927b070449e8073243d4e862f093a0ac83434449e963f80ee058a9dbc6d1008a4edab1ec6cd2b9d58ee0c482c2ac730c6c1888ba2ac6f06bc04381dcac6b0c6c18882beac670374012563181be06bc132562f85321d5a41ec83d212158b61a88372ac570a643b892aeac53119c2008464ac4f0a5c01256258df61bf41b68801068247f490e82990bfd588e2c8839d2bb213aab10c59902b1587e3ac82c4abcb1f24af2561d895a1402b0dd5f90012010c930841aac2f0d0c14a9616ac3310a421581f2ac2f0db440087c90f862e8e90e8ba3064158560c481daac271c9c06656118d021cfab07c299064158361c283870825582e2f285e10fa95826ae282c4ac0f0c8490e81eb0bfd581698880e0ac07482c98a560180920ec2affc01b026957f63a885feabf7115c25455f9883a104c0379260abef01a490f55f5818205b2af9c09703e557c6a19955b019957be32581eb0e0557b649f876aabd716d441355e9821e0562af3c6fd0bfd57963e185feabc707ac9bf55e1a3ee03dc3ac84f0a55316d495455df868e030411455dd8f7250caaedc367064156561a081890506565416255d98ad6117aaebc341021e03040ac54b58d4252d2ae6c541021e5732aeac19103c1574e0f68f32aba30a0cac955cf873e18aaae6c39d09e1572e2ff95c103760b72ae4c1910bfd571e14a9468ab8b0c6c11555c3856208aaae0c7b30f7a17fa26ec29509b956fe1a08279032e56f60f38224ab771bcc37b85fea8c30d6ca3052ad8ffa4ab2abbc3dd2aed553631a954ca99b0e24a6655b98aea133a94bc3dd252d440e30a9102a0730f8c81c535980be4d6281dc3d9207556ae3c195aaa9d71894a75548586b65212adbc59f240955e63099578a9f7120ca7d54f18b2e53c2a2ac32f28a951a61a094689f2f00cc7cb48cb80be232a074c14301d122861c188a089630e0c258489d87062272149c175052520e60ba8838884f0e0421355b586665462a24c3592891565e1a29596ab1f0cdcac7539d80764e72a1bc067286d52362bf948ca12300e4848405d8a2e01727f7c04d1fdd4cee1c3933a923f019448f5581856a5602866c6252199530619f94c0a9bf166ca6f534f88164d3a900c07b24014cd60279334ab6715dc24885beaa331614a8c55b18af656be19785bd24865432ad6c10d02b156ae14a9324a8cb0cdc2c3886b23de052ca3291f6ab5315fc07f833702954cae0d6932aa893169ca2455a78f661ef435955a58b5a0da441555a38b1612842e854eb87521664a7555a18b4616f24adc59f12b5567e37c80cc9c07380c2b8559d8b7a566e95588209e670d9479954338b6a50ca2adc4210afa156aaccc5510a9e0d543ce948b1041565e3be8814ab2b0c6c18781890449513e1a0944eab270d040c4944fa89e51a2ac8c32b2899563e2c3814cab1b0c5c18682830d8e08a2ac5c07326415626026933328fd561e36792b6a5af1ed496b558586de16d4066882b0dea4b5a90fc36f243d116622584590ae1560e30f9532ab0303b4a1350cd809a)))) (q (q (ReplayFast.packedGroup 6 0xc7414c96bab0bf0d0cb3582c1057e05dcb26585d8b32117ac25c1773095616e94482c2b0b30eb400785fea1db0a5c87655278bc2549ac2bc78b057d61562bc857b0aee3112c29c777262d136e2bc85771779134e26d84d2ac0f0d04b0358518af215ec2ba8c50b09f35cc64395b518656136ac88cd4b09705e40eb584990d656d2c23d183234a0f847a958458c420ea2b00c6212c01610e18a830d058961061b487c32f8d3f9e40082951fcd60fe031956eb07b056c07a583b868201240269608b07318d481c58378bda12fac1ac5b702d960ce03880732d9160c65a58269166160be193832b146560b62bc85771ae960ae1a19627a43a589c190582992162e6a893c2370466449a8a5c241229547e62f685e10f19436e19591f92d093e9e7d381ff21b5609e2bc85770aea36b2b87c159004a157c07a504b9e7604f4825564f85821d2cb87964eb04b235c2e05823864e0cac59f58218b3e13f2bb1c2f116e957fe00995fe8edf1dbcbb15211ab6a4844b8e581586de5c92b79c5932de552a605486a529515f2ec0a8162a713537c9c494a4aa930cdc43591ef2b1e552404f97caa447521491194b4a47b48f491b581f8c4e1e3ac0ec15129c9606e0d693eb1e656066311819ab02f19c43fa5815b0120c82b4ac18b2d295ca61b7880106965ca2c09c36f2bba535c09a5811afaa601ac07c13920e5602616a9808b01b00f498c565580165952afed20b2bfa15c2c05c6cb0ef22052b92c801243a5c92c04c0f1300f1d4c1505445865e1604a2258058b2613aab10c3472c4156b62ca8347017656b2b9bc3592e6d600e2d99350b0030cfc18457ff8482443abfec04b04455fee14d932aaff30cac40657f18f625fc2bfbc4b90ae15fd63d884b90a495fcebab939eafe31eec35957ef8a2e1f62978c65125e15fb63e2852eafd7010497057e98202481abf3c6c72bbd5f9620793aa901f0cc440757e38bc2188cb8157e18bda1442ac3c3492b0d54fe1a4953eafbf0d24190418d831a089abe9c59108ce5f4c23257dd8c4a1e4abedc18d03b15f6604c842cace70dbc400921d2ce64932bebd4272fab006c00a80e0afa70e7425557d184ee495abe7c767240d59ce35c9672af9b16442b8844d09e55f2e34d8226af930cec14096f0af8f0a7416e57c584ea06b41b29232af8712f43ab422d8fea08b43fb5719ae32075abe0cf5b20e604dc85d57bf90060a7c19057bd8be217dc37f57bb8036003406257b980360312b9bc5a72e6d5e263ac880ea3f747ec8fb80f72f115ede4359770af6b5dc4914948caa5705dc0bc81d88613164ca95419d86120a2c0ce57b3831602fc11357b181c2058abd7c28124af0d8492b57ad8d86204abd5c33f10c15ea6bcb92d6a9e30e141c4975529e15e9e22c84eaaf2f165cbcb57a5893e5e8e3428740af070764bc181deaf431b7c40f579f8e961f42bcec33f2ed15e6e1338378a47f0d7c91f5799867e205abcbc6c92f2b1de4409568386d25a0a7fac597256e205c35b86c91fe95e4e0da82e0af23191c2ff56f38ef6204ab2ac00901c154661b396f2a95352a4b2a9518af1f0a1c1bc578d867e5a6abc5c68703bd5e1ebc38f32af131d64b7f578786364caabb5c3372ed5504612b9410af0b09ecbc057838082536a0cec2dd033a090abbbd7772ee55e060d693eb299e056c799577f8a821fdabbec7590fdd5dee14e876f262d091e12393eaaef318741135647893e591abbbc87312c6484abbac3a50c551dfe3bf876f2bcd5dce2c39454aee30cbc2c081030295489e19b858710d647bcac7922710195dbe1ac946eaedb1e64a49576b90d647bc8fd82ad23ed5da613f96a2aecf18643c7576592c2211ca2a57638efe17fab62c587066e5b14ac75761803a003c062575f86aa51baaf3c6fb2bcd5a76bab969d018d585e3ff859b0b6a482c1a2836b052a4de490e878729ee585c37e95eaaebb18240c2575b80120452bacc2c100960afababc0130012031abaac01f0022030aba9c3450f12164c40d57518b22119c2b584f2ae9f0f549ce574d8d463bc2ba5c1ed016e424aba4c0c702b15d1e2f985eb0fa95d1629984b324c70e749315743825a5262ba0c61f0da506660cc82c2adcb19a4b72573f82f605e412e573d8c461b4ab9dc1b104bd5ce636e881eae6f1ea441255cb852a1e043b895caa6f320149bc5735896614cc2c8839d09d55cce096812700495cc61af972f86720de2b96c5912dfd583e401960eae570d14a4f52938b224a4aa08c09728215ca690e97278b365294b39868d01995c962cb92b70d6e59cab91d5f7011559662cc83432cb15c863a5922f0f195c7e47e84fcac830d0c0859640a3c7478cb8ec32706e55c6e3c49324ae331a1c04557178eb203dc903569386ce5a4ab8ac5a70f5251242579713824a522ab88c78326495c1e3c185952e0d529e1b494a6ae1f0af431382c0ae1b057c4aa570b86ce0b72b84c079026951f61b3947cabb70a54aed41e3857e0c840bf81e304015726087932505860a64ae45707821e5bfa448c5a911215c1619a944cae0707640f0806d24d55866b0c832084075954101570182625b22a4bc35506e506860d0819f292d5bfe29a91f2adfb169446d88f708f2156428056fb8d021fdab7cc37324225b728fcd1f906e55bde3cc9691852a5a42b7ac86d10ca04faa47c0ff291d) (q (ReplayFast.packedGroup 6 0x19149f784e7267e148428f83190626200c18f88051c4655c42ff98591dee05dc0bc8453045639ac74082651de207fc1208a128a3f0f54273851f09ce0f5432295748a434fbc3f48fc68a3f147c33e87e50c8a0ebc1d68451088a4cccc77451f8a3e5162273d3ef07aa19f43f287e90a42139c02181d303aa54b443c8fd11f6e3e747d48fcd1f460aac30981fb030221d4383891725c23e5243cc67d07aa139c021934f085e54b40e981d50fd21484442910f21aa44bc01981f9030621e442c952309863ff2442c4e7269e10bc0e981d500860f543f4914f011601a480e90f910b700cc0fc9523110a216c2e9887d25012216465952310b22212273c7e90cfa0f54c7d804d075e0eb426c84e7088a3d9409d8ee3217e057c2b858ff85924dd2290c3d5039a63ec02683af075a136427384451eca04ec77190bf0ae2148446158fd9eca46541ef91a8b1f73d9409e907eb1e763cc8ca58f985520aac84458f79eca45e41f291a8b1eb3d941ed9178b1e745e41eb91a8830f00cc1558186b1e307fc0e990f8b1df5bfc1e5530b8c824c2ac76c71b229d63aeb2491dca9870d542d394c330f96356c6a8f64b1d321acb6658e78b22119ac72c5a328ba524ac71c30d061e4ef490082dab1c3162427558df895646a2c6ec56b0ac213aac6dc5650ba162ae2d198aab1b3164427558d7a1e20aac8db575b802a5d6ac6ac3db027646549de90beb1a753bc0a458ad8b164d842e85609867e20529b9c5750b3e4dcc90351f38b1214c48f9551586820624b0453c5aa2a1b4440293c4b13309bcb8e5895ab42567448791ef0fbe5a12218c7630b061fec257859f257a243448788f123de132c405880905fe10c445257a9865609bc351947b2e3954263be98ac9227122c36f91df0e431c8449d89128ee715ecc4a98990aea2c64a84877316225ea4592835531aa2c843bd921516120c9cc128b1f04de20a41b958cd85e62c32c12c6c32de55ea62bd8575163262644bb897b312a5e84c6a8b20af435bcca1986b72f511dce2bd9899312a0cfc3b9981516491dce2bd857516325e84259989930022c84c4a97130ae61dcc2db84ab073a14cc275878931a55e862bd98990aea2c64c008b21312a5c4c58f95090a9e2c6c3ce8b17319a5e82b89c33f2ce124deb899448905360944584773aa1215ec2ba8b193132625458b877331aa2c843bd921516122c7cc008b1104de25dc4bd83092de65e5c8a2830f061a1a6c35b8289126e2c9496b92af2bce20a2c6ac57b313215d458c890931a70bdc58658d186e260d2c30c64707951dce3b998d10af662642ba8b19312a1b0c316870b2a1215dc2b98813235246cc26f84e330c2118c8b790730856183401c839b0186492c01e89291eb619b48d783e727f16346c4c95873129633ec6694568ee75424c4a98990d8615ec2ba8b190ae625ec4bb8773319e137c8d458cfb12a15ccbd69898b19b4aac2e055098af615d458c897712f66264c4a857308fe542458b848b090e2c7c58986c3073a1dcec3084630b8615ac215877309e648549eb55098af66264c4a95090d862c7cc5bc48b162d5426a84847f0af615d458c9899312a2c5c2458487163e2c4c1ce866b30c2105c231842b007a561c06155098af62c5c23f857b0aea2c644bb897b313262542b9848b090e2c7c58986c32a120e7423185c3316e19343b99261242a62d2c5bc6c308c659c41a498b524c2191c39b47858d921e1440d58a98b3e16f2a4ed48d0ed25272c4bc35b2b395c9e1a59726ac630dacb1855cd8f06573287ec06121f9602e1949896af870d24c05545786b6515aad5c3432b5555e601b9578aa1b0cbca8656a1853e5f0a440c0671101435e03890d691df169c47750378ce240da92fc57924bd52e603c94b899670d64659514b8c325a82893c5a3315216f2885c515316d40661aa835306a233027ffcf4307c63d727fcd10b1ff2406411a8ffea217449c8a5910ab1970cd440558c980360452c63c33302996316a518bfcb12f0cccc4b58c38ca21f62c44c61b311163064fe8a0f0ec6282ac5fc86b2b5162f631283b0b17748a4a5151eba8ca563c18d91eab173528c59658b780f20f42c5ac0130012030ac59c6550bfd620e27784ed0f1601241d6560188ba5802315c7810c5560eec1d83aa8c57065c3155881b1023d0cc418f5cb0b7616c27958b18bc20f42c57c56b0ac213bac56c34510355176a2e896eb157566c2df58a9a8e22432c53c5a32925629618a830d057d628e2d18355258562863c184f281df03bc08a588582ee6212c4fc59b1035627620b8385073e17fac4dc355255962662bc857b1645625e19b8c88abd30d0caf450ed896e43b2c4ac57b0aee2c52c29c29930a5624e1f39162b1231b14ba9588fa806084c231588d935212344d1588ba8ca243ac44c049075d621e194814cb10362048b883db231d62160bd8224b1070f647a6588187c20f9c8ac587f8aee15d46b6587d8656525ac3dc6230db15c3e1a1964d2cd65c3ac3cd3f924725582c3bc5770aea2ecac3ad4f516f14d4e30f93530db161ce30c861d057d61c6c188b8cb0df186c1d7586d8af215d46c24d898f3e1ea46c4586b86aa436ac34d2411015619e2bd85770aea30f2c1dc04f30756196a7a8b0eb0c70d14a7b881aab3b168cace58618b2e117ab5dc2972d7554de2f29536ad77) (ReplayFast.packedGroup 6 0xf54bf5406583a601940cf81a51d71067e03281d327f21c1c0e28e77039e3a2c0cf8e5525ca20040338641286e4dd49859355119608bc1648dfd09ee4d6c77341a580ca074c9fc8707038a39dc0e78e8b033e39544018801034a3874119805f1196068c989862d0592388477441a583a607140e780651d164fe43838e77033e056c72a419f900a2004031921905964d5431681a308a63b9a032d3f925ca1c1c0e781c506320c74709819f05b6019431a81a52432394a0d2d3fd0c6a3de470782731cba0b349ba81a51c9e08d41fe942f1cb109ce40093811c9e019ca1b930b26aa08bc27b935b1cb101960e2831d0632067c16d81cf27f2384c9728041100620047238273321239c4032891f1cea0efc9868e7f09ee1f6432593b31cf6384423580691ce6103c0454273838a010473a806f07fa022a0cfc1c5039e4fe470983ed1252492c0cf862d0c6a09ccc84419f838a073c9fc8e130e0e200c400819f112e4ff49e782c91bfa385c3288e218a461f6270bd2e50e0e4d549e782c927fa15bc40185690ac620042b68e170fb2192c0ad928c9c2f13dc1df815b1c2d37f69fc87072626056c7104897833e07140e793f91c264b9418c831d1cda39c41df84f7112e441416e8dfca20b201418f83191002192cc818708912f4ecc44b4dfd838a55f471481cf27f2384c1f689292496010473a95ff2fd610242078e6f1ce600e47f98feb2ac237f473c842f043e031a736c1c5220a39d2139c31d0632071413982dd070e010440288030ac615b40bb92df0bfe39bc31381911cfa4244714957d01d614547f64273a70239d20cfc1c5039e4fe47098707033e09cc9c08e7527fa056c70d4273838a073c9fc8e130e0e39b40ad82729cdb07147388061112f056c708419f838a073c9fc8e130e0e067c0ad82731ce201847084273a7fa019c70b419f82b639b40e281cf27f2384c1f6892b112e1c1c020831f0632096c0cf827327fa0b34710427384e639cc1fc92e084e71c74139419f833e6412736c31d0632071416e81cf27f2384c3838805063e20040ad825b168a64149fe82351cda387ac82c8051002384411b8e7b1cdb19343844e138e0e39b47bc8e491c263a4c16693751d0a3a24882c3fd2209384e3838f791c923a2438388012702145c742943726ea08bc164935b1d1e252c86b8e12a7f3073c0e281d30ffe22dc49393f91d1639b431a908d1d22189cc828e931d124d343f38e8324aa181c26093d109c600e471559058c6a423474887e10cc6181c741934d1d11640e0ad825aa7f3074c0e281cf124e0fb477553c78c961c2296fc805100605dc1c286290bfd114e117870887db0104402856f100615a42b1817708a60e1c96f862925e217fc316864d12a242341f687e11dba4d3477c43ed8cca4a9438e8eed07da3b3296fc387100a15bc40185690ac605dc96f92f10bfe18b432693c71d4e3aac3f092a4a78f181c9e386630fc23bd296fc6230c4e4f8431a8e791cfa1c6496f53e192a24234777445380822014400990308a66424c83822f321639bcc8293f90c964f82c85cec5286e2224464930b09ee3ac403388010c0e4fe4ab8894d0e161f6c7f88efcb20f641cc84c6330c6a39c2c83c8051002641c32587010e164fe475859079dfa20043f086650e161c12c82ce711cde39fc3f0957088a70104402880302ee0e1431485ff0c5a192c2298e7f12a21f8473c86652a5a1c747394453b20a019c4a8908d08a63b1c76e871d12a5114e204934d075a3bbc77c845312a61c7476759059d6e42349a68ebeb2070c7c18c825d320639c475e863b278e423474c8ebf269a3adac81cef70c664a9438a93c70cc2180430186051d621f6c38a990300ce437411a93551112232498584f71d8e10249a683ad199a3b3c250854a9d8f3b5ca968ec6b20739f49a68e74911708d444553b3a5ca1c1c9fe8e7b276639c2c80ceb91d460f6c6f658f78c0e181475458f5a8061274a11554f886a1834aa7849ab1e3190446588b32ad563be0338398b1db017c1198398b1ab128406485cf1f8d3e660fd8f98b12b18948f9585989221a8492f56abad562fbc3558bb8ad571a943518bbcaae3181c1ec9336aa47190c32781da85630ac4a1a549f8c6a198a948c06509f60f028fec7e5265d20f6156883c873318d41cc50e586aa15e4c4a50d58dc24ab27d1c3350d46497a509c3450b1a527a442d24312b521e61b1882a89cf0d048fe96670e0513663f484e709b2073489544d989b20f543f498d522f11486c7a919489cf1fa43f284d909ce0f548bc91c9235263540e981d521f2453c01d939910ea1c1c29093bd232a1904465815b203914869cc88750e0e42fc48b82cb00c646540d1933f04664072273c3d508fe63dcc7981d303aa07349de912b22f2472487c914f217e00ec1658063273221d438393550346471c119942f203913663f484e709b244ac0e6929131f9136627387e923521fa4273852131fa4d3c33e83d500860ebc2c881d503a6147c3f291c9232a43e48a782ab0c2621e443a870726ea245c16490bf09b213bcb7f84b72d49136626c957c90f3060494081fb1f8e47fc8e244d98fd2074c0ea86830cfa19143d885b309b24d3c1c2933308b2113421491c51f8e089c2ff98ed31e228aa290c7e907aa4ef485f90e52d55147e3f48ee289cf0e1434183d50cfa))) (q (ReplayFast.packedGroup 6 0x4e2a44bd2df071a1c2c5568cd11ce23aec02c86030e1a3af43258ec1129a0f54a01889709c204f47184cd1a5be19341c68cd1112e385c67cc13d1c7533463868ed71c2e333609e8e3894fb14541f79276924300a4042489199a21b7c666488790025b4a11fc0290c06547a0d2c43b25d5067e0cf81d1034a221c65d819f034a221c4908a7d11222ab43f08631110e4e2c3838927047e34f2448c7e1110e1c2c67c866507aa0f9c75894030276224267cc9270e0e4e2c53e4921834a067c4438e8119f2248402c895307d204ec72c872d1ca133e64908aad19f2180c69ec13b1cad33e63f086310cbe249c3838cf9271634f473d4cf994fa01644a649218fc218c43858aad19f239e47238e7b0c0634f4331892725ca247c4904d3d87c224864908e7099f31c2c55687e10c6201649898707124e04ec72c8e5726ba0f844908e4e955b20143ff8aac92432014400957a912f3adc74f8ed90c9a4b7a443c1d100ca37b46ee8dd90fc2225c67c8cc11be219346f28921110e37aa67cd34b0e0e249c03187e10c6a01944a9865f07aa181c3028de11be6500c26f8dea998320143ff870b0e1a37bc556c2152e79225e9a58707124e18d40328805100620040bb92df1bc2181cab8865f1bca1c2c1c385ff0c4637bc38686ff1be106960cf81d1063a0c6416d8065100620040d288971bea19443ec85131bd5225e53e8aad0ca2225a556c059070e2014401880102ee4b7c2ff86010c4e2ab465d8cf90fb2144c6604cf99cba3be43f1956e998301644018569100215b429487d10fb655bc7294cbb82763952556c80310022ab477487d90a263b52556c80310020f9c7558e9f0477144c3ec41a5833e074418e831905b6019411d92df155a64040d28cbb197b0f841f38e98997701944438de4955b3c7c4018801155a32ec6f68ddd1bea378416587d10c0e1f6c0d44cbb82762ab640188011caa39747278e4d32121f643e884f70fb60efc9ab95708477019411d8ddd14fb04ec723423b80ca08ec3258df5112f04ec72e423b80ca3c7c0cf81d1063a0c6416d865704760b2c72f4891827a394c2708e24847718b40e880650ad215b49e78889119208ec27b85271122393c09d8de4912301941df83d5110e0f8472a99010272500c2708e36910f0f540328ded1bb20f6409c8de11bae1384a01423b8c5a4f3c38389270bc2074403288050ffe20043e987db1d8a397c11d827504fa1b4c09d8ded1be237bc11fc6030e1a197a11dc8010fa61f6c31693cf0e0e249c0e8826700ca397c11d870b047e04ec6f6957107ba197c6f088871bce180c027952f1bdd08fe0328665027637b211dc80104760f54a10823f19763304139c6df1ded08fe40082731ac61b8c11f42738dde08fa11dc897047608fe09d8df084772004120823b047e22441398d4491231b844488d54912f09cc65a48879daa0f846f542739dd60f846fb419f863a0c6416d80650ad215b40bb81df0c3a067c139862d0ce219b433986430c8e14bc77e8f1f063e0c6412e831d05b625144438453112e34f4723489790020b344908d451a7e225c3708e58928b0c7c18c825d10023a147388ebd059a08d444b4887863e0c6412e8801110e391c73d82cf09f6225c6b086e11ab9221e4009313059a222446488871cb2225c11a8e48912f32f465c879d1981221e166880109f64a446b08d5d02721b7c71d93711db1114e76283ed9d620f6c6fb427382ee0c7418c82db00ca077c30e819f100a200c2b4856d25be17fc1c3852f07da114c3f5868704e6221c44b8ec5128a0f6c7268ea909f624924a2cdd9059a13ec53e48979bea3b041ed8eaa910f377473883db1cdd114e18e831905b63a042b4856d070e14bc4008efd059a2a3453e879d15090fb61c3831d06320b6c0d282730d0e39d41c385690ada14bc729880105962a3453e8a850f3a3b72139c5690ada0e1c297831d06320b6c4008a77155a2ad43d48e7f059639720d2cdeb1d6e0f6c74f419f900a200c2b488010c8a1f643e885ff0fd2545a032c1c5039e01941ea8273033e0694a2083ed063a0c6416d88030ad220042b699090a4e225c3e987d90fb6192c75b83dd1cea3a2476c8ec7128a1c54301892e87db0f549c0888725be500c27083ed1abe393a1f6d381110e13849a683dd08a60fb43f18e3d0272396a1f6c64b07da38ac09c8e4887db642467c8707124e0fb267cc9451c8e04e4714494580ce245c72493551cb1221e76283d91d611d7e271878c87db0fb432f41a5833e09cc03283d5039e07142b4856d034a64242978dfd0ebe383c4a288871d89240e2608544910f0f541ec8e4d1cde3de416584fb0fc2173c44381390a8a240c71787ad09c61d0c75449459d820f64755475f8ad215b42979403269a1304270875f1cba04e471f475f86260c74160831905b664243af8e471ce238a473e82cf09f60ab467c475f8fc20b343af8e5b1c4a393c30282ad0e8625149ba475f8fc23de444389030ebe13ec6afc1391c611d7e16687ff0272357c67c87ad0ebe38f26fed909112e37f475b4e178c523fba709c7e11df9384628a8f229c1f383c1ee83e31d31383e75983d91d3537f61ee8e751d123b7476380670fc24c4c3018719125d225e75b83d91d3d114e301860531ee3b3ca968eee87db1c5477b427383a63baa0d2c06500de0f54874419f80ca) (q (ReplayFast.packedGroup 6 0x4b7c98286530ff2384c40287ff26ba1994385888b11864a94766956d1dd9230e40287ff1d1a55b4743488b8e3a1c4c74747f9833e017496f8653036e06d440288030c520e1498283e10c66249c972953509ee24b442887f907c218cc02d892725ca4c34235846d0276387c0ad8e588ff3016c04280290056222c08e81350ff203ac66689351c65222e4458e09123e37ea445c88b123e3b7449a8ed09117394c49a8e508ff337e494a8dfa80bb222c1f0863300b6067c3fc88c3005e01746e98edb027a04ec72d88e90fb61f8477c8517110d01760cf8925057600bc1f0863300b61fe409e813b1c6a3744712805d1c7e1f84474d571207624a4493924b25ca2204ab095350afa12bc26784210b4a23a2492c62710061ffcc0f87950fb61304ab892391101230e4458ea9027a04ec74f8e2f1c9a138c43f48979006200432982d90fb1222e1f0863300b6067c0e1888b211a249c9729535261a13dc4028801027a04ec7178e4d118601dc075813502b65e040da8e150e1211cc753488b87c2016c017951b1115221e4018801110d222e319908c910f194c3e748818c0e0f9c9c34663843e1b62201d335009e0c7c18989352a5e08a21cbc80310021f3c3e884f70592198a0cfc3971dd624bc032831306320c740e8819f0ce21914339864305ba100c1bc89591a820bb46b4451f8f3a3bf2229ccf11a62340c1758d6888070c7418c82dd02ee18741e685690ada114ca0184031ce23b044a284f70a4a2494668440387be013c18f8313063a3b8c769937109be100c9f782c104524cd20cfc1770c3a0f340e8892f033e201440192df0bfe3b1418c831d1d620f6c28f82dd1102221c3438a77059a3a02443c31d06320b744008e81059a2a34542879d0cc5220618f831910023a4c73f8881112e1a14443825d1dea08d44458a4b0dbe291244bcab105e229da440ce7f1d260c7c18c86830d0e221c12e8ef5046a28f228fc51f1d620f6c40188010f9e1f4427b8517059239d4331d3ad261513a628b87ce879b201440183872f210e5e49784e900ca19640ef819f072e0f3402d83e10cc600bca8d95708cc70f8402d86331cde198c7558881112e1992440c3e100b618cc40089270e0e4b940d393cf077e08bc16484f726b63a9c4a5815b1c29198e9c592fb12990f361cb84e900ca19640ef819f02ee198c7378e9900b222049c58707124e25341f48e9b079a3a7a4a6c63512a6225e9ae870b155a3a92440ce991006200475588970a4619449de86010fb20f5416481a88cc70e5c0cf860707ce220453e894d249624a4331949f32120f4c73f494d833e0e5c4408a7d07ce33044a68cf91cfa42447144cf987ce181c401880100b206a4164813d199a38c428b98c29983181c01783e725d610bc9c384c1033e0e5c4408a7d100a1ffc0bb804b01d6330402c81a90592046408a819103121b6467c8ebb02a208fc6ff4cf9900a15bc2b48563070e5c2497885151db93306075804b100a15bc2b4856302ee39c473f838725e2064408c4a7d87ce181c18c831d0f3218c416e86631252249c9258707271639c473e8079212239d47148515252922061f3860710061ffc31388810c62198c494892724961c1c9c3938b09821e5415d8a7c9103189c1f38607100a15bc40185690ac61ffc0bb8881070e17fc978862d0cc624a49259387129a130415d879491030f9c30388030ffe39c4760949f1252492c9c384c119823ada1cbc4e9033e200c3ff880102ee1f6c3f087e31df6189c3c6981f09820aecb758881072e225c1f39387116e1c1c4a685170fa61f3c164862d0ca25b8c738494d827a38fa44bc8050ade15a42b18eab1d320e1c97848818c0e3ac21cbc19f09d21f6c3f18efb10061ffcc0f82bb0c4e1e3453e83e100b65bac3f086330fb604743fc88011c263ac47228dd50a2e0e5c3e944e9925e253427488810fc63b6a440c897125e2534274819f199a03ac73a8cfb1102181476d488187c2527c4968851110250140388e1a89d333342748cf899f7019432c81df112e24bc4a68ccd1cea067c07583e1009e15bc2b485630ada33ec4408e030026084c9af4cfba5be1ffc30186051c0e3bbc109845d2a4d33e631488030ffe1e5415d8ccd827a38d24a6c94d1d0129f609e8e28929b24bc44b92df0c52067c40187ff129a192c28b8a7d09be33063f3878c94fb4b7c3168a7d19f20f844a58cc1211a249c86b813d1c19330609e8e3c94fb0f8496f862d0c52013c07584e10762500c2008a7d1d9a3b3c4a586050fc63864038888094fb0f8453e8927211a3bcc38993932a9a381c22e8eee94fb1c1c9729375261e4fcc164846b026a01c470f494d912e24bc1d992df00ca19640ef86571dfa0f8402d8801129a254c30186050e162ab43828eef04ea5404666492f80ca37da44bd2df0c520e14032865903be20142b785690632158c18e8177112e37746f292f10c9a0b746fa8df1059a33046f5806506260c7470b83ef1bae500c26f8df305820ab499a828319f5225e762889700ca19640ef8629070a20142b785690632158c18e817725e20b744978e130fea3a0477e82cd170924be189831d1c2e0fbca0184df05824cd410a8ccc912f019432c81df112e067c762807914fa4b7c2b4862902ee0e142b188050ade4bc4301862d1dba24bc73a4cd189be3afa497c7e1125e) (ReplayFast.packedGroup 6 0x150449a49538a7655124a2c8bd12a6251253bd2412a95254e1c288bd1116270c4d18953081a17048bf890f23de47dc3f189d092a70e148bc488b928a17344454945870a45ba462c49d14ed22f64d188bd0b0e0cdc462894512a614ec2a1854115ce29f456d495392a626dc46289450a7a270a4a9c8c5128a254c19b8587291e2ba453ec4af2dba03fc525c86d11e613324a9c5370a662bb4a478ada928b23142c38953085e120c51e890f148a14ec2998945291e2b2a4a9c8c50b0e2ac44878a8d148a14ec52548bd93462314497847f12a629f445e8587151a2ac448747a181421a7c418883302460eec3d08504956311fc1c2886b2b1e027c8f7954b155b1a6c23189a8951b16f452285a10a662b2a53ec8c508fe14f453b8aba917b2b6c55f85911179254e49789a3118a161c48f890f12a6292c29d8a451385292e4a98587291e2bb42de85a115a1291652285bc92a7231423f854314ee523c56148c588fe0e141c384130d0a254c23f8385070e104c20a8a7d03a6270c23f8147100e179c01180110bf2231408a878d058629dc5258abb2f6a296253ec47f070a0e1c343841294ef162c45e4a4b939612144d8495388fe0e145258953121e21ac8f78935147a563caa5809f0d36118cad48aba949716844d84a458b42167c5664a3d866e256643591ef2d1a563a4a9c5870b7925364a68ab709222b3a4a6c48309162b024a2cac309062b4249ac86b23de5784b66492f886e10d4b344925a452552a48fc86b23de5b3426491f6918b0e141c58589118a13b4474c75901ee595a462c38507166382461c8010b5a482a45ec389070a53f4230869b112f027cb34488b870a3ac42e4920a910f127cb06487f8c961c9c9c2487787d2181c01792eb25fa1e6a3fcc5e10bd61b523cdc05507d20212356c05b005a21da331c3350d4615e440646298086246a0a2c60d0289175e276947309dd174e01d93d088bf1634bcc4403921e477a11fcef708d63b1211dc64f0e11087e2368e22838710dc55b41a580c211b49ff4145806a06920a1c143028a20c20cfceab23b210ec704419383261b8c3778d9c832736643708d9680cb32f46f283d91bc1017638a805f25f1015e40188010ca208ea027c19f009e0f54936804f00ba067c0e380651bca3ae41f483e71d663adc2018e98809f01747628177033e1ab40c881930c4e188c32a821f00ae013c49781c3038e158c2b685d31d163a447468e870bae117c11f45d7900a2004385870d0dfe3a3a2e9c177033e1ab40c881930c4e188c03d8655043e015c027892f038e201440085d70cc6174c3144663833e071c497804f02ee1ab4311862700ae087c32a807b032606442eb8cba8c5334f411f813b1cb508fe3f186651252492c4409091047e04ec2608e25118a37ea2ebc5d71d923b3c765879b0fc61c647198665247242422ebc5630ada117e93d84eb08bd174e38587190e2a1bfc776445fa64e333210fc057009e24bc02e819f1d323a6c32a813b1c9a49ec74f4057809e01740cf81770c521ab475984031d6d013e497805d033e05dc02786270d5a087c02b8e98843f05dc0cf804f0c4e1ab402e845f1d76071c75c81c31d0a1c74497847f00ca20143ff838d082e174c21784370db2087c6ff45d38c0e00bc97588bb2496238c494849b0cca16dc09e87db1d6e13d4718445f833e071c02e8177009e189c3568eb903863a1438e847f00ca20142b788030ac61a6c2e9845f082e3a6421a8aa91b2a4c1439d45d3925e067c02e8177009e189c35680578276393c09e8eb71c62137c43f404f925e067c0e3806502ee174c02785d70caa1ab496f86010ff2015c38b86611252492c331813b1c99015e7518e55005e10d402b951c8ff301ec32a942b0ff120f63a1883c8ff311fc32a807b27b91e6e2b1856d01d650ac7f645d7809e1a6c2e9892f00ba067c0e181c71d723a149f08929249604ec727813d1d6e38c42eb8e990cc700bc7f545d78ade158c270942328064db4b14404f925e01740cf831f0ade05dc2eb8385009e18a496f86ad036e04ec727813d1d6e38c427092d101d64db494d96b130bd175e2eb85d3125e067c0e186630c46064c0c88ea51d1a3bbc9f0892924962204848813b098238e49938e568cc7175c2e9892f00ba067c0e188050ffe05dc3568e851d7e3a6438e908d005e40e44948dff24964b7421786631d751ab64028803070e62ca2ebc05d033e071c402880302ee3ae477283870caa1ab22e9c92f00ba067c0e181c700ca201440181770c5a4b7c2e985d71d723b941c386ad8c4617fa2ebc19f038e070c02e892f0c5a4b7c03281770ba6201440186310bae188c2ff85d9870e3b122ebd1d902763b5c3fc8e568ba7174c38d87171d15174e2b7847f0ac61a6c22f862d100a200c2eb84350ba657542ff8387082e2aa22ebcea31d3218c4755813b1c9a148c44b45d38ade11fc2b1869b08be18b42e985d7005e10d497588bb117a492c499894112521ab43cd86310cca1f6c2ec8ebf1df2221c2898eda8bb31d8c3b285d88f373ae403d813b1daa50ac72a45d98bb2174c2b188010ada1dac6918d191a1a1f6c3cd84eb0a66221c3f18ee88ff3145c44b405d80ca01746fb4403833e070c189831d0802500c26f84e10582100a02ec05d033e071c775405d833e070c40288030c660f8402e83850c52))))) (q (q (q (ReplayFast.packedGroup 6 0x40ba522ca7f1c4215cc7268a45121e47bcc1a88010b6a38cc6f589a913ae3674a5a4e49892226a254dc32b2969298653091dc94ff57745188a9b05da29fa71ec32b258138ee2bd8e3c9c6b28c4717c9cb091626c26cec32906560c944bd89d72d02263a57ec145140d2b864e5849313452a161c38385150a3d541ec8ac387c23d0255dc7e928652a161c3838522ae2ab48c24a6987120e14394872330b928c672485fd1c9e5c9c7278e2f1c6a393c71d8a3115862b1c7108595157656444b088d71b3928c671d8e351c9e38842ca89b10b42120c2df890f23de28c44db959113ad28c62f385f90f1a2bf457094a3291a28c453482ed2b8e2a1272bd849121d3956ac394f09ca70d249264e51890616fa727d8d11c69282e505814515f9380e0878e029c9b0dbca6b4e498046006400f85b52b3e0dbcc0997b09c8f1a140454e3b8af215dc5634e35933a38ec4eb833f1c6938fe19f83789c7b16ec921950c9c770a1cb78833d1c7305144bd4e37867238d614396f09c6716649054e3186c60cec14283789c5f16647104e2b9352120c4d84e298c7a2592712c485084250f2710c8012dd1387e36194a49c3b1cd42554e1b8b025f3a70cc3490d8a205270bc34928bd2bb62cb8aec9c2b5dc447a84ce9c1f119c39984609c1b1e649b44e09890a5282703c6c52b79380e1c2838b0b2a62826ffc34b02b137f619c94829bf7165cb954df98efa37d61a282c09be70e141c587891be3164c2794deb8ffe166c9054de5a2de10ec7df4ddd93e6283c2fa85e700220e1400f80cb0db2278ca5186ab12c246047e688d7086e17026ecc2951baf0d7416d44b1828a2b1c2fa85e700220e1400f80cb0db228d405495b51f663f3443584350961375634087409ba756d46e8d2430b8136762de85a1156d2b9607f8aba94e31a0c3f74a61828a03fc5724a5f86b6449a28fc51f241527f6572814513f9147e1c28eb1009e0c4c18e80230022147c26084c91c8a0afc08c4a5586aa567228fcee3009e0c4c18e8a5f1b3a013c189831d057e374428f85331ba6295228fc80114e229a42f785f90f9e147c5304dd1809e0aac7354d9d809e39ac6ce85411ba2374c1558a549ba70e1c76283850032004404583ec9ba3013c189831d057d36760278313063a297e6ce82bf14bd36760278e6b0046004415182af023239126cbc38907163bec2b84cbd8e5a0332583c3692d51254e07f98d284e7365c4a9827295db0e241c294d292eb16343ff897484e709cc6ce82730b1a3fa2567c58d117b16b42e8427384e62b2429089d7117a25ea564c58f1185231613b923a84e72b24462852104e617d42f786ff159e2b1c56b8b07090a4aca567c8bd02ce25ea564c5211ba523162908273197a179c2fa86d3070a162c1c48461018227bc4bd88c513ad09ce2fa85ef0dfe179c13986d1093a2abc5558ab50dbe3bdc576427395da17d42f786ff159212745578aab04e62ad2564cac9156e2b3c6e88ad6959317d42f786ff1592374e57a88bd02ce281a564c273160e2b246e8c6a11de136763ff8aec9b3305144eb4d978a42268a4f7cab3028a27ba560cd9715821aac5164d978d421a8c50f4d958b56149a6b1d13b21b207fc7d24d6186be4bda6afc58d0b5617426aec1fb31e135160ff8d4495b713041cd452195b614826aac1f91f85351621d8a1e9a834f642664d3d8b6215c2698c77b070a0e2cc024d0db14a4a72290c385070e148267dc9cb13ae1a8c4c04aed87120e2c5764cf98d0609f439c4cd18cc6278a666c0ff07120e14b6e81490666027c9228a349983122c4fb4cbd8b1653f265dc68b249105160a287a11117222c1c38389071632ec53e85c70b960f5c762857099773b8c1c38389070a0e2cc798aed8b9a24d62e4857091170e1c1c2888b08fe63cc1c285c70b963ac490548b391664e623d0c145070e2bb43d083e507ae2b6c7a847a195da24d43d089c2955b0f9c7a547a1870a1704487886b23de1e84ac7954b013e2ab2576c935070a45bc1c3838522c205141ea838507be2b447a44ae986820624b43920e924b2494b664ae7852a0d04a434adb87aa2b4249ac93513852b36c5d95b4926b2b3423f838515b61704487886b23de24d256dc14507aa1292568c0190022022a258c90f0b8105d625895ec82e705cc0ba8862959b11fc4e18acb9562170255fc16d157b0ce4bb44a8d84da4a6252cc587087a552a0a2c145138622f645e8a5914fb173c2e385cb1da6482a52cc8bd14b217348d44a599dc625d62d7920a92a70e1c1c284a30d0a104a4a2c11309e1247e19c8611852a51920a2c8bd0b8218440a28945070a243c43591ef123e24d6b66958f23ee552c07b809f0eb21a6cba889b68c232514308890f0f4321ac8f7958f0876552a308c8bd0b81051645e85c112ea25144d1858706f60e14486890f11ee21ac8f7891f2d9a563c8fb954b157603dc01c809f028a1d64308869b14fa24d445b8ac30a6622d43ad8abd14b203e42cf8ab70f42545450f4945928a22f444589a30b0e0e145468abf14fa243c4a989c2957f2afc4db495392a616fa55fca8d128a22f444589a30b0e270c4a985bf156362fc4874a8d917a161c2ce8a8d0b7e243c43595a9070a167445e8587151a16fc48789a3128a29f44db4a8d917a222c4e14953870e0e2c2cf85a10b462b344a98ad894fb) (q (ReplayFast.packedGroup 6 0x31e06381c30396067a0e1c0650a4207141c38e231d8a3bdc4a58e80818f158c3ff85f50bce031c3698ef115b228d20cfc31306320de2063c1c300ca15a440083870716127c3978681018e056c293819e838711fc0328521009e1ffc4008a1b15662ad40e187350e5e39ac77881fb1d29070e0b489c30b463e8c55740658ad2158c2f781c300ca10346a295210a3d019651181c30ffe17d42f38387070a281c369849f15a2059403289ee940f2b5c511842f03860e1c1c28cfb1cda10bc02781c5070a281c7538e831cc63a8c38681fb145a127c50d4a07809e07141c38cbb1b2e3af4732870d0c5e281a65dc60d009e3b9c7338e8b0e224e740fd8cba9b2f183402781c5003218cc6cb8e611d1e00ec38692849b2f183438c8a07250a013c01780391bb65f947134cfb809e07141c383851d1a3aec7768e691d4a3b9438a8639007618541ec928495af070c3ff8387070a2b5c67d8d971d763a947728d9d87b2268a6cbc5f50bce1ccc3694cfb8386288c2b187ff0bea179c24f86d315b305947244ad78386288c3ff8ad7093e33ea56bcad1070a0e1c03289a29447288c00c801f15ae2b640e18ad7038a17d43ff85e70db21ce46a2c31306321cd41bc4ad984fe0382063c011003e031a56bc5f50ffe179c36c8a351de1288e2ec8e230ad2070c23f85630ffe20040b489c31a8a2b6456b8a230b4615e42dc890f23de632c3ac851e9a8b0714668c4731ded2bf61c2856307122bf20e1c563070a0e240e18afd88c22bd60b2975495cb15e419a8ab7908220320e1c1c5070e1ffc0b489c30bea179c0088385003e1b640638aa51d763bb47528ecb1c0a11ac0e14aa58022007c063804f0ffe0e145138aa521e23a6c6a28e00943f07fc50f4aa5890626a2513cad7156e1aac5114975863e37722fec3dd07d23cfa0e2c1c51386059c2fe47a18b8e37aa28fc51f1b2d17f60e28145938625ec0a2897513ad12c62e3920a838b071425886dd154a2b942fe40238046004400f834b0b365a04b73830902325d222fec9a9144e2672258c7a1038a17f40b28aed2f3a12c2576c33b2ed12b960e28e2a95930a1cb4d4ac1823205623afc75f05792a165688a84954b17f451889dc951f168456c4a6986722182530c1fb1f39289e2bb989a94330d6495649f39ba254323d0c5fd146217d42f78708838b1e8421785fd14621c2c2fa85ef070e0e1450c8a6913e645bc8c691af1cde18cc3038a0721e24a140178f5b038a1c24890822f31dd27ce50c87a102ca17f439294a514621b744eb89dd0af227cc9564a198bfa39544f64a0b9e92282c7a84a078c0e00ec94247a18bfa0e241c2847f15da1e84c2e89ed9c72275a3d0c47f0bfa2bb434d86c70f4225ec0b28a0713ae15e44f6880c940f17f43d0897b02ca28c44ab91ed13ba1b742d1882313e70d544ce49ed86560cd450c47a18bfa11fc57685b70f42275a2fec9f313865b4c71a85fc9187230c3f187df23a5230e8ed87e123a117f656088c30bfa5b4c40086dd0b6a27cc4e189ed1c6637ac51a84a9236527b62e0890f23de21ac71089ed0b22165c5038a0f14c22a92503cafd028a33424f6ce210962164c4f649f3ada639c46ce49ed8b82243c43589ed140e27ccada8ae523b9281e4f18a2701fe47724f9ca0713e62b1a4f6c9ed143256d45474ac784de1c82560d6d30bfa27dc7104a0b87b23da24fbc5f50bce27dc36a48c3918605942fe96d31b3a17d42f38a0b1582530473986d495832b04b6989c313ce36742fe81651186282c19f83630bea179cb9294330daa5b442a38517095242d409c906a95835b4c6ce85fd02ca230c505869b067e4adc4e19755070a1704487886b1582287c2548de4958327ccada89a893e7281c35289f29417179c2fc8e711386279c3c689fd141633ec2fa85e70da6475c3b189d6946b2b0457a8a350d4a2b1a461cac92da620046ce8df1118539ce6ce85cf1401230e0b285fd2da617d42f386d32eaa39cc25889c30b12230a739c389070a639a724c01107120e1400f80c308cd2b262da96d28bfb39cc2fe96d31592200472445fd8bfa17d42f782750e0517f6b698e73198217f42fa85ef0bce5c9c36887032da616d41a388010716537490d4e7392f6367453e96d30bea17bc3818d99003e0044062816d03ce0db42fa85e7067609dc1148e3f0da13666ac38d989ce3172c71047218e4217020cfc5ef0bf21f3c1c289dd135226f44e8879d033d37760278224896312c46ee4e6f870e0e148b7918d07b246ba6f8c389070a0e2c26a84d31be139b61ea8ad100cb0194c804e5da9de56d2727c33303fa05326cece4f04e6270c6ce8e5d2da6279c71085e70bf2165c2c8878d3182472272ec14513ae36742cb8e212da5396e19994a89b3b09cc2548d9c9c9f17d42f78e4f0dfd3966027831f062609dc1124e4f84e620046ce8e49895216d47194d9d84e6270c71791a89ac3122c2e04cc187120e142cc80c108c1291613b8d60940317d42f38389070a5d54230846313ef165c36949e7946216d41b78e210ae62914aee887929ae1e644f398010b2e272c72489bd0b3e16ec48688f713ee04944ca49f7ab6e26da4f3ca3106de38842b98a452bba16d495c94d700460064c0988790f3205940b180cf1b321b745038a0113ce33042cf81250b762434b7e89f6948b29144ce4a7f827a) (ReplayFast.packedGroup 6 0x3bec72287e72131174e7758ee30a3e4e047628633009e39ac30483971d2a1ffc2fa87a1269a3ac401d83d9030a21f494192871252174c975866112a21304217870b26f63bc23d0ceeb1dc6147c9c08ec50c660e5c74a804f06260c7477d82bf0fc6179c68a83dd1da517d60088eeb1dc6147c9c08ec50c66013c73583971d2a0c4c18e87db0fce179c88182bf1da63ac438e83dd0086344c52987412b4e4b4a28fceeb1dc6013c735839706260c641bc831d1dfa384c28f87ef269a3ac42fa87a105be1eb48818ec50caa442a3d6c04f1cd60a8c1548e45007e138c99347a1a69a3ac40278e6b1d2a0c7c40183130ffe1eb4722803f09c61e8415187950232187c0758ef1044a397c0fd82cf05e631ca3d0c04f0f4239aa3d6c04f1cd60aa43d0d1030bf349b476245f5809e0e5c0ec451f809e0e5c0ec80111dd63bf43188e1306260c641cb83791d2a200c9368ec50bce3b4c28f871d07ba333c6cd8d6904d21d0439f8c8d0d8254ca2f3c04f1cd618242f392831252197cab887191d6254b477845e7809e39ac96a93ab1c89147e0088eeb009e3a54189831906f2200c18e8ed30e3a0f746cd8d690e821cfc0d68cf12b060afa221c04f1006200465a932109b25af21cbcee30886075477581c91d020e5c0278e6b06320c749d58e4525aa21d43838f791cbe4b8400680431d620f6476293810a2a0b7409a444383aa3bac0e48e81072e013c7358313063a0054004806f00d63b1472f83d9122e3ac4771888326d64a0c15f92d51c8a138408c4397872e110c0ea8eea88873b8c31a804f1cd6182440183130ffe200418e84431c8a0af496a887525061c1c4948f79211a527c72f8efb0fb6384c28b932f096317843e744438ad20c6401f93ab25c25a7a1cbc1c91d010e1e0278e6b0c12200c40093811d8a019cabb8ef70c960e5c3ed81a92ade0b24bf78e5e86f712cc29884ea84e7056427684ef0092189422683ac829303fc0a4423f802208a4112809124e5053e19b80a9029d071618d83110579070e0fc8894800303640008964828b1e74a494011838a0e1c00889c304e605142c7888b14fa070c55585c7047e482a0e1c01113860514139858f0f4209cc29e85430bce17e43c684b10ad2147a0a2c0110289008e34087f2802300444ce82f90022267401181c30bea2c020e1c9e713b9008e4f685b7038a0dec1aa89d112e625ec01189d70af20cac4f795a1224e5674133890f0f3218dc8f79685101a0bb43ac87430d361c44345860b05e6272c48e898f1292380cae886830f5a070c39d87f309ee127c2a2402393da25ec0e28deb0046272c221826d04de261c4c0894d2f8a17044ca890d23da51242d989bc8887272c3ff83550b46110c2e0890d123247b4424948505da62644c3899505e6260447d898e88872534570898108860c9c4db85752581008e1a596710045253623f96e7198225324f7c3550b4615e471e49ed8b6e004493349e38dde449a4d8d2432b4126a63df94ce910f16b441344438a8234c21c2c369105900460e2801113462772008c1691386278c4d48577110e0e144e58011038a168c2df890d23da236ca4289870886033c4d886df28c5278e00881651b3225ea4d1c5b52571221e1c281691c5e270a2fac1c5019917be2d194848bb30d6c86a4521a0025ffc8a9438b86be09dc9194389a8ba0a921c2c011033f0a1492b4117850e2182008c16512f605a44e181170af60044487886b2a1a263c4c0833302965b7407b8df3136d00460b489c3002211fc2e0411782ca27b2065c2fb28dd01963b198ca803f0a9400cd2ab25790046008806502d2270c1c4838515ea118423192cf019615cc2cc85970d3628c400f89fd0b7a243c43591ef00323334507401180ca00440b28a0081970e241c2846113ee118a063c3332db9007e2d18a8e80332034aa5833513c5004600c89a302d2270c51880652e2600441c48385003e030c23084630b221a6c4ee89d712f626c44db85a32a96121c92092bc8033019400c8e330b3a0e241c2985d0d365c4c0b489c313022b944eb406582d2270c063988d070a032c08b9167070e461c03280c7071607340cf438b8196045c1c29167071643c430a81c523620e1c8c38065223e019c29081d5228208d49aa888325064a047dd93472022097c5204521870a032c08b9167070e461c063819e8717032c08b8387230e0e148b38065018e074c0cfcf5707b6268a08bc0650bea179caae978d0db101962fa85e7022e019436a41178196031c1c38385230e459c6ce91aa8197031c0e2869b01961cdc542811681971a6c0e280cb0e7a5e3451a40cb8d360a1c51a81d1019643c208bca1b15521a9455740cb80220e1400f94a52366032c6f28a1f1f7d031e2fa85e7022e1b540638169138607140cf833f2976157495c923f0715067e2fa85e70daa067a1c5c9a913ba26044e589870b461a94a30419f946a46ca08bc68500cb0a1c03240c782d238ac4e14065838a1cfa00cc5f50bce1ffc03280c70db23b5c0b489c300322a94063cafd00331ffc00c85f50bce1b4c2b18ad902d212a400cc019003e067c07080650a42268c0e280c700ca1ffc2fa85e7110e1b6408b41c39352275c3558980833f0e1c0e280650a42067c5558e2319a23b120cfc1c5018e01943ff85f50bce221c36c85d91c463bdc7788473144d))) (q (ReplayFast.packedGroup 6 0x37ae342952a9bbb1ffc1a5921c945f28bc50a87651465376e3588ddb105a15742b3924d06221a626edc30d062e49342b0869889cb26542724ae58f8e2b926e8c48528c5367632393c89753366c5d4848b1741366e2498487178d36660d6929c9b2f5aac5988b3b0d422cfa6b4c5ff151e190c2094d4584c25cfc4e84d31802600240624d15852a5262689c6cf2bbd33ee1a98269242133c633881dc99a304f409d9032999f186492a411b823620aa666c59f1509332e25d81290a51330600d8015144d32ee3e387c10bfd32d6b52800d25c13236195947b06e504361a5859b021a53a25d1c5a30aea2104a464b01a7b2133a57ec69b2ea52bd643591ef23f51e5e07b98e889d713bc3cb84ea95cb16c44134ae190d647bcb66920310152b661a2881695af16b42c6882b023620b2568c58102063852107c20f043a0c82167c2cf0596443255bd09d059a425a55ac8170aba20ac90e898e892b0f7424a88df27fd2ace01783e500b25472557c08f2aae5012555c3492a7e5f0c92686b90bfd046e325924d0d1a046a554c7b92b492a9603a9276951f1a3432685fe8047150c0114a858aea16f253ec6830e7d294e8e582cd2255291e257859f09fd2906023821b0572536a51dd3b9271528d63ea8fe70f9d28c602496010762189440d4a2d8d1e0254216401180225e82513c01130bd288e0089606943f0044c314a1b802259aa507c0112e1d281e008962694030044c1549fd802259323b7c0110edd27de008973293db00447fa49e78022572a4eec0112bcd1dfe008877e93af0044ae449d1802258ca4e5c0112c49270e0088ba2937b0044b1c49b7802256124cec0112cf9265600895e4931f004496b4987802254ca4c0c0112b0525ee008949492e70044add4965802257024a8c0112a152536008951092930044a7c46b380221aca48ec01129ed245e00892649193004498a489580224c1240cc0111031046e008811a8bff00442ff402580220092448c6890e6a075a445d2750bd610b2444d27f00124b1a440c5b10f6e209a3d6c3dd268206923d0c6310c0a4fb23afca4705f228ea2fcc4e121a517d62bc85a32b3a16f417d98688ad315e42d18ab68a3f01149ef44e98afe5272271c0430755110e6378c1d015234621f6cf9725fa24821cbc24100be0e621c3c71931d9072e32782590e11064e0c98891199504ce32287ce80af010c970402d870e37dc09981cb072e3bac02b802d1d8a4ef4221402d809e39ac304802d07c24cdc4948ee32506138a02bc04f1cd60e5c77586090266072c02b83871bee3bf431883ed24da3b141f09337027604f44938e5f1c8a4b9407593e52a690fb61cb804f070e07721cbcee302660e5c77e87e90ba50e5e008804f1cd60e1c6fb802d100a0c742b683970fd63bec9cc88750e0e4e2c7408179206d0e5e00887a10266072c1c3804f100a200c189831d0ebe0afc68a8cfd14ca0b341678e811cbe192488585ff1d8a186c1f641cb8fb6072c2e98efd0fbe3bec3af8ee283971f6c027880306261ffc400831d1dd61f8c7098ee31df61f44b9085e10f5904ce09985f9002204cc0bc8387009e39ac402831f10060c4c18e83971dd619242ff86190c36185cc3981cb1df60fb47788e95044a0aac0fd8c68872f0e1c6fb83970885138e2fa8184872f18cc0278e6b0c120e1c6fb83e1026600b416c8e13266e04f449489271dc6391494192e527320614a9a8efb054613dc271854502ce0012099c2c9009e39ac1c38df7005a0c64400831d1d020b7416d93bd1d8a4dd4441928327323bec77185f50a2e0614a0e86091dd5015e0278e6b070e37dc016831910020c7402b82c9072e13a474082db026601e4762937511064a0c9cc8efb1dc650742fa975d1dd513a62b4831900e658fa1cbc319063a0b7403b82de80af0e1c6fb805700ee110a02bc3971dfa13a476280571dc513a61cb8efd1d022014400864109d22224a1b9219045e397c0388e2304824f1c77b44e99d0219041cb8efd009e39ac1c38df7005a200c40092871dc613a477d939910ea1c1ca1b92191cbe01c428b8e230fb209043258ef689d31ffc40087e72e424dac2e984c11d62220477543979d02014c0278e6b070e37dc016880510024c4c4418889250623249cc8efb09d201c403c8e231d8a0e5c4a593f31dee3b4c0ee87292a7113a61c38df7088704ec72f439787da4dac7714387863e15a418c831d0ada0e5c74a838700d201b4037806b1c46096c7408ec51cbe0b6c11982cb08863bf429784fb19710e1e18c831d1dc60e1c3d0851f09d21fa40e682dc89d33b8c1c387a10a3e0734401831910020c7416e82db0c8a13a23afc04f10060c4c3ff831d0ebd1e860278e6b10061ffc15182ab1df61facbb3451f870e3b8c027831310061ffc18e851f0f421d7e30c875f2ecd1e862e98efd009e0c4c18e8efb057e073474085e78fbe0b3467e45d390062004b5e451f870e3b8c0278313063a1fac15f80110fd23bf4402831d0ada073481b95291d010e1e0088ee3009e39ac1cb8e9510060c4c400831d1dd6147c9c08ec50c6617d42e987a10fb61f9c2f39103057e3b4c758871d07ba0e1c0218d1314a63a04b7287410fb25fc496947a19dc6147c2fa85d3009e200c18987ff10020c743e887a10bc247e43d6d32f09c60af22fac04f1cd61ffc15182ab0552) (q (ReplayFast.packedGroup 6 0x14f47024e73875a0ebc228c451088a13442b84e1b801a002409a4885910a5432107c04f041d05262c08148829f16140a741458b460512081c1031c352ab61f18aac830f184c0c34a49868a2922530c58914c1380e2c98e02999716cc6654cc1801a3302738c35d25390dee2c4837a834b0f740d247858b2e1e12737c61923f926f618b89bc945b113c5164975862625d2736c6bb2bc539ae1fc93e68607013c73541a182e206820cec303033938d6aff969c93cf0d944f34e33b08a60ea6f9c215311d37c630b97e29bd7185c8a54a99869259ca4dec31f13792a5e2d88cbb10552a4e2d88a15867e0d8c08dc11b25710e2e1b194d686bf079cbf3423792fa17dc2f8817902f605f4133835f07160cecc428a93142a1b141cc8701130a05841338237204608cc8984a1582ca2852549c17b02fa20041b18320942b274c133817b02ee0cec111809f310a1a6cb34897687170d7c4cc8a1502f2003c00b817704ce0e2c04581d6942b261413689c687331ffcbef438b84ce37aa1afc39912fa003c0bd802102ee00741338df1028e28541af8aa12a92243c1c5887312c6552c8fb869b0eb2089c8f480c5149e044cbda977715262a742c88e152dfe2a644ad8a968717161c0bd81772b1e515404f920d149d0d7e0bc838b06be38d440097bc942b1ffc1af8a149be338cc4be85f70be205e46f8838b06be200437f81651c6937c61cc897d0bee17a40bd817704ce27a41a39885044603043688267001e005cc258df101150e661cc897c942b05dc50a439986e205dc1cc81471cda28561a48df3142939b61cc814706e239a6514816c873308bc2fb85f10bd205e40bd85fb02fa05dc1338e3312ee0d1cc42822301821b44385836b04ba096c4e18723005a39ac7758e8107aa18240ad839900c6397a719ce3312ed2ace1b683208f2f05dc1a1879712ed02be01980af25c529260be81772959290e30a8ab2947f290c51f86df1491399e1a885a1258539561a48df286bf0d7c72a4e61865263aa71cd671069605b2719c36b1bb937de0be8177275d2c0e2c685d095f30d14aed4af386aa0d4c5244ad3897e50fa50ac00f003a099c5698a151c7a0312569c17b02ee099c5698a150692088a569c17b02ee0cfc111833c956f1ffc71c4a8b8af23232543c17906760dd4740921c950305f40bb8341057929961a08df694670d9c0bc817d2d4d14861b885209453003c0108a29146614c408a8a6513ca14e42988a6b0bd217ec3c6908894cb28a451985310a722b4a519ca2912ee28cc5438ab714ca2a2c17c8a80951705e40be81771c4e0c34b6482dd0f962a2c730879695a717a400780210bf605dc08a964a958b0d9cb804a65950e28cc51489770bd2003c01085fb14c92ade5438a33145225dc2f4800f004217ec5328a8714f625da543caf9146728a44bb8e151bee0c341a08ab714662a1c1948e6124222b142d595a315e6535c5698b02956f25dc5148e151bee0c341a08e1502ee535c71989d895170d441aa813115152a1e1aa835116062adc5434a658f1e044c8f98a648f2f161c19483730f2e436a732c22b0e66088a53dc3411c4d28a653d8a289cc757ac128921e8f5b11b43d64a6594ca2794b2b4e2b8fce0b0a53dca7b1cc616b4a538017004238ac09a921e9cc729ec1b785fb1c2a20042f485f102fa288c2d694a712ee274c2c38371142a271c4c8897d0d460d446464aff895e2b4257cc2f915f12bae3cc8d9894f729ec70a8df7068227647318aeb1466169c1768a8715fe1e641aa8a2b1042099c8f14e6393b229ec70a8df7068225dc0bb8e339cc2161cc35987d0f2f1d6445687970585389e0be817711d30afc47482bc94f717c42fd87cf14f62bfe0bc8e3305c129ee4bb8aff14f62a061768a8094f705dc1778a8714f61e74a618e271cc3099c5154aff95160bbc57f4e018b5a568a6ffc5ad29892b8e92098a895bf15e4b424ab786ce05e40be8131277529ce2cb97ac94c316ac29885d094b715e42de4a4d8b46208a517c4a10e8127e6400836f243927964f289f914b528ae515833d133128ae7178a2985f22732510c59b1bfd28564cc897d04de271a290ce01149a0bcc53942cf859e2ada19ec361067908de36e8521046e08d47fe437989a2116a19ec33d06260de219ec17b02fa0cf419f8320867b48745308a2f067a28aa4efc8230e1e16fa19eca33067a277c2c38339142a3854514976b121e477c5104a2faa560ce451985e90bf61a0c3c78a2f0672285419e89df02ee595c88480f731f1298690e833d1cc22b7c0bb8ae314c23ea4571c17703fe07f486f4adf801e00740614a6b94ca2be4535876715c5299656f8a5b0ec62992730ce6124392b7e3b2876915bd398619e833912ee274c4c585872eca552a72ac17b02fa0cec1904e49939a274c3b2898a9c7b1b3c1a498849c730d8419f921c8f431e8497d934a9c6b0cec007817b02ee00741429569310927e607e89f89c6705e400b802102fa5c2c09a4e2f82f2003c00b81772e3254aa6ebc17902fa375a569d1e715a5384e709898a9c57005c00e959f01c1389e2d394c32926099caa489689c43162429f85d093cb03fc08089e49c2b262c0b48e1385e62662703c49d0ba1381625185d09c071decb7f4e0185d20bb45274df7801e00840be8177057e0af43c181149be709e47034df184fa) (ReplayFast.packedGroup 6 0x299c0498a8295032a04543c16712f12a062d78a7b150226d429e93cc9503161c1be8383149703fc52596de94f705a44cd4a6b91ea5b724e4c4a3139123761bf8381135e266c4e48a6b2ebe1b7c46e4a6f8b16381a535c9af134e12144e44a658d42552a52cc6a114b1293e2d99466947f0ce49844247835a0d94c0d824704c928de0a897fd023128cea8c940694571d648f78ade94531e3c0b14a1f85f22fca50acbbd09062f2a049d5e9021e0a541a19641057a013caed8093141e24748764a0f852a5904a3e802493fb588421649f983ce0c3c14d82251cf2011c01249f793ee45fc1ed919a93ef0f9c1f0916093db16540be84f293d30a546fa49e7ab2a59ea4f2c28303124c824efc3652995277619b925e93b31644b2b91f701ee2584b59941893af1a0424f841c93a7523427489610aaa235c54249d185d20bb468449cd808a5ee408a49c784ea3cca4dfc671031247a46f5944f03d61dc40bb49b78af2514c15240638076018a4d9c35d04f64caca6781ad06361e64b9c825c935b59240a649a58dde4ab208dc363067e165c08d499fa2560b4485f499d9162235c45591ed06aa168c2bc89df151526664cc80fd020230e24cccc1901fe34424cac23300be068a43dc2af10f606124c8c61f0d1e05da007c00f13d9263e0078e8c8fdb003c3f6411b801e046a4c5c00f142926160078a9292fb003c54b44e5801e13924bdc00f151d25de0078cba92e7003c6b44965801e2aaa4a8c00f15ad08fe007823e8023003c00843cd801e0f324a6c00f143d2526007989c928b003c5074939801e57f2491c00f13f91dbe007876e923b003c4fb4917801e279a40cc00f13b91dfe007877e8f27003c4eb478f801e27423afc00f136d1c06007899c8da7003c4ca46d1801e263a359c00f12f517fe00789728bf7003c4b245f7801e25422f8c00f129917a60078948867b003c3594237801e24720bec00f122d05ee007892282f3003c40c4177801e17fa012c00f0049018eabf861521e500860319376802f1a6cb31400f801e005c92b8a2a801f0084007816c8043005c717801714560d1c11b85f102f217ec4fc8e95221e26b41b3815d0fa2427c8aa82d11321003e0b3801702ee05ec515800f0692088c71e9760803b16ac930400f9c2a008400b8a2b001e05ec0bb801d23d2483c36381670189008600b817902ee075c0be8017145617c42f4817902f605dc0ec86890822102c010833d241e27a2010c17d0be217a400b817902ee076434483d5145617dc0bd870100425d8436890ea804317a42fd878f002e28ac0fa800f004210bc06089450da51c0600b8a2b150205445148169133105f600b8a2b0bee17a40bd802102fa05dc70a946923d22a049078783276d08de00b8a2b03ea08da369c5e90bf61e3c0078021022605dc4f28a6b207e54c482b433d802e05ec0bb93a7067914861a2879286ef1a8c2458579127106a605494d52b69005e4e68017133e269400b81a913b2099c4f789be82ab16ac29c95a2802f055400b827f133106a60aa959f002f27344e980171332262c4bb401786ee06a40aa89cd04ce148413a836b0bee17a4007817b002e0074369875f30fa1c0457b8a372e9a28023afc579115a47bcbfc89c70d4625f2380d87d05e629ba290c37702aa0dac4e6800f02f6005c00e8801140226b42908a330bd217dc369897d138e1a8c55b4377b1a206a21bad813243d06a64df89cd0352059c5148998835309ec0aac155050206a44c882ed133106a60d4837713f20dd20d4c1a914ca05b21bac5f70be22614380815506ea0ddc6eb8a8702b648744d98ef7048228fa0d4c16502aa0d9c4d685f70be226141a38a4f0e0205e40be8e811dee06a43af815b05b51d7e4d982410ebd06a601683d5060605e474082c902fa1f6c34382db02b63bac4d9860900be06a2527c80106d248724f4c99f02ce2a8454e8a4f2eee27a2532ca6502aa27340b4899f02ce27a45508a9d14f65ddc5274a6582aa38540b38a64930b05541428985133126b61a3921c930b26140aa89ad068e27e24d6c155050a2734734498593b205541428999139a099c4e98985253222ac8f6945713592bce2c48e049367388c90e415582aa26964e689d282ab05544d2899912ef05944bb49a582aa262e0a3800f004226641ba83771c4e4874089898b01fa39120aac15513091e5e36e947082ab27341338353134a274c2bc8c8d0d3626941b88289139a60bc13381550f2d26964e689bf133f059c51447978af216dc4be8985135a0d4c2d08c8d0f2e4b0c35589b3281a267c4d24155b05e003c00e80c302aa27e45798373115647b44c289ad28ae276255bc5e90bf61e3c72491d68f2f0cac1b988ad23de05f40bb857f291a436c4c587590f2e0afa524c4b30a6214a24e6c9cd06ea26641b382ed132127364e68ab7133127366ee8179001e05f40bb83711c2637dc5248345057e1e2496889cd05b60bbc4c84e9186d60e624cfd647133d27b619f89ec9037165c40d4e8f8e7e1a343a04e8d81be037401289f72ff53a2e341827d1d13077c02081d89d0f18143f1983e9d0b193c12c93849d070a6ca5e4e7f8be61b52185c1e5061539f62f083ac9cf70f7cab147ed8b261decb7986bd0d62205c3f6830f0cd24c5c2ff44d98fe213643fb4e7984f2486a73bc5cf231939d61a5989e9c0b)))) (q (q (ReplayFast.packedGroup 6 0x2f3c2d18a85121a243c8f6886b2b6a576c59b81e716a217bc5ee828514d110f60b48bda87070a14430438197b6160c5e185a114ee39421bec65113350b3e164893d059d0046008837d028e148a1bfc5a130b10df61be89d5138200442bd838307021fec0a089af05c50df600889c10af605041c18381136a0dfc1be898b0b3a0b8a1bfc9cf136a00444e0857b028210f41c1837f07020b8c4f88ee11d860fbc2a6838b0a89273e4d789c0936b26d44ed49bb8c4a0ea21bec59306fa5e6475784df1dc126d64e085a3002215ec1c183810ffa050417146778cee1d024d0c6bd2c11266e93083d300ea487a4c9c76f0fde19d4bbd817692ff0a74aa047578ffe5cacacb83450efa157c2ae86bd0d622ad436883150eae209c37a85e892f35bcc29a87ed0d7a1ac44a3c7bb0f6205da46cc1ed12391cee3fc93848bbb1bc46ed45dbabd612cc2da89ff243d17562d985f702c511f618f81eb03d250fa05ec0b7017a009222ec3c5149d00460088979139e270422e816508f9132e2ca84b3140911f623e899b0af20e0c1be85a30b7a243c47884cb0eb2289407b82ed11b225fc4c9447d933615e41c183810ffa168c17182ff0b7a243c8f7880b060e56742ee85db0baa0bcc87282ed128e1daa22ec011137625e40b2845d15460bcc53682f905da2bec4ec8a8888bb273c4e085a312f2117407b899b144a26d450488d888bb266c39d89791442166c3ff89c1139e11f42d9845d096615c451694a488bb58841aa8a210b361ffc2d187fd06fa0e0c1c08a510b7a0b8c487891911e2212422e8e750eb2132c4d08adc88bb0df41bf845d089e3a742878e9688fb273c4e089790b461ff41be838306fe0e04518847d0a5a0b8c74e8e971c5a145409c8e4a9463380c533473b92f2273c4e08a311336387c53383551442166c3ff85a30ffa10f41be838306fe0e0423e852d05c6449c74e8e9705fe1b742a6850f25820fd41fd8a2d04ce1cea528c575136928c62d194e31c3e11f429689f0944b0df41c185751a822a12504c4b30b2a28243c49753021e57a48ff84f294231bd45724a0d885225dc2d884b306de17dcaf5816313ff600c2978533285d273e4bc89ff139d28262cd84b30f12043c502c53309dd273e4e7816505f2266a4d7c5a1135d280e1b787cb2d2127fe00889db1c9a26ea4fdc4bb02520414a0f49eb8ffe12cc3bd92bb0a6a5e9a291c43d02d913f6a1985170a46465223ec5750aee2ae2008c97908fa2704008816509fa266a4f0c57915c622d227ec11d024a13f42bc89b5024a27844fd82f314d913f627e89ea93f7024c4848a8893e30df41c183811d5e3ab417149eb94f20d9c1798a5d0b3e0e0c1bf85bd121a23dc706982089fb264c04988d8802311f44e0801106fe0e0c2cf84ff108624442de857913d613f41bf83830b3e13fc42189110b7a15e44f889fb02ca2a524fdc59f06fe0e0c27f884312d60594553944914ea024c52894e305ee2a7a4f8d72909f927ae4e0837f0706167c27f8843122216f42bc847d002226d44ea89e186960c2453349a1b1322892008c37f0706167c27f8843122223fc42484f713f626844f58a5b141a004450889ff06aa568450485770ef627c490a982513c2626450240118b3e0dfc1c184ff108624444d089eb14b628342de857713e2004453349a186fe0e0c2cf84ff108624444d085bc9317164c4c549a18aee15e44d049f58b6a046a4d0c9f1141a5c4c5028d6113e911f623e89c08a5b0d2c2cd8a311442013486683b10c4239d223ec47d0b4e130427b843d06fa0dfc2ba89a10a5a3a7474b854507fa2a3c6ef452d88fa26842ba85a7098213dc21e837f1406151475a852d151e37a2501c47d134215d42d3837f14062a3e2de837d07060dfc486890f11ee23c427f81370999280e5018eb50812378a501c3ef07e637a2296c06f316214b24d0c5750b4e1ff41c1838105c513f60b28aa288fb10f41c1837f070213f45018a110b3e2a4c6668799121a57ac46d88f70dba13fc08e921f019e11f44fa44fd951e268427e4a9387060dfcc109247199926862bf837d0706268426688f1121e33344e049a19342270621e89c09343167c542838306fe268227ec43d07060dfc1c08aef160a167c542890d11b623dc27f84fd023a1e6490f95eb019e1b7423e8ad4951f0df41c1837f151e167c2ba8a93099a2a144d0c90d11ee2682549c8f125dd2a3e21e972915e129ee13b8a68829f1d8c0a7443d887a29ea543c42902ed27fe5088a8f13fd2a0eb618688949316ac5244a818f1248524d0c13909fd26361e592770bc200241d648dd875a0dea26cc651267910f64c688dd087a268446c82f9139e1e0c26c49c987560ea400490fe91bb263429f88dc934f0ea4c228625102526365498a8692ff0d0ca4148dd85f2273a46cc2f3131910fe1b68950887b2a044e48a810946127423f8a7b06e20df41c089a711ba276c21f89d50656160c21e443f86fa163454c816712fe25e405486a50b0a10fc46c8873310d23764d785a911b92a065418a810b5e2c0c4ea4a8f86aa2a3a541ca7b0a7a2a4c5414a978ece2b42549c37d070626d4525c58114952a0e2a18a82951f0e0c1bf85a70f3a5c7ca3649d9852a5a4a21ec6a1087a52d244bc39d13b21d64b1198dd0d36225c9674a8394f60be40b38a0894cf0be417682f31412) (q (ReplayFast.packedGroup 6 0x2f745668bb50b5e0e045e788410a7e568a1c0c2f316d20dacad4886905da47b45bf8aeb29250ab621e82318ec213141c0823111322cdc15689ca93ab1b2c40c42ad97262f745e18a510aee561c5da40f181e20ab244cc231070222644e5d72917c522662628b93064e27543b0c38104625ca45f196e704620e040b28b930ec215d45e794e310830be45ef4761846205945c98b371786148c5a883270ec22ed47288483121a628c8f6826729261e64bc0874e8ec308c470f83808a470d54193945704d247921c0c23117c215e45e184c517260cac2918bdd14ce122cc2c8b370702497c5da834716a21a6c2efc0c104ea486a291cbe10af213145c98bc30a462ed4728890f23de5fe434d8adf0eb21d845a885df166e08c417989e716d1148e3b08b510bbe2cdc5f084c517260cac5e1852317c608c406086c7108211fc2438463174a0e7c1ce875f179e100c5ef48418bbe2cdc2628b9306a62f8419585792586099c11382f303122da23b0c5232b3e2f8a2efcbe1098a2e4c195857914d9148e0088be10af208c44dc8bc30a462cdc2628b93065629445ee876116a209e41af8bb51ca2120c486890f3136628c8f691ef0dca1ba4a498adf2ff21d0c30585df113209c23b0c35513c5148e2628b9313de13145c989f10a462d4419a8a6717ba13145c9826706aa1a0c3b0847f002f15e42b48017224d1d862bc989b0dba29543cc89df0e9f0bb45bf46f9908222d2291c579144913160b28230880751349208a84870309b41a992c2855b01dc09a423196361be41188be12b0e2ed41568be306de033454c94330b262f3c1c08bdd2b66243c435977116d25b3c4e5864b0ffe4e14aad84e72b2e0a54ba3438184622f8437c82ad17c62a642c98bcf019a50cc3259587176a1dcc58d8e190de22f0c11b8e5116d25edc48742ad8df208c45f09587176a1dcc1568bdd178656cc48691ed290a2d4452897d117250ab637c823117c2561c1a486c51c320ab45a881e706d609e472a8e790732189c02393190e9e17fc13042ad84622f8437c9587176a27fc1ad823117c21be470b8593179e1b14ac38bb50ee62c6c2df890d121e47b443588212ee22da4acb8bdf0f3e2dfc2918b93310e027cb3d42318df21dcc58d823117c603341568b5103ce567c5e18bdd23be122c48789dd10d61a6cac7809f14b62da41a0965113950ab61568b930df20e0420189ff1769100e1568b9306a62c6c19b877308062f7413692c088071be41568b93070211fc1188be3286603343b98b1b0d8e1bc45e18487174a100c456929904ce5e8a201c7fb028221ac8f787612d9a563c8fb841f013e228cb2384c5179d0e061a98b1b066e1dcc2df92c3121e099caa481892ed62da2156c23117c61be43b98b1b06760ab45a8959f04ee489c5e1840317b90ab61568bdd13b60e023b0c86b23de563c8fb954b013e1a6c231929f073e2f3c3688a0487030ab411786f905022c6c3b985bf121e21acac7809f13ba1a6c37c833b04622f8c06694332bde08a2156c6f9067608c45f182a7850a5bc2118cb1b066e1be43b9838117260a9cc5185bf0462099c4878b5110d647bc91396cd23ee0d041568b68854f2c6c3b08bb50ee628f4977423186aa2c6c19b87fb02821dccc51989b0b7e099c118890d121e227c43591ef2a920624b6691f7054e2da23cbc4830dde626a1c0cb1b066e1d845da985917ba1be43b9833b050a0e045a892271786243c72843818b6e1be458d83370ec22ed4c2c8bdd07021a6c142877306b61e5c23f873d14631b74893479786b61dcc95686ef17851d863b9876117ba1e5c5a88a3117262f0c528c48b0dbe626a518d7d10df11e5e5188bc28ec31d845c9879713e343945ef47978df21b1c5e18a3116a209e43b08b930ee64b2c5d2848731361b7434187388ec3067c37ccb1b166e1e5c5c9876117c61be45da8cfb13362d44acf8bdc8df31d845f1879717262cdc37c8be1302a0d14489c2f316d11d8659b877316361d843cb8b93166e2c6c199891313ab2f743338bc292271e5c5c98355166e1be45f08b1b06661dccb3886c3068a2da44ea91ed10461b74489847f0e7a099c9604913b146099c39c868305ea2f7a3cbcb370df22f843cb891313ea2f8a489c6f917c20cfc95b869b2e262f743b98bc306c25e6c4894797966e1dcc58d8761976a2944ada46f98df227c45ee46f98f2e2f8c06686dd16360ccc3b986f916a21d845c98a6d86a6297613492c08ec32c6c3b9876106ae2dfc52d8b690b7a270619c829531151d860f28b1b06661dcc4e08bdf0b7a00440f287fb06660504486890f111e227c43591ef2d9a563c8fb954b242603dc07280a501421d643ad87610d3e393c5b482431bfa06845bf49c18ee62c6caee8b7f0b7a1fec0a0890d121e227c43591ef05160a34b6691f716d203dc3ac833905811e5e5e18b1b0ee628c45a88a6717ba29745c98355138211fc2438ba513de1a1413389cf0f2e1cfa4e0c333314616fc487886b23de2702533c48b1f45297655e8b6914b72c6c3b995ae94a321ac9774a318ee628961ad89e2940b1d8c5ef49ff89062f0a4f8c6a3066a497c4edc48b17852756434977105ea2f3cc128bde939f161c43489571383393caa549b583ce09d468949af820e498a4cec99d30f9266e72b95b28b3b059c58d452386721ffca60975317b6) (ReplayFast.packedGroup 6 0x288c25c852708b210341f6884d01663ce47a890dd1ee102ce0598fb32aa23e72426d0f11eb655448b743ed80a6451479e8fa921be0fb489b420b8416215c426852a90af58a42b5852f109b5c84b1a40b3924200a44268857016506de2d98163062e08ac36686bb036e01f4043950524aa62920dbc1b72622629425c874b0a5d382e03a8ec71192583a48ac3031c163a047628eeb00664c2c97389149d77588406085990b6e00b42a685270ad63aec2558ec98506272a6fad6cb031208ac36386bb0e0a251c98886711be93b1eb2c9621018216641a38075124623242158eab04561b1c36686bb02ee0f0c761c02d1d8312ac75d4ebf9d7e5604b374ebf868e599c511866f0f0258f275ec07300d2004cb2f81dd0e0a19f43388e6d2c093aee230958908c93ae614196149d6f0be46df4eb58ec6133a759c10b068e01d41e188c92c1e3aac359822a9d5f41cc09c90ba9d5b33d451441938e0a064c8da4e33868e53ac7194eab809e5ad26c8c3152cc92b0e7aa8aad1586455a69dcd9105e234ea659c35b19653aa634387f49d4f04bc2fb88c9013938b605a8e2c88bb12cc22e98829583157c25d8ac08cf74a6c01f84188cdf19bc33d81769d3f079c1a38321009e088c12682da9c2716cc1b5827902c6384c7034e9d827241fa514c36b1451340617682f31a013a6e08089d29d3312cca8995ad0b660d1c9a88ccb025e05740ad85f711921fc405a809d284e52da505c88b0ae127de4fb8a0a9d2f079c0b09621018216642d983471d2a12ec07697bf1996392c29383210ca2013c0bb86cd04553a56b108cf502313a4e2b584bb253659b423086c709551e5660c927524fa17b42f087950fdd3a3672b822a9cd3588406085b3068e03b41908e57009e08aa1decc192faa0ef272bc6cd0d76251c29484b91cab1e543f847658eca17d2725d50f1cd91dbe259876f128e0e94c6c4e49825e056c2fb88c9212539162d98ccb0a524a6cb364da18dc2368271ec59509660d1c03a80e1013215c4401804f005a4c7c29983c30d664f12717d87f05e63462716c0bb0bed389e1aa987d06e60c9470acd2714a234ba703c1e7068e28dc90d822302b2083c2af8e070f7e601a703c52f1c0e14a267ac1e704ea33d2709c4bb0b66332c2978e078a763816936942f246537fe6f4852e9bef00fc5104df5879206dc32b43bd877a04626f5c29b05b537a63cc8a549a4b006c25d943e99eb0d1cb4a42a5854a0bcc69242a585ea0a9467a4b37816a2cda6ebc5751bad378e03790e29bbf17cc2f587d09bbb0cacc514ddb83ce09e41114dd78aee36ba220c09f088135a65dd849117d935065ea8bd917ae2d9c4db8b7c803f2dbc00f8b5c8033120c00c94569a27088c1138617287532ee5c482e916e532365bc82e916c530e62d19877168a2e0c5bc85ef0922517260cc015001204625f1c1e7146e03b41cc4be1888e12a25efc01b01da50520f4c9232c8a07a41cc4bdd850238fa5edc6df28a12f3e2ff873c97873ef47d684c91f112ed619496f8974b0d241844b9381e2096a5bfc5e92f292da6be186d0935b0ca44d64b51adce05b259bc0bb00492c6e06694332f2e26ba582d7c315f70334a1989af8f5e206225bc4b7135d2bdeba5891c95e307b4ba18a2695df1d9c08095b895d71d4407984be95cb15ec2bb8c3e8d971b2c35c817695c7151c8a74ad583120a5456a95da95bb1df4ae34ad783120a547f38ad5838a51f4b5781e9020a0092568c6530fb124ce3058932957317949fa4ab78d3659b2555c5710eaa12fa4f8c35313e124ce499939a907720ec4804aa790d647aa551c2832fb52a866db8db30f3e352a54fc1cf00052a762bf97f8952b182c4a0c76b128223b2549c80325410ac61a380c12c420c84158822a926724cc47544c5906221d20a1c4c5075d00460088142834300440d040078022001a418c011106123ae00888ea9203004448048ed802223b2419c011106520ee008883a906b004441a4a8f85da352a544c1e9123929e617c8db294ef62d49cf4a758a865bea1c1c33b0705203e2bf8769101d29b61b5816294b7162c24e8543117928d620986512bf128162e78f6493ff173c8bc435f84f20d7a4f8c35119711ba6374881f0c7a11d24f3c27903ce0d1c1b595bf2c1e5b542ff82611a8a0414b2d82970ada60f24f1d65906860a54a4197431982248c4edc78f2e95272e060967686ef0cd41bb49b9a4821702489c39d0a9662ba474d60f1469103e207972291330cc4c2c484184ee5cc23b0c2852e5d1d3e913890e8b3b1acc4fc43818f6a221a156c34912a10a4e35581a881a303441c08b9305260ab2262c00d097d03465f180d10b522f0a21ec34103120a54474438182d20ab60688bdb0b422f0a118c35504da4794a4240d181a208c45ed816917262104509891281a308c45ed859d17c208c45ed82ad172603445f1829390822aa43a740d190822f0c0688b3705e62da41498b510e021d3a149c0d1166e0bcc5b4834128ae25a41769465052a2dfa068c58704622f6c1c08be301a22f74bd4835105f22dfc5548bde81a300441b783370b0e05043fd85af137237fc4168b5117861b741a9826903ca0bcc94c8c8d21b622ac45686a90d3e223c44f886b048609143a396cd2b1e017c068803101f220ec0d08292870308c45ed8bc30a462d442c383552f52))) (q (ReplayFast.packedGroup 6 0x561c00f405d8d9a1aec0bb401f80e258840608599068e16cca8c801f00ba02c425995ad020e392c7248a2902c60c5418b8319069e424c2b8817d07920f1410a85350ba50856384925b136e085485f901d2256471c12082cb168908562db851309ea4c5c15281770d9a187411488c304ce2fcc4f78bf48163017400f80712a32030405882150456588460c92750bda17843dd8e548457085406080712a32007c02e80b12c42144c3ca4215818201c4a8c801f00ba02c4b108c190b6616641a383c30a7608540758e490a364a6c01f804b1c96275c37f822b07da49aa115c3d51f8e40748958f6526b2471a10ac53b078658842d980c10b320d1c0b183171cae391411585190f62392c0bb866f0c4e1fda058ccbb016616dc36d89b706aa06dc058854c836f1b6c8e4930113a22e12058c51307ea0fbc1fd912708c6230c36392f280bb007c03895190b66588406085992bae59640828e491452058c92d8317069e424c49183c9078a0174b658d91075e05dc35d966d1c95017605985b7040e153480e959d224e44ac4cf82411689007eb1080c108a60d7cb10805d00e254642d9801f08a65fd4a1a80b1005a03042cc8347016632ec0db80eb1c92057445c929b00960c840f3821488a701c400f805d01625464b1080c10b320d1c29a8c1901664eac65d81b701d639242fc804b07da08567648192836f16cc2db8163069e56743cc8e930a5d02c6b1080c10a760d7cb1095190b6614ecbfa943501820d1c05880eb1c92057442b40b18a7616cc06083471396149c1d08e572cd9017600f80710b66588406083472cb204147248a2902c60c5c6c890931bea248a00fc0712a320304217814703ea06dc4db801f00ba3f1c80e9195011e02c42298d0100c2215442e80d501ae121cc67405d805a16ccb1080c1068e16dc426854d09ea004c00a8009025e135427085d514520c5c1a782a52b1a16dc0fa94e50e0a064c2558ba9042a01b40e99013224246d48a2805d235d0a962db822b04461a6c3638be104ce2ea454598d716e1007eb1080c1054a007c1afd5ad020e3924527401f854a01c4a8c81b7136e588406083470166081c6a085a306be03ac724929b007e105423f849f3136007c17a92f286bf16cc6ff89cb0a5612e425d96bd0cf50a960389519036e26dcb1080f70a6602cc1038d4106aa449cad086dd121a24648f68849054a1bbc274815d122a079c1af826104ce389a48acb4305ea2d5a274c5b302c637fc1b584ad168613a45ac41b78b6e01c42d9962101820d1caeb9659020a39240b183172126248c0c481b6840f2e74076c2ed171102ce2bc857517ad01c6ac385b7016601c4076891502c25884103853512420ef41af8e05095637ca103c5b30b6e58840ad80c10b32081c3dd93511d2614a2490c0b301da588406083470a6a0fb41de491582b60f0c29d820782c258842e983bd040e079c0258e690231174e2d9859909663a64725876e840f16ccb1080c1068e0ef40f38e8c81db01c405980750b6e58840ad85b301da00b4426820724ea1944c0140ed8b6601d4b10834701da081cad681072e6a600c514932f0e961b34c0f931e840f2454b1040ed82c258840608599068e14cc1fa83ef077a11840f38e950ade49e2038c5d3005a16dcb10815b016603042cc83470b660584038804b1396251c490940302322b040768e4b0a5e083c19087bb0fd253940f382070e121ce24a3c347018202cc2db962102b601c402589cb0b66174c0168599128e21324e5c5b3149e2b0429349478b6e16cca82879900d2037c60c84b3149e392c27081930d8e118c23f85c1121a47b44e58a0f13ee18744a34a0f936e629c68049b7973a2e6c5cc8b75136e2d7a4e5cb8b16c20bd45d549478f9a1f1498841938b6e2ea4255918d1eb645bc1ed819280e3174c2db962102b602cc0608599068e01c449083bd124216cc0f3822b1d261b3435d89470a5d248629a8a4e80e316cc2e9802d0b6e58840ad80b300e2213452789159d2e0ef2426c54d09aa10ac0be45d3ac42056c059834702c224542e9884d009e03b419081e72fa924562d9962101820d1c29d8a4f0a564e9429397f5295e12ec5608857acce19bc33d45d382b602cc1ea9621018213dc2d98161109a12ec076852f2faa0d1c0fa81e71d3e088c19085d3049a2452426d621041656b474a965487db079c13a822280e302ccb1081f507da3b24034807100a6002400a8119109a1384527484d8b6e2ea4255918d1eb645bc1ed884c87db01c400480152c42082e08c8533149d02ce2db85b302c2082cac380b2841758840829659068e382a059c1892c4204142db96590b66056c5148161018216641a380b3041600b41f68923263e10ac3638ec087db056c05996cb2c420414b2c85b314523af2105d6cb0b66588429d852b0a4e4e943dd856d1d7d02ceb1081050b6e59642d9815b14520584aeb80c10b320d1c059892311924c7c215960f04461a6c36386cd0d7605dc761878d0e0a07d427b83d50ce6082c32b89150ae2142c85f912b237e3a1c8e4420b84ce06d4ac588c317322fcc80c8a8a8167056c0b080cf00d201cc2d995d71d7603041a380b32c1e08ac0ee86cd0d7619cc98840b3802658840828a0f0b66575cb2c80531d760f5451480c10b3210bc0a381f506360c7c10589cb2c2a089c382867f0ce6) (q (ReplayFast.packedGroup 6 0xf263e582b185620f242298d3685630f2417c82f319f9007ea1987c70f824b341b78801003e079c158448d868e2b5a158c05d0561114e17b8cee842b08546848d8f0ed2360a10ad3391a161d8c683410786de1ad4360897c803f0dbc40080cd28664b343e087c72ab601740f582b08033007c00c8b9d09aa01ca00fc2150033007c00c810708a62824b73848d0aee136e1798b62894b0bcc5a1445388a6041c00f987700325b9c246c45d14a2014222ec2f316d9114e083801f30ee0064b7389fb06aa449c36e845308ba09d40f3836b2daa351222ec45d178e1b845a6445d94a21e5c5aa4453976229445dc4107803e2e342d180192dce2e5cad9890d23da236c0838b752a32033c5c786df1ba109ce5ba8107aede2e3a00cc4a500322e74039c2f316e50066252845d005a006400f83470b6601cc25985952b5a14d4a8985710ac609cc3cc810730061494097815d119249d419085ed054101ce22984a50a5e114c2528019003e136c195834714aa27bc2b4879904ce1a6c176848d2a3204c4b4982e100e60c6c14d8b37045112365be8ba316b9114e25285a3003e136c5c6845d171612342df890f23de14ac25980190a6a16545cd8b5f0662202c3ac84ef101a1a6c22983472a26054473c856c894b00642528b9d09ab276407644a58a76007c22e80192e0e38cc2db84a509b613545eb8bbd175a0e3c246916e89ab568448791ef2d0a27bc26a97f88a77006422e801f2e0e38cc2db8b9117162e341c7848d094a45ba22ec01908ba174c5ce84b30a76544c07645d380321174b8384b30a76007ca8985630f323a622b6cb8d171e32cc5a384831349158e26d856305da0bcc5ae45638b462e345ba8b8f06b2566c7284533b0fa5fe456f84d584ce132e34d87592b2511762659519040e132ca8c8019003e136c22e879909a914be1798b708a572e445cd948d16bd135629d8ea8899716cc00c853b003e136c1a384d509d2168c2de89191092132c3df83672a2604c4665855f274a01d459b8159077a381c70982671c4e114a265c4d509d2006429d801f09b611743cc8ccb0b660d1c0b0815b0a56132c29480750ada12e459b82a102b20c840f383bc89ab006400f84db09aa1e643df845d040d14662d08bcc89ab00644fd85b30a760d1c0b0815b0a56132c29480750ada2cdc0ac810b11920c8415a87f088bb567452a835916e9064e2ca89fb2c8657a4716845d166d006600c801f0325132e2af91008327136ca8c8192878b2e745fb8bf52b222f620c9c20703260d7e5cc822b85da2e120c9d4f516ea43945c3407197e61da45b74019832601d400f8019096616542d98071005a15c404c888a80e316cc03a815b2b5a16542998e3d26a20374514817d13f6540c99684ca803316dc00c854d06be007c2db80190a9a056c2d9819300ea0d1c4fd8e33166e45e47e3807100163ab4070407189b616dc2a6815b005a01d43c788c9094a49b403895db2352267cab34019803208ac1afc6db09d2174c8e4422b82b616cc4fd822b1d5a5952115c19300ea007c26d89fb166e00640ad81611dc616cc1a3878f119201c4aed8799045614a475996c68033064c28983fb00321b6c27488c30a3101461798b648033064c03a89fb166e05840c983fd07de00640ca810b00a1006600f84db13f6064c1fa83fb0a2a0f0c2d98075068e28a4464960f06be05642b195db040e08ac00c86b3203228c439b435f803e27ec0c985b30a2a28a42898eb326d208aa0c9c193003e0d1c0ad8a4f078a19ba0c9c35f005a16dc00f84db0a9a12cc26a81930a5e38b43cc93c28a5f14bc52a8b9b17321d945af452f973a2fd417a8b72832756b42ca84b3005a007c1a38159020e13842d9878f0ae20264a66842d00d207ac3478193050608a226ac5950966590caf480b51c5a16cc049852f0ae2377c4fe435f89aa0d7c00f85f90cdf61dc36d84e9036e472409893010a5637a45cc44d586be007c1a383c589aa0f142fcc15b149d0f1605d801f30ee38b429589fb0f1e0f1226ad5e930ee16cc0ad89fb0a4e14ac2af879902b2042c3c7807086bf007c299835f017638b426a815130ee13a42d985f90a5e12ec3c7801906aa245489386ef17962d9474d8bc08033168c5c88b8d171e00645a345f989d21e64285807114aa1e3ca0d89b689ab0d7c05a80bb003e14ccc3b816102b627ec3c7802500e201a40398799054a08ac3428eb886bf007c2999877068e0d7c26a81590abe15740ad84e91bfe2e445cd8e9b16bd13a65ec8b73020213a22e9d3010a332fcc5b78ba317a9135600f853330ee0d7c07b84e90b4616f448c8849068e054c0ad85b309aa079c28c8e791bb609e435a804f1a4a28da28cc5b301ee13a400f9877068e114c6ff8e270976099c51b44e997ee2f644e98b7289ab0d7c29983bc88a72e745cb8b9b16be2e342d1889887930bc44e8435f803e14ccc3b834706be05642af855d02b627ec2978ead078b1e64038435f820a042c00f853330ee0d1c0ad85b302c21e3c03887990a5e15b425c835f11920c84aed9645050608aa1afd87700e21e64085806900e60a94103822b06be178433583b10cae105c36e847f224e626c659435f8d6659ea172c31b2b850a9614a82e4845761dc038820718721e7c1ac92f3224d01c60388215973a02c617c8bf480e32954c4b8b46803f) (ReplayFast.packedGroup 6 0x24348f6945710a9001e04b84f7166e317c5c78b8d08421684c1685bb121a243c46d886b23de613c2678141301656d4b6e814d0296322450b80a7014603e43fd880d05c6202c34e86a70eb6227447680070dda034c5f044cfb18a30d2105d80b2b6a5b7464241198b665a0ca8c86dd1c25025e5c698350b361ffc2d985771af6025c4bc85f12d025294a6f85eb0d361d646928b8f0b4215dc2cd87ff0b76243c46988f129f6027c51080f70232002c2168571095a133c5c840978b6e60d42bb8d7b0032166c3ff85b3012e12cc50485711c160d9c098951913a2595404c87d701c210b451080750d62082ca3384f51ce9025ec1a80191c160d9ca8c96550fae288404b89d10231025e1b3834b0ffe576c04b983301c1382ec1a80191c1535eec1a80192e5216dc38284a91c8a35ec6624e45968e0a24722953b2285254e05489529af735ec2ec8d809c8b1b8c3778d8c9c7b0d143c388149c6703fc68342338466453a4d2c35b134938b635389009c4f5174a2b4e13819e2f82705cb8f165a2dd45c68b990b4215dc1c48b9d2e5260a21c4c5a30711381e17c82ed18f5381617c8c949bff0be46554ddd8af237726fcd72902d937de5e38b4d0dc22f326fac2ed1655317e62f8cc69be70be46d14c7f85da31fa62fccc518be35a46614de985f236f26efd5b5164d376e5a68269166536465c68483171d35a62d0890a9a8b4b0cc5185189a83248c5104d3d8336012c0238a209a1700f46fb459d83ce1672684cb87244e2c3a560c5b12d061f2c56045db82621f2c2ed4d01b0ea2eea553d1ef154d33f6323852499df1bbc5b24cd797922dec1758b64999753d45ad4cbb80860ec2659c18720e52a9ea358aa694bf1b8452f497d8de225f261cc6c72f49251e04483a18742105a26cca4f09b2251a5f1c57b29e92f862d09462966f5ebc00c4ad78cf205da1e0c641078125f61b1897c8a234894325851084c71c14aad82628b3b06e42ce832093ef06ec4fb439984ee079c19d839895830964170459d853a06ec2ce4a4583722912559c8011a792ac62bb85751b552a8e30b9778946f15749b04a3181325382507c5e5245d27f6b3698d893ef1f3417049d7896627dc4eb808a93ef010c01f84ec93af01ac037946693ab30649d545278382149a095c12b1d05114e0ef845303ad274e0ed952324d50e6646283990449274600d800d2faa17524e5c7f70826106c4dbc043317925369df8524928f056cc0149219a624e7a48ac0692589232639f8e8f0e11230e8338f53026e42c2111c2290c46088a45cc5790aee336a42ec2eb16bd215e33c8aa290ab361c61b95a91b252136a2b8b9c8f632ac454247698efa1da46fc479f8826010c20d47958b6253123b7d86516411da6bac92d08ecb157caec470d8f0219d43fb46cd85065bba35ac35106a62d1233dcbbf09062f322b6ccdd0ada629c1b396f68ba733745288cd68adb33641778cb68ac71d64ae8454d81fe36ba29dc48b16d914b625985352a25121e5b0848716c912ee29a87bb0edd114e30e86888793079c7484399808e4c62038d30100e1065e0cb8bd88543010c96941b7a35e1c348d9407180e22f520cbcb2516e65ed45fb4193a0e604f47ad4019803260d20c3d565163203f45b340ab8156122c2418bb881572f1c2488bb0803f20040f38ab2803316dc00c801f036e575caf481870325007e2b1801f015600642d888010b6e487c08381b728660a842a6850b073203340c386f10a5625dc2b881972ca6054c0e243998b621664060849f1c96118c1cf89768543006400f80ab036e50cc24689e7127a041c90f870b068e07d4066912b0de225dc3008197263e43e4afb80751eca465497f932923521ca48df41b78ac600641e49432803f00640db801f030f16c44009433019a142ca6e401f8ac616dc00c80ab243e007c0db854d06de0d1c150859b0a5a28841cc818708a657aa0c3c0190a761234510859b0b6e12a41b785b110020d1c29585710a1e12ec0c395f7082e190c9c182e509cd061e36e8a2102160d1c46481e90642099c172869b030e35a41dec2f92ec50a8600c80ab243e158c00f81b70b6220049669433019a142c295857102a60a844fd82b085430dbc2d8834705423ab4aad85e324aa58ea150c7c11002174c150966712ed06de00c9729015600641de81510ac650cc3e590bf036e41fc4fd8b37026e57dc7b243bd803202ac2b19433243e0dbc1a3856d02a619ec229839987320ef233dd4330f8e1f2c1b785b110020d1c06681b7021627ec2738a29270a0b922b6c0ab032b3a7485f40ab803202ac2b18347025238b40978107032a0a0c27ec229044e012c4644195820e38b409496e70ada15840ad8ea7032a13f409881b6832b0654ae240ab803202ac27ec5172865061e3908b9705f22fb2055c4fd025e04c4716812900320dbc2b18801068e051c0fa82b10216248c464808d06423aac15a8fc721f2472401980ab25b6061a337cba931bd13f609880190b6e5884254815b286613f428b901d235211b45c785f985da2dea2e9c5e10bca178c15092d88adb0d1c71681588ac7393400c439982b60dbc0f383990b620d1c5f182511cc65a0ca57453b93f616c429d80bb1c5a28a229dc34706de079cb0788012d2e166c510845305ca2754af5452b8d265f62229c7c10f8e1b2c4a682e52ccd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18241f086ac8b6316c421641998f1604440cc45278a4e1492335c66b0e7d19ee58f95b51675098e51c8263000e120c2bb8165166e19ec4d889b69473001c0b28b3704c615dc4d085a30b7e243c4358a39147f377c5854a398aee168c2df890f10d624348f68b3728ae26de58b95b5166526865928dd31681261659280a916811f0636f8b548d2f2c945a08e5b17e116c634b832086c716844d24263800e16c41b1882b2572192c966838b04c6120c055817519ad098e00385b7166e0d8c4e889850b3603242d8882b0f824ae432592cd067e1ffc13186f102ea25f42f4980713420c840bd95f3243e145c7e391c5087645e2131c5b106c620ac95c864b13164b3419f87ff04c612a49c28695235258248d983210a2e56046f289b72f8128266228c4721ca310a4e3c34715a91e5e2bb8796934b15dc728497f80522aba4b9c283187125662418be0856f0adc75542e586820b9241ec5a114cd0d761ae8a3e8ccf0c9c33347df8fbe20f24a9cb3701a125063d9897e92030fcc84748b983ce271a3f2c7e5199d22861b28d9890ab0cdc57a468d8d1a25ca426c31f2c05176e1a9835516b5133e59b8b3082eb17741a2856d046e157c40a86bd0bd225dcb174007899e21342ed8175000d21362ed87d785f22eea3adc32b065231120bace4d166e2ec45a581750cf5133e3ad80070906176c59b8b4d1796133c5994017865627bc13380168eb715dc00384830bb62cdc5a68ddb16660d4c1938cfb25822c5c2d197290cf51bb619b8959121d176e6c880068adb0d1411b88168aa71a84bfc4393a8ae2e3a032cb3700c90e461c983911075133e1a986ec80cb01945c644a581a637d2105c90b29461aac2ab943c829b322c61b8acd1aed0466c168d751b2630d464485a31cb9025ec1680970232168c2df890f10d605345fe890b18590536565820b1ad9025e6ba8d93186a361464485a3012d046661b8acb1b0d025e2bb895280335044aed4007812e001c08c814d00320be466c82f305da32b44ec8cb6803300646d38da51bba168c2bc826704d216fc647890f23de5fe4b4282f30d361d64ac98d168033168400c84a50b7e15e464b85231b811296486891923da2124a2b80d31931053608c8097000e053466d88b919a616842df890f23de0bb465b85db19aa564474d8cd913b232b20a6c119012e001c00c814d1c9a37ca0a6c5a1094a15e419582f9029912962d083530b66325c193826901a637a496188ab0f6e22042a9982711b61b742598535291211d20a6c353258609a47268c948233025c0038019023205342528c6119ca338c2d1890a894b15dc2d084a512160bb46338c5d31ca0bcc1b381310f324da462d44a58fae0bcc65882f913b233b20a6c577029a12943ad85bf0b462f32252cdc9099e328208cc019000e025c2528b4d0aee1684728890d11b604643eb890b0ad91f5e1768cbe894b00640038097094a0be47268bc88eb7243c8f78745a9462cca252c5770b421294728832b064e243446d811905da31f2376c2690d562a2a2e9c8a11c5916ee1a08aa68adb0bb462e44a586a615dc2d08e512586243413488db02320be41768e4d18f5029e1768b82812f025c0038019014e2d2c5df8bb102eb148c59840a782ea029c003856d2d0212922b6c00702ea13d617c8b5682eb15dc0538019012e001c0a68bcd0b4616fc48c884901a60bcc63682f92d02327a0a6c5770b421e5c728891910920bcc0698c711bfe276463f40d386a60532053c097000e029c0698cd3181a16842bd85bf0ba60bcc486890f195a47b443596df0ada25e466a40d38032034c5ff8c3b0a46311a069c57b01a6369c2678c8e81a70ca42bd83530b4216fc961890d04d247b4a2b8c98814f025c00380190aee034c05385a11ca2243c435817505e6301c17c82ed182627646044175ab6a4774b6f80f718c60be47018c6481a715dc06981751802312c267c32704d2628a0bac57719f6328c2d185bf121e21ac8ee96df05f203dc64d8e03193d034e1a985770b421e5c728890f123221ac42480d3180a0536134971c81a733ec8ee96df01ee329c17c8e031955029e6078ce50b4616fc487886b23ba5b7c17c80f719be380c6704097ae5260d2003cb8f012e60b400380a701a6330a053c0190b42025c032cb9b12162cb2003ce4d012e001c6b58d7f0b82243c8f794a30032320a003c007012e60b42d080a7198635d46b985bf121a243c8f691ef28ae52fc6bb8d050032053464080651ad9029e2d08097305a029c728890d23da2cdc4268c5e814f025c00c80a6829b20042d984b30b2a15c4af492b10199029ec168b9b0b4216ec48688db0232242c64382f118e5001e04b982d000e1f6c0538cc5152230bc6bf8e4d1b02168c1ad92ad315616fc56586e70dd6243c43591ef28aa47dcaa5860b0e862502053c007012e60b40ba8019014e3934069c9a51aed029e2d087db0b6613dc72680a7098212cc29a814d084230d46c98c892b6a21a48f688db01a5029e2d080a682eb1684c1684f7198628e46638c0b08421fec0a08e4d19923944565890d121e47b446d88a510d647bc37496cd23ee552c07c87450c161a744508900829b1fec21085a11ca2243448791ed10d647bca2b8c370282552c8fb96cd28aa2294353874501f205d2069c35b0dde209423a87992911029e2dd890f10d6) (ReplayFast.packedGroup 6 0x145e0038065166e025c28b8e071217056c5604517966e5464703409780ca145cb948517166e059404b45178b6e019415284a9166e032428b80cf1f7e25640548b1712162c424accb33165a242e2e089b11345145e15285b70952019490f94330a2e46a2430d4a316451d2659f8a6516750a9603282738f2a001a08ccbf31ad22f2204bc9b918c5019603280970232120c2fc411985f2120c5e489d900a1025e0328007012e046413982a5064e15dc5f88b8904de0d446a242a5966e31fa139c2f904162fd208cc09700ca15dc2d183550b7e2464424811904e66264053427380ca15dc04b8272823301942bb800702620462139c5a30b7e24348f68371166e319204bc09700ca001c13982a505e60be41768b852d022d72152c097000e0194139857702620a9408c80b08dcb0c9c1928b2884e72cdc13980ed0aee168c2df890f23de37d4a51844185da2e1a139cb370aee04c456a8119b1ca1e64a674097b1a2019604b80ab012e0464032420b826226a208cc1650aee2e745cb85a30b7e24348f688db04e654644ac8b8e80cb019404b8577000e04641058b11172e1b944cd420b800e0cfc91f41198ffe2cdc59d8b2d1682168c2df890d121e47b443585d301ce2cacbb78b3281cf5464098835d04a63762032c065012e2cdc6cb80e70232168c4c2820b17ed04664858bef13362c8a073cb09167e2d042d189dc812f001c1b580971b2209fc0b28e3f0882120c50a8acd162d025e08c809701ce0594032968107132dd412ec2e916bd01960b28b9d02ca168c03240e7812e04640b28d3b0aee046404b816517320e245ba4097800e0dac04b85b702da09fc71f4097966e04642bb800704ba025c55e874910c2243c07385be90c321ac8f795b5294630843e6c2e918511d260038b3716822af459b85770b4616fc487886b0ba72c24a2a8b2884bb2cdc12e80e78b42168c073425d8aee16fc487886b04ba242cada8c5518520e2462c425d934215dc595838914cd046600381310232059437285d304ba0a964fb85f084bb001c15285770b7e243c478859b0ffe0594a8c80dd0b660dac13e81ad04ba15c425684b317322e445778b5e84bb14ac12e842c854b0d2ca8c80df01ba04c42d9836b13f60a546178d4112460a945149379008e1f3411b82c48dcb16842d18d808ba7059403241198ba60462119c7ff0b66164c11994bb0d6234922e9c5b702da0cfc003827f10c104662db816d000e2cdc4d085770b4616fc487886b152204620a6c861061e5a4a08ccb37161221ac13f8b370aee51545348b2881cf312c65140978aee13dc04b8119098205344bc85a308422694485890d121e285c6398bfd23da236c43591ef2a0e28641ac980b10421ba4b66880d0e921b9407385d29897312c5668dc890df0cacc2c4305864e4844182886e98db09f437b973a98cf0d54c4c4c65965a2cecbaf8b3292b31b7c4ac4c63b1722e6a630c3652611317e5c282f916e919ae37b866a837b06f412f425d83de09723fcc59b294a1fe42b64c5b809e1672617c7ff06960d9414a832103da4de40dd81b9046e248ca4149799af2320c6178979159a35fa4acc0cf12b130e6371826b06ed207e2d1945d103d21beada80a90405081619a86ab0ff656d4054886910de5b1444f888d0409303e1748b0e91a71df4b6595970bd21a0c3dd87ee84670cfc3ff85b306c212cc4848593249a205c2b886b1085a026404d95192851001e119800716951a5e4699854800f001c11986970af6059458a4c07a8aa31aa600ca852486031a4e0c4cf177a2efc58a85a30b7a56c44878b6310d62424603497d97762efc58a85a31a025ddc2de89c116c51a5e00382330d2e30040b285b3015625f45d885a1181616fa600c2330d2e2ec45f0c4cf107a2ee24bec35b17c24ab234bc233000e300434b838b177d1a5e003823318021a5c0b285b312fa16842de8c0b921e21ac2678bbd177e2c544c58c07818e2eca34bc0070466300434b497d9b4e368c96682f11a8d1a5e3fd85b3099e2ec45df81e5066a168495c816512fa4b342de86dd162a18045bc890d121e05041ab888f113e21ac8f782910d2d3006119835b224e1bbc5d84be18dde3682559c6e1224d234ec0098668d2f0a3cc63880d0142029434f81fd0342090a131cda329ea351a119c6970466120c131800717962b340b28b168d2f08cc220c483166e2cca105c577041508ce220823304c6234c5ac444184662cdc59342338466098c0038be1166e365c220838b02ca1a5a220c44111a62fbc72d81651645234e4dc94a288832cdc2bb8b3f16762d0459e85c1121e234c8f792ed14ca52fc3b18b0916522cd425985952bd211045594be1966e15dc2d185d90b7e2bd648791ef17de528c59d4233966e098c1198b59164e242c2d08b4c95ab2fdc5a0851912152b2e2e0890f10d62a42557cb3f166a2b2c5844a399516168ca2b8a38954f2cac4858b86952356d44858b2295172fdca518b40846708cc0b2800694732ccc4858bca84672cdc00385b3151628e495c92cd0dba24f41194a67967a2fcc5668b20846717048d4912b121a299c65e88db0b4210841198478951716cc0038361166e170448688db14724ae441586dd0a2e487c067895914cd28e659b85c1121a47b451c85c114cf243c43589b69473515c4d049b1921a1b7446d89588d5b)) (q (ReplayFast.packedGroup 6 0x39e07380b506e215dc1068a1914aa56843d486a70f2e317cb40891e8f2f15dcad089191092243c8f78a550f3a1e643cb80d3294622845ac968116ad1e5e2bb8a550f321e5c4508b268f2f1e5c59946a78aee5684487886b14aa1ea43538b2b2b6a2c3a353c5772b422464424890f10d629543cc86a701a6228451f46a78aee568448791ef10d624348f68a550f3a1e6459e8b0923ba03dc4f488a1147a28e451f469d8efa2f84a844433907223b2106c0e7016a15dc003820d0866034452a879d0f521a745c18a5116f50fb60c483ec8d3b59fc5c24433841a1ffc07380b5000e034434e89c70aee0344ad0890f121a47b452a879d0d4e17bc56e87ff121223ec609843319cd1a9e2bb95a1121e29543ce8add18a624242198dca8d3b1ffc4e398912cfe15dcad0890f10d629543ce8bd504535b7c590420d8b4602d42bb8007041a08a40688a550f522e1c4378b828a670cacc2c80a6845302d410680e70aee001c0688a550f3a08a45f98bef0e02124457744fd95121372106c0e7016a15dc00380d114aa56843d4890f123247bc424820d0a662e1a265d1ef06562b7c265880c841b15dc27e820d0452279c5ac4229852a1a72106c5772b422464424890f23de29543cc879717960a541a0832b25322b7c40682670eb21a6c11482bf12ea0834aed44fd8aee568427e890e8d3b568434e890e89fb0a5443583410d3a2c8c8ee81892d7d08a61a0832b15be20343ac869b2906330411484fd062e4fac03b93688d3b47bcb308ade8bb3071c94e40e7816a0d541b88577000e16dc07382f301a2295489387a90dba2d7434e8b5116da12442ec97c516851a76ad0891910920d5489386dd14aa1e6459480d32e3a2d0c13389de81cf02d42bb800701a229543ce87a50f4e0bcc0738e150aee5684179890f23de29543cc85b70aa60cac2b4880b1a5a298c34e86a70eb220cc3f887ef127e1a1c138c9030ed5039e05a8577000e0344ad082f3121e47bc52a87a70f4a1c2c2978989065627bc2b494a30d3a1a9c419889304e21e5c5b240b581ce02d45ce4be1abb61a448fa963495832d7c4fcc2f7173127de14a96411383247499548d984fa06b4745898f1e662364bc340b5942a02d400380e701a2362c2bb87fd0b7a243448791ed23de51246318b7513825a040498b99172251b4257830705c610845c749c18aee16f448791ef18c623c45af8ac11732538ca6f8b910eb25fa22cecb2d2b6a2c4205ac00701ce03446c58a15016a16722dcccf5131e22e22cec577172e12442dc890d121e47b446d89f7171d02d6b738b9b016a2d7c4f38b4713822e3a05ac57705d20cc45ba8d91171e27045a380b50b721a6caaf40b584f2079c1b383471cf225d405a859d0642096c06f89f895ab1b7c5c74ac185ee2d7a50ac0e7306927a63be89e881cf039c0b28007164a03444ad890f10d656d4bd78b4086031334180954681cf0594073491f921a243c8f691ef28922caca518b8690c31ea4a45474589061d1450a40e790c2039c2d185770b7a243c435891f090626da48fca1901ce15dc2d185bd121a47b4487886b11b6247c56a8ac10cf52b562bb833f0b4616f448691ed2892045c587491f90d6168c71d95b5165210cc4848b34886723c44358577095e03fc0a4950708661332430c0e70b4615dc2de890f23de247c51e8861161128f64358a3d2b6a2cfa48fca190aee168c2de890d23da512407388998aee16f4487886b154e2b2c2e98b09123e2cfa073c89901cd2b064fb8b1695231e244f4489986c22f72073c19f143222642488bef01ce2c7a44cca190b4615dc2dc890d23da5124487819f0676226454882771a112a462bb8b830bb22d1244cc19f0b4615dc2dc890f06762b0413b8a7b15222c7c591889916192b062d185770b72243c5608e3b15aa2fbc577c5d916b12b568f78a650c222db2560cb1f0bb22c2a1ccc1e728da241c17d86dd0ad2098434d8398952338ec9138b709433001c0684a17906a217a4fbc7fd08421b7c910946f08ea13e418388a293bb36243ce8d36939f1c9ca5249c18aee120c71349b1993a528c6e247edade61fb435e86b10bf51bb634187f481cf1bb44ad40659156273cb8e400780ca039c00389a585da2de2003c00704162692119c2f3046526a61798d1e934b039c03287d6864b0c9c1928c6a81cf039c0328b8c9343490c8ef499ba8aa34124bec90f10d65b7c1768d488b7f30b46bb8c811ada168c60044cf86aa243c48c886b10920dcc1768d5118ee393c2b4423385da33ca073c0e7071601945df80e7046601944be81650156168c34b84cf162a0ccc2df8fa3121e2ef443598012dba2eca4bec23300ca2ee2073c16500ca08cc07385b301562ec42e08be11815039e0b28065000e168c40e8b150ee625f4ad88d01177a2d8c3ff80e6930b4904331497981ee1e246fe423382ca001c119827f029a2af40328c8c846708cc0034959921e21ac3cacb1504e751545b142338f2a01944ac823330ce09ca4acc00702ca1e54032985504e5242ea2a80c71a31145e62194551a3d0dfe6038bfe860b47bc64b8bff192a52fc3088c6a84e725f44e040978d4a09bc182406580ca025c13980aa812f019400394d9012d0a96c118b3316760dfc59f4097800e019415280970a2e2564485951892b315dc17c832717da2f245c2826f1ccd) (q (ReplayFast.packedGroup 6 0x449c3b088091072325c06988d919b520e61aa91270ad21094405868b143a2a52404c11906821e0c3088dac8f5736f46a7842510160a54b308c948ec3295c690856910161a2c54a467b9b6e36d454782f91b660bcc68d85a30f6236a43c18119192210961aa85a3258256842b4890f10d6393a084c019021215ecc2a9867185a6004484867b188504260848a19003262a4487886b0ec21eacb3f8909084a16fa3d5c4250eb91d8650c810900321eac3b08b8c88671ff41ad9897114e1e943d384328ec362a448791ef121a47b41b08339157a1d844048c47188a30345ff9449312e632c61187990eb20a5473887ef038e0afa404c3393152243c48691ed177a18445bc9449177d1eae50c98a9121e17d643580190f29042600c8a190ba604245c698a9121a47b400c85f5188e310ca2496b71846303413f8a688beb62a4487886b121a47b400c8bbf12120d1400c85f528da5adc17d96dd2ed233522fac019177504262e98b8d315224348f6836106721eac6238c43188a51243ce96b70bea308c60687590ec60a546fe8c3d057e5d0cbac8109056e07b401247abb152243c8f7886b121a47b43d58dbf1b825b348fb80f70eb237f41788d528f5747bc43594490f5651b417d814b01ee2ef48fb87591bfa2de23d5c3391b7a18446a7475d933630b233dc2f71835174e4ac98a88aef31144f08c1a8aa7242c1bf44fd824a4812248c5dd1c2e3864be18b690aba1242252c0cd2866192c2da833f0ffe0d84aee86b916d22c149c281eb2cce5824beb97ca88470334378959f28660dbc400874b0ea6386419081f32be6108a241c1250f524812212c361067e5e3a1b1c77d2b2e1af435885fb14e10a962fd87ee82330d041b3829529065d6415f96672cca0adc2fd84fc816b1e0cbbf4019800e02d400c84250232120c1b180d10b3e5ca405582a505da2a9a152c0ab0f7257ac36e84a50ba60a92252c57715ea62a21b1c5772e52129445688b123de235c1b198a913611296aee959f2e5215dc2a998a9121e47bc22082ed2946129462e455393e2154c19582ed06e631e41348cb88aa732a40698cea890715dc0038483116214ce46b98a901a1120e00380b50032109408c867b2e5203442cf84830a6616e41798347003e079c1b7880105da33fcb2d8cf504ea1e3c2ce45338b7214ca297c91d1451120e2cf9729090614bc17682f3197e1234658452f8aee167c2de890f23de14cc2a9848d05e632ba241d7291002120c297848d08811d261368bee890714cc24192988cf7567c3af86752866577417682f313ca2d7208cc425016a5ca408c448384da0bcc4e38b6c823300642bb80070cf603442cf85bd121e47bca5182f91b8e120c08c467b8cf600643a2c2f9167919ee05a8019084a08ae33d82f9045519ee17982f9091a2dba2e9c6a5158d15061a485408b3b0dbc5c9921e8a830a54b33897489231db441386f502ed10c63c1963a884b634400c4423abfe487a1c8d55b0e06193c73840bb8016002405d8d4085ff0bc469a42fd8502564a153c33b0312231a074c33b0312259a00cc0e9016a001c00c80d105fa15dc2cf85bd121e21ac2ce4149852a5c6a00cc2a701d202d44008577067228642cf85bd121a243c47b886b11e20bfcb948909134650cc3cc8301029256dc08e8125243e00645874301963256d459a42ff82ca15dc05a8a190b3e16f448791ef10d6243446d85b506024ae417f89b70e8a50cc36e86f114ce108456584750da22abc1da870d0a822cba180c5770b7a243c8f7886b0cf61244565874916110bfe2bb859f0b7a243c8f7874505e22262153c0e9016a001c153816505fb0344b9485770b3e16f448791ef18c50a9e07480b50aee001c06880c90862167c2de890d121e21ac47891ef0ba6528cada8b230b6a262c00281871632390c7c98e41095e551c26640e9816a15dc00382a706020e2441c80d116ea167c2de890d121e244448c88f123de21944378b972e522e6c35094b510120bf417f87592c761fec47b81250b3e265c2bb80f7021e04fc5c884af148e56dc3ae84cd114a03a402d87ab084610941c8486f96ea279c49e82f12cbe2e6241cc301071260d235cc34110021df4acb97c30d722ad21c4c3412db10c061538301071110c60688b11110a2d7a180c165000e02d415380d1067616dc18085b52866262c002818720fe151c3f38b690d722052180c5770b3e16f448791ef10d638c4180950d181d0c065b88b6d14ca2c32153c2a7016a001c41c8a1501a2024c5c883011b2210c44374a15907260d24bac29506d225d24efd1ef10d6587a4bad469046e1f2448fc1b5253920e6153828114d10a9e05a8007054e05940688b5f107221beaee8b9890732784180d72917350a9e05a8577000e03442cf85bd121e21ac1538b1128aa2d7a153c5b50b6e5774153898b000a061c2a3907e854f0cecaee85770b3e16f448791ef10d60c045868b7114ca0a9c5b64301aa1a2c844f08b228293050425796dd029203fc18047978c9623a2073c1ed18c102d607380b501da285407380b50aee001c3cb8839068621bc068859f0b7a243c8f78a8b0ffe240eaed889383da27da437c7970aee03442cf85bd123221245a080d316b520e605a80e700e51e5e2bb834701a2167c2de890f11e201cc0498bd90d4f0a540c482bd2e2e51a2106ca511ab1) (ReplayFast.packedGroup 6 0xc1c2a8959c817704240a487ff028a166c1a580bb03d22b7434e41e984c6006426d81bf80322e3205dc1490032042413181450696166c3ff94a529be0d9c17a82952bb61a443fc856d117e02ec108884d144207a40df96c885eb132c15bc2f913510516192814504c605243ff810900320d9c17a8345052a576c56e82b70b7e619c3b48e0d14a90bd600c82f50af60dfe2678c2c85eb62a4486890f23da21ac3ae82f306aa3474a378d16828b098c0a481090032001c1bf82f51212619cc54890d121e47b443583990f3a05149108d6a873335cc62196df1b550bd61cc857b185a310c17a8c1a873362a423892430eb90dfe6b882f91b710c9613181090032001c6d88d6f15ca29446cf426382ca001c00c810902920c941bf826330021a5c5dc98a9121a243c8f6886b289217bc6118d49196e51540638cf3108231da131c00700320424192837f0b460e6413185510af60c1c6114263803262a448691ed2892353c3ce922104c50e666a68db917c631021bfcdb102ca352c1ac8ae5224e1b7c6cf4325943205240848165067e1ffc00c83250d2e62a4487886b06fe2b743be8be12b2d0dfe34b8794864b1dcc00c8bb9315224348f68bbb0f3a48845d842b7aea61e2434882bf041e47d20a4c0190b46001c0a485510af236d415b982d064a609cc2a857901260bcc69042b782920594c2a41498032042400380d13152243448791ed23de512415b837f07322e0c6a881491a650e6600c98a9121e47bc48691ed073217bc2128d7519b62954179879911423482212c019315224348f6890f23de0e642f78663029232042dc8cc28733168c6b88dbb06aa0cac87292c114aa2b7c1798db90f321d643578d1c86ff059415bc0070032042406898a9121a47b4a2489191092243c8f7886b056e0e641bf8d33029235321cccc451b7635d4b6f945523ba0be41aa98991b5a348407b8dbd0862325a1bfd1ef10d60dfc2f78663029230b43ae8cc319020a5447d8341009e277a1bfcd7118821d6c17c82f3084a2b7c6dc8d1d19260c163ac8118856f001c00c810901a262a448691ed2892243c8f7886b056e308c6a88d4d2b1e2414aa585ef013e31dc34d88c5196d0ade00c8109000e03445de8361003262a448791ef121a47b45dc85ef0cc60adc2fa83390c222ffc3808c0c856f62a448782b706720a54182884128ca303215bd8a9121e21ac48691ed0b46145c1bf85772b6232b413b839882930d544ce97f90e22449a084c019056e04240a485791b82375ca718dbf02ca35dc2a682ef1aa5153600c82b7021205246eb81651aee024c3d542b7856e05242ba8573021200642a6972b29c60594717454d821205240b2854d15620be4c3f454d82120adc0b28019000e0524068854d0a9e17643c494de8bb3176417a9599024a33ca2eccd1f05d2353a2a7c5510a9e34cc4ee89368a9b042400c854d05f2024c4d4454d8126176215bc007003205242bc8db5304e15442a781090a9a35d415b8dbd05e63484ad583259aa20c1ea24812510c10ade17a95991a4204940498d50829300640a482b7021215346bb82f31a465a0475b414982120adc1a58019060e0c94b408a193152295448789190f321e743d488f11092353c0a48dab11421a9c66c867b81a63252192c30706aa168c00c800708e2537c2f896e70cd20c9496089a504ce06d4bc1447194f229543ce89a8860f168c3fe8019000e19ecb4080d1315224348f688f7289205946998d7302921e74a3689071ada0c1c25782e3304211c46b5467b800e0344c54890f11e2001c00c80d10bb2538ca6f81651ada1d64bf48d048bb300640b284cb9a0a0bdc6b942b78212006400384cb0bb236dc6e098a9121e24648f7884915be0bb43ac8d5306ce19ec6df880906860a5408c94832eb20afc64c82b701a62bc466e480980321eae1798d228cf72784ac88d23012636ba2ecc4cb0212006400385d90cf60d0c06898a914aa243c48c87a911e247bc42487ab1aa256ac6d688d90d4e325c0698cda8f5729543cc801913de2b7c3ac89a50d5f0d0c1b88367052a137408c94832eb20afc48e82b703da61c233dc3550e16006450c98a914aa449c48789190f4a1e9c3d491ef10920bcc6908a5719e62b7cbfc860b0d1620cc46c8931195a034c35745d986aa19ecc548a55224e243c3cc879d0f521b748f78dbd1a9e0bcc4f78adf2ff20d9c68f82670eb21a6c1a182950e72176415f467b9b6a43946d9454d82ca0422265c109003205945c6410980320424265857b30aa619c48484cf85e6306a265c1090032001c26584cf187e311c52a879d0f52310c61182f306c6306a267c0070032042426584cf3152243c43591dd28aa0bb407b867b1a4615345488d528cf7243c43591dd01ee0bb4a2a96df05f229543cc867b068a1eac4f4830912f91eae6a78761952236aa33dcd190a2e1dec53844cf9b6e168c17c82f31b66346c48483631b5225f454244cb8eb6132c61f8a09188e3114c548a550ad227bc48789190f521a6c13391ef10920bcc611880b18361d6446c9593181a034c5ff44cb8eb619ecc54890f123221ac42496df28aa0bb42658d231aa60be46df88091932034c46c8cdc89971d6cc54891910920bb4487886b28aa5b7c8f7859f06aa0be452a92c1224e1e943d382670ec21eac41c8d510996133a41cd1ef06aa)))) (q (q (ReplayFast.packedGroup 6 0xbe45b740d38926005c06945198b461462069c5330bde0be45e48b3d17da034c24588288bdf051417c8bc9167a148c5fa45978f3a5672299d5870031124e00b98d109260be459b80d106862fcc2bc801931520bb4aeb890f170a2f5447886a689270be4c11835317e62f2459e85790b4229721b9c4b32c8657a4ba2802d2f990c963718376860b122c5e5426d83120d0415e946901ee1d649b941498f06043cb1d4017803205242cb80172e562d0a00bc149002e0064182958706a609b41b885b70dca0dcc45591ed0bde37e45b941e389162f320a4c017029215e40f18b43064a2c9c4a982ed31522d144878a2b02310c962bc97a90cc61ad44b089d90a65078e2bc8353151a5ea445888d73152477c4a98b3282932dc400b80190e162d640f18bf7064a0524220432580320d4c136982306e622c446b875b16461d7406885c13152124c19280b28ebb5c1c05991df17951d6ec1183731162235c456886b167e031c730895b17ae0c9e07b827181a21e0cb9641e38b465214118896f0652608c46b8b2312a63334aeb8bd6802f005c1b8827106ce1d6c5f78b6d16aa1ffcaee8295068a1df456e80bb103654ec59d869b064e034c45781e28eb700641b885b71c7257742ed8b5916e22fdc3ae95ab01661d6a3aec7730eb7449c3778bca8ac71b1cb474271802e09c45f7830516d909c61388440864b57345d643059bf60062138c01906e216dc71c4017864a005c5aa832b0af20d4c5b689d901a2167cc54890f258247bca9e830515bd005e00c8325065615e43ed85b72bba158c5ad85db1686260c4ec80d13152243c2b4959d224e47bc3cc87a70f4a1a2c56f87590c161a0c41980170fe624fc24f82708ac70c94aee857906a6158c5b9870199de449a2b1c3532bba0cac2bc89d901a2167cc54890d121e4b048f691ef04d22b7c3ac81191682515c5994325814e1c041b885b7064a1d7c726816d0b6e1e0433a85e30bc2006435f81910f261fdcae78544864b40641768701168a0cac2bc875b0b3e62a448792c123de09a41928adf16561a6c2b1475b92a62e2459580d31162235c2bc95a08e030bb45ae46d5a70a178491a46d38b0e5ea2357cfff1ea51a9602683ac8d3b586cc5e4697a0f204f47b0448381d64c1a183c17511fa5cda06bc05f142e035a0bac5a7090505161838345019a05d437a81448d23136c0bb467b8b6627aa2fac46308ca0e9c2eec42b004917663b692ae8ba71adc36486d28b7f0d2c2cd94ab1a79145e210851682eb28440ba45778b0a26b2081d44511ea040a2a9c48528ed153e2578a968a9b3f447c984c91f6515062d288ce865b040c47a832c8a5f12bc75a45178b4a5342285c82d10564ec4325955b0faa142ca8744fd868a254222fd4c108be1db42f486690d621af450982872f0622543298a7d0b9e605a102c1e5040913be1ac85a908ea5cdc41283b301a21e6429c852489b70d940d685fb2f8d133e2c484ee89971b043a044a5866e2b82248c6d32b4911c625197a288631dd42f443ed87da0f2a1c0c6f5070110963ce85a72d6e23f490244238b0a1a9405495b5288638221f6caa50c9a49b412f43bb883a191c20a437f86520dfa1ccc347003d0dfe2d38230856f0d041f642338cea05da0a2d43308461f5200cc2b701765ca411982b70176242400c986728661e640a28a190b3e62a4092890d11ee48145d94145803205145bc42b78032051415b8b7905eb0bb45c642b782ca00645de8019162a001c06880bb30aa62a448791ef2a960adcbe48d96856f08cc131c339159108ce0a2801904c609cc17482331a65098e0b2822b828a0064003826304560342131c2b7017616d400c8145000e098c34b898b10f21e64068859f3152243448788f710d60bd42a9849109490bd661184fd18790ade00c800701a261542e9422b845609ce1198d048457221417a41bf8c2621ea0a2c0bb0b6a05141b488010032001c13982b70686024c14a95db01a206fcb40830706fe24644248b8d0456585cb4b937903da39d436a8623058a042c082852e84570be466c848d0cf506fe0df8145056e024cc13800701760344c54890f23de0d0c40095db00325774115889307322eea115c0bb2bba06fc0a282b70126609c00380d13152246442480190456034c7024399b09a336a0dfc273037d0dfec3b98a8856f051405d97290176577415b43258af25fe215bc2730032001c06882b71a0a35cc4f08d7484e705940a2c0bb0032001c0a295dd04e608dc1928c4305f230b2192d5dd01a2256c487886b064a4774b6f80f705f21d82192c90f10d615ec183823710020d14aed8295064a320419980c7029635b407b97530f121a44b3a86d4864b0da42a043078bba0334a1986f50f861b4c2f48e3c846f20041a295db134650cc34a87c90da608dc71e86232c6909ce0a280bb2bba16d400c800704c609cc1bf42f585e630b2139d5dd0af609ccc54890f10d61d7417c851684e7346cad885a11b3d098e05d8019000e16dc4c58547000a41fc108c2111836040461e421181fa03fc68c41e987720eec41d4145828a60d20a4c7b92bd62c1c327829506d220042734145b0aa006400380d13152243c0a28295162a0ce4a328bbc828b02ecaee9855000e006406898a9121e21ac28b82730aed02ee00c8bbf0176006400380d116f204262d183590f52) (q (ReplayFast.packedGroup 6 0x2ec0b98339051e05944a98b5b16ae2c2c3b9895b064a165c487829505f621aca3296dd16b22a045a7428f851e0ce459380d102ca2c2c3b9895b06660c94487829510d65194063814b16b225e45a7428f8672100c3ff8165166e16cc1b08b5b164e2c2c3b985a306660c942de8295121e10cc4359293051d05ce00c85b50236100c068859f02ca101423385793152243448788f710d623c48f7817305c7563cb66954b23ee027c07b869b05c505ce19c8361182605cc60882f1072230220b9c4af0a5e05cc07b82a71811119e2da811b06720d846768c150af6256c48788f108ce0bc465f8391852a03a4b33878b07221392233cce92dae0bc43ac80e9197d10160688b5516b22c9c3b989853151100e59b8b5516b22c9c41e8b4c871302dc00b826316850c965ab8ccb16890a465a7853316b50a3eb6e8b4e802f02dc00b8b4683d3107c069c5b3252502de05b80170712034cbe48b5e81a70e242da80b7002e034c1928b2916be2c345b7801902362dc4a478b6703d22db4115c83d16c907a608d8b7116522c34199877310022d942d085bd121e21ac8f798c72d9a20341b9809f03fe03dc34d87592ea2591c99a83a5074e121c87c8e7321e1034e1c485b5016e005c17f8b290ee62d7c586898904560794199838b294e21e40a0811b01a22d74066879916e2167c4ad8357024a1b743fd890d121e218c44788f710d647bc148828f0a0a631caa580a1014a07f434f86a903d2034a1c4c0b7064a2dcc3b9835b0e010dde3b18c1c86eb1efcbc94373b19647dc5fc4325816e005c17fc16516bd0b3e0ec8e89303109b679681391e3909161be8fd72bd507ae2b5824482e704943d1850082930644c2b412fab1e552c04f8ab6816f05cc05b8149166e04bc19c8e3103d509162c8891309e507c65918b09162e30e458f4149803250cc2da811b02ca04bc19c8801019a1b7413181492ab61a4cba392932d360b3cc28833904ce09140f8826d05fe268406342ff97922f2ca478bc085cb127c33b42cf967a2c2459a948f167d09b63b98b3b17062fbc58f8bc703ca0cd41ab87fb028216842de890d2cba243a0a4c3910d2a0d72097c389003216dc1c585b510f203341b7972f10fe565c1338799294e059419c88011c6e556c34a869306420a5c0a4812e848b2c5c5918b1f06ee2c220f8cbc117a62cd41bb8bd682931e0cbe982c7316a4cc41ba412f81a20524c2898a9024a04ba0a4cb8717062cac1928b7a825f243448788f723de56dc58c8bd3166a24145eb40b782e6005c09785b702da0d0c05b8149166e07ae1b780cd2866556c32581eb11d105262db816d016e0a24a9d83430b6a0dbc06694332ab6192c34a88e91fce001c2cc850b229d02de2db816d016e05242b180188293167c0a285b510022e6c5968b99003215e419a98a9080624344878b9111ee47bc04995e9021e632c5ba87590291054e2cf8d7d1afe054c00c8579190662a419a890d121e100c47b91ef1af2632c04995e9021e1d6469a8149af9a1e8c092961c816f16dc0b6814501a2280c0038953016e61b40f885a1029107c617f8d7c816f59642da88012bd20dcc94980b70f1628320a9c59f1afa35fc00c85792c42575c2de80f70d7235e20a4c5bd121e47bc5cd8b2d17325c145c8412f82e6005c0a985b702da2e3c09781f1091a052449e826d04ce0912136c18903b203349c189be848b2e5c5c880190dc6122c390826d0182588434d82e483e3054c5c782452a762e6c5968325172d04be2db816d02a609142da836f01a2254c3868007140622044fd87b7051254ecb2c8599127a1b54167812f02b617dc05e909303e210ac381846508ce5b0c255840503bd1c360688a0316e9054e2db95dd02da24f41a1875f0f0219d42f185e12bba39342da967903221e4c3868cc1057e054c0ec81dd0a8a5a94b5d96132b9e5f6490f473b8f462e222b7c79d184d05ce0b980170add1b9e0ad90ec8adf1cec2b786e70e760064b89835b0eae1dcc5598b1e8eaf059439dcb9d0dce24245c885750ead1b9e373873b173615e43abc35b224e1bbc5c7473b973a1b9e0b2856f06b61b9c58b46eb8f3a1ea45c246e78dde1dcc89346e5963e2c8c3318b088d734f64297456f82ca2c92219c56f2c31109e3d18d6682e7005c0b980bb084e15ec512857b173a5c4c5f886e30916477c487886b2e262fc42199587168110ce13580c70e422bf45ec4427884e10cc1318b9c8d6b0ce4bc74427884e10ce1ad86ef0af6449a213c5a10af62fdc5f88337107a122c8ef925f1682243c34d886b23de563cb66880b013e03dc171c7592a2905ce05d80170d6a05ccb898b8e82e72f34217835b0b461ff42bd8141224e625c2de86e70dd6243c43591ef02e6254c4d58bcb16660cdc2b487b12b1e5b3440586a9014203e43a188ed11d6227421382e282e715ec1ad91270dd61b9cc4b870b0f4a2f2c21985a30af616f448791ef224e1ff40a083370ad2202c0b989328d6b2f341ad857b1bee449a140c2810b7517be3c1811888670d6c3fe81e5066615ec0a0895b224e625c2b4890d121e246437387a90d52227c4358173086603940a545338b461ec227acdb70f46354a122c34506de1df435c8815019a605439d41458eae0512121c12721d9035e1768d5a81a7090c122817101ad005e069801709e9034e06980170927) (ReplayFast.packedGroup 6 0x92406f80dd000e13dc1b585b70a8e3b8c03b9659140101de2db80010546005c13d816c80c70064000800709ee0a8c00b836b0b6e018c066943304961bf44748343067205b2031c001000e167c27b82a3002e0dac2db86730b325d2c13a89f70fa6056448495e9021e614c031816321da159405e81af00ee498c5d491cb078a267c63a8d3f1f46350a03bc36b02c615942a5807d073a0fd41e384f3146e1e2c91a89bd2c61018e00384f7000219cc1a182a3002e5d2c4fb81b90fa6056408795e90b6e03c47b291cb20fe0f14015806323522ea425b970900ed018e26084ab08aa12dc8bc970900c610640e890f881e3001c27b80010ce60d0c15180172e9627dc0dc815f0fa60564c29810f098210bc2db854b07aa0e7412280f104aa105c92e818884ab07442ae82c303d710a42694189868627dc0dc810f121209d41b584172e1201e414b80f324c227b49bc862d2e8206220dcc1cf2d1106261ea81891ed23c747b78f491eb61c5c1934189827a3f7402a908b20b6411c937908481e30a8c26084f70b6e152c1ea839d048a047408795e90b320d0c2cf847f0ada1124afd85c10ae2134c48684ad058223dc28080f103123c747a487df1ee5062609e90872112416c823860d14750566ba59659085e13dc2db8547203a056485f85d5078a06240a88e9c8313051c7e3894512fe01bc7b241599dc65d2c2cc8343085e0a8c0ac815103121124226907f22f200e41e28a2d238a183497588c1107e63ec0c28a9e8313057cb5d970d058105661a1822f02b2248c0d7848682970ccc2bd814a82a7078c084850b16f503662e0890d121e47b48f780d90af22034aa582fb066a300ca368c0481b3170448691ed17ee51245c340779eca465423398fd1c51007e03b848680030064151801709ca000400384f70b6e007c9e98256803f0a8c00b84e50002037c06e800709ee16dc00f816d13ee59643e9878f21da151c57185d5239649746ce8fd7133e46fc8e387151705007e0ad80018546005c00384f70b6e19cc1a180d900021654af4810f02a620042da80cd2866487c2ce801f0df61bf4b058e350faa24e43bb81ea82a719cc00095e90546005c06c800709ee0dac2db87d302a643b424685f700fa02f405584a9237242ec27d918c80fb06bc043807c82a7000400384f70546005c33980d90fa6614c08795e906860dac29981531c6a079c934818904b608944c082c482a70a8c00b836b0ce60d0c00384f701b214cc9bc80010fa6614c0a984f70b6e123433784b7073a1574b52841882a70a8c00084c1000e13dc2db854b07aa0e74122842f002e0dac339834301b214cc9bc87d330a6043c24681530371091618180631d61054e151801706d60d0c9bc800709ee16dc2a5855d073a0f54aeb84e502be043caf485951212130419284172d4a03cc2b884f3145a1e2c0bb862d03620954122815309162e0c1768b9682a7001c0a98b3304de2f1a122d1b322de46bc1229120864b57a422484d326490956804901f20423f7438c9400848b181c1c341b9845e0a8c89e9137209a018c01c90df072a064445b81770e0e06c4a1b910e80030a8c00b867301b20d0c00384f706d616dc2a38ae303724074771815f0a6600049bc8321019a50cc12286fd04aa582c8ca912b078a4d2423384a90b320c9449c43c58b6e0f546cd98de864b10bc8ca8ee3203a051c9a484670ada11247b2897f1f8d0366ae989f6800300641518017000e13dc33984e50b6e151c0dc836b0a6603640af8343045e12348ca82ef09560f5400042ef800e13dc2db85471dc6119c0a983251791000627b85b70a8e1f4c8e5863d1dc6407423f85c1121a243c8f691ef0ada3d9417783c500025d7c4ee456d8b3255f4b52815901e6482206cc36b06864de47719697045e166ca6f94a50ff215b4b86862d091a0362339c2a3002e184627298348bef13dc2db85f68bab13dc2db85470ba91576339867f02ed095e1b58257019906e61b584f7243e12340b1855d068616dc2a390bf232a13ec8e587d31fe20a54a7f825f26f206ec0dc856d1246593a246d25d091a097a2fbc54b0bab42fc8ca84fb239516862d0983481b3465480e844b089e111cc798fc708ce023c06c4257a866095c37e88e88b430ce415196a3002d167618d82950b390bbe5cb8bed05de2e0a2cbc339140e0d7470d4563836219cc0ef453386362e4a297d58f318e2cfa293c0df01ba0dac0f0852703bd142e2458b82800f142c003452784a6063c503450b8546005c272c339247d123612d922d245619344de4487a03a3f1c8e5912b14a6023c02f863f03574d0c0d54467a03a465423691a8848b01e412240078546005c2db80d1000e10cc0b641e383c62fc2219c36b13f659643c7974b0ba910162f285e10fb1100e53f8f2687231afc3a04389a6fe05da193c03930f10c965e590e517990a4692d8526851f15e42ba8dc282e75c4c00c40b7868a59c200bc0b71686005c1c480b7051e02ec0b98dfb06722d6c5aa8b590af20a445938b3702ca034458598a90212243c3088b44852337ec5ac85790cc60cd44b0884711ae0594585814b31520c9c148428f8032005c1c480b702e60e2c2da811b01a2167c43c87b50f324ae40b294a716aa2c2c5a28b5912b604943d8890d121e2d3c47b91ef0b22140433184ad164e392c381417382e6))) (q (ReplayFast.packedGroup 6 0xbcc61b4223802e088c115830b8af202ac28c95af16490c160558e1f01750b9608082e48447088c11580ab002e2fdc592877302e654345f8886b121e477c5e6422b82ca088e00b80ab05e62e720f8c5790b461be2060c579179502ae11580ab2b3e005a055c00104562db40f880ab0456046c18283470732006406085b503ce0db44009433019a5f2c3a9881904a2088a055c30500322c6c055822b092502ae055822b16bd0c16115801685cb15d466684af160108ae179822b015616d4a53828d85d22dd2115c2f705e602ac5cc41f1b06a02ae05597d103e102ae185800101560a345b6811b965208ac5b840ab8b6a0a8c14685b705ca046cb94898b015612a40028cb285cb07c4be8828d060a0e2c0b295dd01a20b944428b09162e20f45914305860a2cf45f98bed107a2f22182c165060a0cbcbbb98b7066907c60f8830b93ea00620f8c01703e20e2c0b295dd061603420f8c375051a005c1be895302ca0cbc1c381f116150e1ea86977710e62cf44b1866286fb22144f0816516410dd600b828d060b2fbc0b28b23060a27ca19ac9b9297d0cbe58f977717d90a360b2828d2b3e57741c580d1002e0c2e4428c0e851b05ccacf8017051a0bdc590428dab3e005c0a0832f110a03444a992cd2a1a211c19a8b85051a2d5c5f98b3d06ae1fec185433585ee005a193c13106e90c9632482e0863714d494987f1085212ea181c73b17e90c06c0897ca85df561c59642e585d22e0a119d59f2bba24f43af86750b6a4b2406686f12866192c1438df12e06077c7448233081e1fd43fb86270da10b1e1748d38858b09e491942b98cf20e42159c6c90d6e25da14cc00924d508ce39e87410de208ca14bce33051f03f40808c3084db0df4a1942658ab211d2087c10f18ae1e8c61542618b3e2a142ba876727b25fa212dc5910be9095e2c096d684ab1afc172424d8b4e5322125c5e509b50926a3a845e837f16a43744037806e06fa122cb0d116a2c82106c3b51ac5080e10181fd9f4e07f47cc4203a1ea35548a441fb807205bc262923683df46ac8b2843b1f7106f6614948d184906e60548b2a83631dfc06641998ee62c9458f8b1716421e740a94193a0d607ec82441919bee1bbc3e0418987262d1a0a9c48b0dbe207a088c53b16c9043e3d4856e8217134422c410586022eca06bd7571441024e1998203318d007e7a884fb1ee9001e224844f0e6d00061518017012609f415180170002001c3c182c701ae0004151801701262af4003836b0b6e05b41a19711003e0c6cb0740938032000400387830b6e19cc08795cd09562ea404982c3039e064a06bc6e70f1d024e00082a3002e001c33996592e0e024c087878306d63304b88810b0f1e0c6c29996db02b102f62c9867a800f001c00c407787be463a003c00100ee37ec151801706d616dc341827d020a00b406b84332cb21514088808b01be02f40d781d90322001c3fb4111acb20dacaea81e103be06c40d7810b000f1dc415c8006820b0a8c00b807704fa00042db8105010e022406b810b0ee203c2085ccc113b6289a082c27d0d060dacbc595d50ac607840d7804f031e2afc1a185272e96286c51387711385035e151801700ee2af4c1a4077800201dc151801706d658ac06688190cfa1e0472685b50b6e13940c896790fee05b408581050a8a28a4b1b981280ef0a8c00b800100ee184414a836b0686278c9bc891681671fac16140778546005c2db84e500ee079c13a95f5241d01de0008dfb0546005c2db8673068610ccb2c80b300ee1a1c338867d0a8a0ebc3f887d905322ae4c0e82c080ef0a8c00b86732cb202cc660878f2e96289c0d780011bf6139421980d10b3e16641a1842f06d616dc3fb87ef0a8a1e641ea808703be3f94132831b058203dc9c68153023a01dc2e085bd0222122c14740778546005c272859f121a23dc28085512b6e24444328147027e04440c4807714aa035a0c4d02312fe3f3a059c0b30ce505261fe865681670a8c00b8433000237ec3ac84e5016603442cf85bd121e47bc0a482ed15be2e0c1068d6682b33344136415386d6058c03e856707ea0fbc230414996ea04245ce4111970604241768d8c80ef35e436f8d8680c7063cb4c40078566270a000c2a3002e000413e80070031007e636834300c6096c13086f3112a1e2c3c940078b420d0c1518017000e13dc2db801f0126151c7718902803f001c27b82a3002e0004acf87d30b420d0c1b5801f30a603c401683ed0bee056c2998c6d13860cf43c5867900ed007e00384f70546005c000959f0fa6007c0ad85d527920fb424f866a803f0a8c00b8001000e168427b959f0fa631b42db8547003e1754b5683ed010e498200fc2a3002e5d2c00384f70b6e151c77180012b3e1f4c05b8165068608bc0af801f00d615b493082ee803f63ec0a8801f124503c624f866b067a0b945e740d983de098205ec6f7037901de0c8977480c70c6c0a489bc80030064151801700c6037c03b80012bd21b9c05e400180ee16dc06c816d00020a8c00b80630492037c06e800709ee0dac19c8ee30b2e281c85f81111d3903662db816d0546005c1b5800100c6092419c960f04ee01dc4848251019a0934003815b21da37643c78111033203640a98eae81b313dc3e985b70a9611fc20683f501b2195c34d838880ef0a8c00b800100c6) (q (ReplayFast.packedGroup 6 0x6f6000849a8377000424c419980022f420c6c00116d5062e0008b388313000458e417d80022f120b9c00117cd054e0008bea829700045d3412b80f201ac20b40c58836046c20b40479172263cbe2804704ea03140c58227035a4d9430b8e888227414406ed06907b24172062c275008e079cbe281ad06ca03142ff8a9301ba0874b4540c19626030458a40dd91720374089411b8a7a508a089c275008e089c0c597c5018a17fc14e89c0818b1b040c640478b7222e4023821b04ea06b4c0681d68183120458b40479172024413a81e70226030411280470189030636080c0822709d4be288b9035a079c0488d312f764c64aa9823f03164d9430b81da8223471c7f891ca821b200c40281768197032c06f41098b1a259206fc36d2861032e4d794c6817f1abc05f91a507ca45c205fc3e9312502f60008b95167209a45a940bb8e922d62055c00117d100660008b94802f1bac1814001800204340888337100e15ec05f85a30212006405e801701562ca405d87b116ce164406580d10b7a15a4487869b10d647bc42a852f02960dcc5b7809f01ee1d64a7a975116ba0e9c09595188197006408680bf0b4604443d88b67015602ec0848b29066e201c2bd80cb002e037c13f80bd09ee256c2b4890f0d3621ac8f78b650a5e052c7278373013e03dc3ac96472ea22d841f693350419044606f80cb003205cc5b8410981be032c57680168197043406f80cb100e00645b6820b0235032e00c8b7101be032cc0085930ffe02fc2d1810d0af600645b68b6f29ea2d742de890d11b6042406884b32a3216cc2b8811103762d92084c0190f3a054c5b240cb821a032c05f85a300321ec45b340cb821a15ec05f85a30032005c05585bd121a243c8f6886b11e202ec06f80cb02fa254c084811282fb15ec05f85a30b7a243c43580191652031c5b340cb9a5634bc69380cb2db9044e90a817d0eb2095c67b410d803202f458640bf821a00660de85a32b6206f42d180bf0312066405e801701be078c2bc83310ad216f434d890f23de202c3ac81f112a6034400c84b30b22088c29a96ff31b213ac99a804d0226006c061822b06b256743cc980284572fec13d82028447168c0f185790b7a243c8f788b5017a0ba461341f1831206640de81e30af2168c2de890d23da02f4a248b0e83c702f43e641bd831202f418581e2833302fc0c4819903e222140de420b802e254c13b833b0e9e256a0f8c57b041607c4055977717e9082e2bd81e303e3168cad741e381562fda0ccc0df03c6082c1988189033215a40f885790b4616f448791ef017a005c46c86e483e31a6c0f8420b83c615e40cc85a30b7a243c8f780bd048907c605580bb0172005a0f1c189017a2c8a0dec52d01a1066605e80ab164902e672c80b8831302fc0c485a30332037cad89801017a1dcc3b741998312168cad881988377033c20f81ba833302fc06f98010312168c2c987ff017a1dcc2de8173121a2c7c46d819901a212cc2d995190ae22c5c067841f091606ee36f8478833302f405581988313062405580df13e605cc0f14189817e02f40558189015602f41154189b0020bdc62b417d8ffe1b3c05c40bf8312168cad880bd02fa61440c485a30b7a243c8f780bf05d206f205fc0bd02fa61440c485a30b7a243c435950d017a2c640be80bf01a202f40c4801717460bdc1058c54817f02f40be818905e606ec58c40b986ca079c19d88c5064202fc05c829b0f1e291401241bb817a61442d185bd121a23dc8f68017174612bc61a89b329365e120c4c17d015613a20bec0df067e48fc00b40dfb06a02f606f80bd05da05f205ec0df017a0004249417d802e05f405e800111b22d720bec0bd000205f40c48b2882fb02f40008b6d02fa037c3338b64831302f40008b6d02fa037c05580bb002e26d45b88b650af229420bec0bd000204360558b7281bf02f400082fe817b0bcc0b280bd0376005c06f81f117320ba446c8b7481bf02f419881bb0ad21a6c05580bb002e2e5c3518b2d068e177a05ec0bd01be0c1416340df802e02f406f88d905ee363a06fc0ab0176387c05ec18901be043405580bb17362dd4068834b017a0bac5cc410d81be06ec5cb8b7517220d642ba8ad5224d037e0c481bb000202ac05d801717360344a8c80df01ba088c086817d025704ac3c74223815602ec111820b01a1088e055859917362e5c06894df294a16cca0594f30d922e3c37f8177256a111c3a6418985d22dd405580bb002e088c5cd834b021a1e144fc92bb0d6e17ec0c44223800202ac05d8017172209841728b990eb22e6c4da85bf1cea1b2435b85fb035a06243488d0b19e106ee0b280ab173906264c78af7299d03060f38365152617fc13c81e706ca2a4c16281bb18b61acc1124017818215ec11185a32b5e005a060c18901822c2a0c4c1650182005c1798b468183088c00b80c10b461dcc2de890d121e47b443594572a1a2c5a060c1650182088c00b818912d221aca8682f316210626179818881830cbc11185a3002e0cd41ba895306fa16f42bc80c11736148c59f437d860a0cba1bac335315215e418282f317350cd648691ed28ae0bcc5c7432f86ea088c1ad801701560cbc526896910d6543419a437582ca02ac111835b002e0cbc526896f11ae0bcc5c78d61172d0cd63b98a5f163d0cbe3778df68457) (ReplayFast.packedGroup 6 0x2aa0a6c1890126063407e85b5014227d44c581e3000a05f4254848520e5024e0a681990312003c049820d06fa054c22680a1052a0ce40af948512d22424a3280aa82bf09ec534414d812608340a9844d0142003c0b980b912d2521413d82f714d2063205cc18901fe1604007817310d623c48f7944b015605343ff81890b0213041b0800f06ba02e43ac920701a25464562983304a64f6a05cc295067e1ffc1b08dfd2eb24b4408a8dd909ba194c05c87cf0be606b4a348bde8173546416b89d0812710cc007c16d0172024c007818902be0634be48153089a0d84050820d033a03442d9819f17ba02aa0cfc84104160cec2c38337290a488c4b481e310d647bca3295a910160c740cc875906350676420820b0dc25cdc18389690332600414080aa82bf024c24340b9801e067c0b6409382da003c0c495dd0706054c050844d012602ac0af819d12d252141058a7b031a03f4492869b01720a6a0cec86b0b765dcc0c6415f87060284aee815301560cdc2c3844d04f652144b4886b23de202c3ac8119029b51540c64093801e0d9c5ee400f812607ac055800f029a09ecbd5414d81260534050818b003257740af8152801f024c0f580ab2bba054c226814d014206240c58333001e08c400c400fabba054c370835b04d607943fe836706660504c0081991cb65b740f18869001e223c44f87bd033907ae049814d0142062c0c481eb041657740a9844d254652120f5c18b029a02840498189081e054c0be890512ae47b4baf922100321e64bc24093841a0a741068093069e0d441ab801904f65cba0afc66702f9024e106814d014206240c583330282057c0a9880106de07ac0f18dfb01561fec2c397a90d46006419c972f019a099c13d822f03ca024c04f86d52be210a434a97d30642066414588712b5107ae0a680a103160c0c0c4415f829a02840c5818902be02ac0b683611bf6078cb978e5b04f5057e3518905159a24944ab81e301ee03fc8f68199289209c20a6c16d031608cc0a9818902820d842338799058a098c0c688d9050e1a0cbc78e3f041605343f787f5061e0c4c055835b040a03443ac978305be078c0da8aff02be06640f58992858b0d8435a82c488cf119c1058abd031a2364243c2e90419119e1b0823302a611340c4835b050e38fcb9780ab031a5dcc43491ed08ce2092119c23302d911e6a2b817c88cf1bbc0be445faee248a4407445d80ea3f5a126c587049905d60ba801905da0832226c5a902f905260e48148889310b4287430981360c8206bc34b0612387c60c80d6888f075c0ec8d0b1c8d05d60ba80aa86030c04190417581420b144848199041a05940a2818902a6067c0c580c710d223dc0ba80d111a610ce1788172884f24746f58024881f08bc0b6827b2bba29a41bec17305ee063216bc25305ad01dec23807706fa3d32206c79d084d0b8e17183e307ba4282205cc550ece31421fac5e509610f1e21b8ff3282e06f21dec3bd11b90a5e31d93d4851f0a5c1478c16878b2c445c8948f17350ef61bd804d23e502965b680fd014906de82f83bd20e906860d081b70e1e1c4c8e643bd87b2414a1cec66d15ad0e661cc839d235a0f5c8be439d87ba0f648b64399a316457c1f1919885ff018c8f840dd85fe03748288139214503761ec83e301ba04e4854435f877a0d7a1cac3bd28490e4e2c380a904990e462d5853916050e2e8618f69026e42121bec3dd1eb909a602a846d219e09a203bc3e900ed09a61ef826886a70ff4a0941e783ce2b0c55685fc85c742cc85683d72149046e08d9288849b1a847128a6483cf2b0c0f383e507ae3d3a0f3cf4507be456a0d0d1d5239e1c5c8da40cb879651643268886814f0934a3640a596da040462640a183ce02845f78169172e0be45f68a1308b902860f38393014e22b4050976b16d9028605388ad23de21ac45591ed07160df45cb832b0ff6271415182e316760e4458f81410b0e563cb6691f72a96029405081f701ee182c727869f178e06840658bf106aa16a4431882110461d1c31b8833127e03fc3b540cb87162fb40f396790195068645591ed115a0e2c5f6837d172e0cac3fd81e716aa0a241a9945710c62fc40728747155224f45c181a1221d0e4e0b38b1e85c7029c45691ef10d60e441718b1e8723059c0f340a787162fb41be8b9703ce0e445f88aa9014d0e461be8b97014e0df45cb835530fa099c1c58bed03ce0bcc5b6816713b22c7c06885a707221e64410896923da16ec0328b3a87230a541b3929d114206d4a9d83472cca04321c5c37d05f22e5a1c3c58d15b10df60b481e686eb4cfc90f8373a77a01e49cb95ea868f0a541b383410232599cb3287710bf6247c5114335a22a45d4120900686633d8479a82411e1d053e07f814e865f0d545ed430b8a8612745814305a8661ebc066864b16fe1d7a126c8fd04990c0e211817c84f709ec0b4820a85ff42cc09c906885cb421409c90c2858f447484d84fb22650af618e804f05790b16106829d85d2063214dc1e701561a840f1427f8a4605f213bc17305f20062134c46d03e1098630d86210e8109160558925031108fe350892484570c3cb6042258816010c1d7421d87ca0872000c0010929088e00087ac843b0004aa7421b800243f2106c0011701082e0008b5283e3000424b41e780022f920f1c001176d))))) (q (q (q (ReplayFast.packedGroup 6 0x6320bec4af0a8105d69eb97cc82e704c426c9518829b1d8cb5c414ba49e001208bc117171605a40a54117829a045c5d7414d82960bb45bb82f915522eaa08bc117029a0d540a58173165e2e842d4882123da01949d4417397420534597852316921e6417682f316ee22845b04117822e2eb20b6c6c7145d05361798b6105f22eac01682ed068e2dda08bc14b28120dc417981171426344468193a90092284c5b696df10d247b4baf8d0e822f284c0249481022e2ebc0a68b6d18d2340c3338d0e829b0bcc5c5414981fe5bd4b6e41138a7e13c206ec55f31b5035e1e585ed0bd649dc009801515a50126403870b01ae05d40b380dd100e1c2c06b81750d06173c06e81490226012467c80dd100e1c2c06b81750fee1fd49b78a1328ea1ccc2f486532f050526403870b01ae05d43bd853f2de61cbc3fb41138d06044c06e88070e16035c0ba8a130b9e16bc25184a128ea163402487f526de1fdc3dd87790bd205dc1d4924d06221a642b58291029207740cd80092caa49d40c44149800a0324a208915030e06dcaa18f851f223e347c18f771f8618341cb411381ba201c38580d702ea284c2e7858d060a16bc25194750226245434187f526de1fdc56897830e6649341868cb502c5044e06e88070e16035c0ba8a13000a173c2c68305094251d425180490d061fd49b7840528b22b441d4988102fa100c0ad818881bb201c38580d702ea16347f480dd029a201c38580d702ea14fc2a180490d061cdc34d8391049229f413e94751426059c0688005029205b40c3875902264cec3f740dd80921b0c06e8736829b201c38580d702ea14fc2a1804907526114b768fe2822705fc08940d78d06035c0b986c30d8a059c1b1814d02d21af435885fb0d361fd43f785390eb2034446c816d82da6334588416d82f20bcc0b68b6282f32e4457f8b5e82db0bcc5a181a9165105265898b8b165e2e7c0d48b4881af024c0b6836302e61b1406b85f10cd2538c2df86bd0d6217ec0248327036a1fd422381dd029215120b9c17328ea0e0cb704173a94a01240b9971301ba1cdc250816c82e705e40b9924c82f306740bc815f0ef20c3c18681770bf606d416e419d833a05ce2c68172833b5294a5d816d009249342f186830e6e5294b79836309460ea42e786ed0f7e638c0028187019206dcaa18f8a83130014064869731022664aa18f831eee252c7c341798eda25042af881281bb19a433a804914e659c43b683110711012602480dd02e7529400740dd900e1c2c02481750e4e5eac362836302da16fc06b85f10c9e111a06cc69d2bf101260b9858d1fd2012439187eb1fc50126024853f0a8629cc7f198450e4e1ac435e8a1329be00140b98391054a06241f680d903ce32d40bc80d1024a03745ae80c101fa05fe0bf906107ae41520bfc3dd02fd05e6171817881b3150c0248fe30e4e05cc1c8818907da1af42ff86f70d620a942c68817061a14fc5398a1329be0014a3a87ff133205f416790d1035e0674aff81350b5e036449c96a0833b409c81690312056086c7ea418980923f8c35e86b10b1a205c186830f0e4e284ca3a82cf0c9e261c2ec870882fb2ddc09280d082f342cc85183d92151012629f854302e60e44a3a8a130b1a1de43b687e727e205e44e78727000a4934187830d02fa034402481c925ea0b741cc8cb5031229dc231418981ba030417184fb024a2d7407e906102ff0f8c827404983ce4cd4024417d8b1a1c9ca3a817d266a4d34024c91b075201242328693112a07720bec58d0e4e49344e7947502fa170c2318895148262d49cf81dc82fb266400294752a8603247c78f891f0a10d45cf417b887610e4828417982e61db43bc947514263a3c3a08895059d05ce403870b02f205d42e78725294a201c385817902ea1284a3a84a331aa550c2c6924d061a5bcc0b987790752565c394817b27e250bc9cb85ab00f2058a0bdc005030e06da0bcc1730eda1de439294a52de6565c394872d0ffe05e42c684a128ea128c92698d507520c3c186954302fa05ec3fa97830f7e17ec0d986933102022c00694b1126905ee29c817a82fb4fc4a17951882f717143f382dd05be2254349895482f31c94a52872d2f5605b20b9c72502bf5294b048fe302d9045e08b8aa916ee05e450982e91a05053629f87ec822f2aa41768b7681b310b434980d881d30eb4c4a83aa8173246c312817b09ae10a41d6409382ca003e0b681890172003c0b980932eee0632049c0930e1602ac0ba833f022d02e60498e3701d20ce4049800f02e6062405c814d052a231cba182bd2f3a039c055948f0332090c0c78024829b02e40a9844d0ffa03a419c80930e16003c0b98189028208340ba8359288e201c2c3833712d225c443591ef1016552c3ac88410582062c145852f03ee229a05cc20b001e05cc0a9847912d20ce40c480b928ca0a540af40b981261c2c0558175121202e40cc40e98672024c0c480f701d2054cbb4969b04160a1423c818b12d20ccc43596cd2dba02ac484819881d338dc049c00f02e6024c0a680e9046e057a074c189001e053405580e901ee1394050817302fa0a9c0af417d84160cdc0c581e504d62414351895f111a08040bf815f0672231a074c0ab029a062400780a102e60914b2b86a30eb2062c074815f85e208320a6c189001e05cc0c6814d2eee) (q (ReplayFast.packedGroup 6 0xfde0b3801887d720042da857087cf16240458e1b0a62275a1ebc58b098d0d961b283d7232e0a1c8d543d7857a0a5c8c34365a2f6457414e916685ef0bdc60b4271887607f60ff83e682eb0f5c7ac403d82ea00f430d867f003207f40e6926d046b0d948b741fd807a05d433c867f0cfa1874878861b0c321784300916f2242635c01d818510ea1c1c0fe83eb019a4e841179437231a4fa499d838283fb1c1c30c91b70c2e46cc30e90f102de178430092bf236a18ec34582711066404c3a1933d23724634c7f8a0e807b00642e783f703aa07f45518679014208d48a78711238e00f49d041fd8032173c00c83f702d2185c30c8fe30cfe19e425382350cfa075430e861b229e54ec01e89fd239207f459e8b3f0ec62cd201ec3f70cfe00f4970801902d20754261867d2f0e0d7a11ac6170c32475c33c861707ee07540e68405225e4544117823527424752202c67f0c2e186c30e83f7039a17849f4912f230246748838405286d0fde00c85cf0cfe102c936861b07ed102e33c85e10cfa19fc2298e1d0c36100c33c85e10cfa19fc2298e1d277e173cb564405807622ca1cdc03b0735100e2e783f7940a27fc1f8c29b23290cf631f833c8783019c1e043eda2c63d4c14d918287af0f5c8b4435d86ba44e21f5c88701be4e820bac67902ea02821f4c2bf1edd0f9e7028c8087cb1e7427a41758cfe0b5c0d98bb10cfe0b5c33e8175171e0b5c17ec2f9179105d633f867d05ae185c30d847f00322f24071842b08c61d9451b83e5005a18640b58b172eee523c5b28bc105fa05d21f2c0190cfe0b5c30b86191fc62f2a1f1c73f08ba039a1f0c6a526660f7e2f08397002649d21eec84b01090f6e8b78f5b05be46ba1ecd0b3057e42921ebc29b057e46221eac3d324ba0b721e8d45927e23c8c81a43c7878e0a1c1528f48878f3d4415f9160877f4fc4a2c882e876f102c61043b5a2e60b7c8dd4399a8460fc40ee4309861215c21cbc5e3074a10b2195c32b10550e461f793f701d20f421c7cc5101fa0e2669580ff18410e1e7dd91670156110a0cec19d16110e168df828123510e0e8bc91a9057e3d921bec19f03190dd61a8961086033d9418082a7237d0d967ad829b23190d8e3a597dc86c311149994301a31a173c8ca4275869a0c0202ec27500b9092e2a195a280bb22e412581ad131e5ecc744867100b90d7679d829b22690d6e8a39135052e44e21a8c4a300310d3e1aa8576843b1c6c10e434b855241ba14ccfc11f5e0a5c7da41d7a80661bc14c81d6869310c4124434789221bc41c2422b807a0104115434581ba365219fc08527820c4219ec02105a2253a19dc8df03e10ce60a8975a866700241d74201894608020a7cb59169e2c2c5ab8b4b029e2c9a196c15301c10bae5dd8b3d0d562fca159c54314dd080629b8d5e82f34eb4178410384022e34c0a810301a20ccc260834b068a05e4588420182060344100834b068a0d245888b5f065a2cb2100c01906de2542081c1032e522c42081c019259a2dd4081858d09821f6c17594330e960acc10042eb971a50cc00c92cd16ea040c2c684c10fb61d2c175820184021e1c42e42eb8e961f1c00c88110d9617a421f8b2d0142396c5a3410384922d7c08180d1259a0bac5ba41038032163440b8349165a16b4186882b29be2c441248b5f1026040c17580a916ea174c5c643338eb21d9c3b18b5f04922e6a195c79710590c9e2c485d6817316ac05c9466810b0f54042431b87aa1972188c3d50cc107c61ea81f0837b0f540de41bb87aa06ea183c3d527a10c161ea92ea86070f541df42f187aa4c32171c3d50cc9045e1f581168107020c08b42df87ce045a16bc489022d0b162408116857f0f9408b42bd87c6045a040c081022d0a9e1f08116854b0f7c08b429d87ba045a14dc3db022d0a5e1ec8116850f0f5c08b4285876e045a140c3e9022d09fe32d811684f70d9c213426987be09a213bc3e3078d032e72680ca843b00bc10e40a786aa029a138c05f052d09ae1fb8374849717cc12542638a3a2baa129c3130579089630d822484930e1c00c424589fa006211bca13003108ce2c384a48463043449c417ba0d605ec7c4421ba826618405f420d8c361a9205cc5890b56292425991f30ca213b493a80090171082e23d855708ed08169a884b3129908069268521102506460c880a080f716c42b8401d8caa01ec00e415782ae03220fbd555161907ae56081e785e6124a0f2cbbb05f22e320c8c1911bee1b8c5ad41e3a81610b20dbd4f324e902fe05f841d022d06ce2478116835f163400c414ba94a052a0d4c02f0c0e0f9ca168084833f0ed408b419d81fa03fc637419b84c20ec20ccc01701a105fe35f817f0679062e3359260812705a404941898a6e00620bfc10d2fed0596aff8e1b0185003e007816702ca09da007c00f02d20d7a03bc41b00ee045a03cc0791fad054e2b8809902c5039e20b81e7022d02f6c40811681570e3c08b4019812609dc0c495dd012600640a980e702fe003c0c495ab03320d0c4ec80d103161d643be80ab0afe0cacc35880b017a257447986a68317024c00c815301ce082c0bf8189023209fc0c540e782fe062414a800f06860d949bc89172eb205fc0c4800f06860a5415f804f01ce289c0968d14831b14142aa85028313083404982ed003105fe049801905e6) (ReplayFast.packedGroup 6 0x5ac15881e505c21b0c737418183a643c48ff906b0326183c0c09067269a0d2a150c85b2872060c2179051054241aa155d04d076607540e481cf207a41a482181a70c8241d49a6804325c2420c81886130556486444192832732060401981f51f1a0fdc53b41a7834e0a7415e904e834f4184143905480cf464c2bd8f6303aa4d3c0e681d3229a45dc89490f700ce19042bf88750e0e232c0d3901b045e24522bfd4392ad63f140fa97f28af7464c14d813d22ee083483e45798aba1bfa2bbc6430c2e4e1424592708aeb466c1408f5084775e1c9e3978704760b8218dc31b227d06ae8d48f65054a465208fc7430679035606a811f035503560b8883510be03522b7d75b118515b62ae922c8a5f205c29745698c86119a2b2c4190469158e36895ea8abf3d948df82df22f11576af580df2761155e853828721750e2e03f97c105020e2a0a5c1af02950e4673e839087bf0f7c83445559e4a3c8415e8f2886b754ec144835a8927124c8a3452f8dae074c0ea8d1287bf417414b905084e70b141f680930a8e0344139808b00d60d12139c0dd07da152c048852f26360f7c01f84cb03a643c425181af0fca04c4031834b04e50f7e98d852f07da00fc2a584cb0122074c8788551094606bc3f2813100c60d2c67b82ed1a0d0c9e1d5898d005a12cc26584b10ae20f7c1d686a500120c9a1d5d2a70752138c1d585e12aea01da2a8c0ab22c50b1616280648a97132c25889d68a8f067c8c14545892a150e25284a287db0fb42a18f43050e3d322a1c3ed054a0afc8ac448b89522bec2454541a24646f4120901486970aac1a5453f8186032404a80e28a7b0a5c8df453b837a505cba7432789620c9c0058a0a85af0b5c0504539892a485a29bc065014212145c745358996119c0b48cfc8a67187c92a452d896614b2048c09122c6456414e9170812302448c182972349024614382bd231d00660488018886310c400c4427884e00621ebc3d700310e461c880188a63494400c43e787ce0062184c3090031100e201801885670acc00c4345868a00621a3c3470031092e12580188403080400c452f9b2a0062089c11300310c9e193801886030c0400c452d9f360062293ca050031007600e8018817302e400c415582aa0062291d2530031038e0718018899f133c00c45219152006228cca6f003105b60b6801881bb037400c40e981d200621dec3bd0031046e08d80188a17388400c40cb81960062185c30b003114165818018818b031400c41098212006206fc0df003113be277801888e311c400c438187020062156c2ad0031140e4ff80188a0329d400c44fd94b6006227cc8bd003113d6579801889e7531c00c44f19c020062011c02300310dee1bd801889db2b3c00c44ebb1aa0062274d1f300311396c56801889bb63d400c44dbab46006226cd4790031134ea3a801889a34c7400c44cb8b560062263c5310031131629f8018897714f400c44b78a720062258c589003112ae2a18018895316b400c44a58b5e0062250c4a10031127624e80188947174400c449f8b9a006224dc5cb003112662e48018892f163c00c44958b160062249d13505be3cea11ac235003112462e3801884bf4f2492e825e891f298400c448d88d618e404c448b86da10ca244c10b28fd121e00c858b0c864e0c2e187028353373c3d48d64815302a458840558c6201540d44481853a3aba23dc06f1fad10662e78018836706cc03240bd883202f223cc03b21cd11de00c807708fe0c020b5c16b0031119e01e868888cb1eccbe34397833e42aa19dc67909950c9631080be86373cec15291388607239418d42f59ede46cc152919c85e30d446ea409986760bc2048c09901224962126c4af149506ce0d980a0846b3d944ff82df237d07960b483250d1106fe41b83ad072e4cca0b4c03d2461059e1e3823481470cdca5a895f127623544ab88db23da1a843fd85850282108424286df0b52093491081bf28ae3744a3b88a50e3e11d4051829709f2018406a93a30605019600c8169171a0bd45bc806508ca2efa032c01902d201945c681e505e608dc5b14065803205a45c6835505ea2de40b38b15177a0bcc2c38b6303ca2764068843d0b4e2cc43698065014247b446c8683292660c43cc977d21b50bd600c816905e9119600c8aa90fad1176389862f08a706f44728310888f2f243ce8bcc87370e6c7a8813d0032465483285cf27ee0f1c8c6439ba32a114c8328139215e01ac970939f0082010c7db90ef22c2185491b887d250e006422385cf0982463421b839a88a7465401f93ab27ee130c009806d22c2403c9c8911d1f6e006422985cf233646340ea81d3086e44f442d90ee88a7465400c82bd1ced111e00c85cf231a0af48cd81d3039a111c5d982c51781111e00c85cf231a0af48cd80ab088e05ac58a80ff20ca1136bad93aa888f2e340f282ed05e61fa43f58b791a1a2d8a202c433007a0db49188405104d110e8df9861232910fe3a28093165910ce01e8a82848b0dbc1224431a8ea0124a1241b983722c3a213c2ed05f22dec5548bc887cf01ac1f3441d8c1206020bcc06702f1106e9c486d680bb01740234417833e463a1f8d17907e23d9203ac07501cd103e07381dd1292508a205c9152e46386c90f44058c864e8434443098b1214f427084d109be616a03dc30900f5))) (q (ReplayFast.packedGroup 6 0x8b61a880a9023e008c24b8093040e0d24b62420784f22c42054c3650d0200cc1a884a509b6142c11686511395008e1fb80490126008c2208b9a804702a4049820706a212942858023049609e61768b0e84970bb45be80ff0692595a011c033094a136c03283510a16024c5ba8b1117220cdcb6e886910e647b446d896304c2008c36e86ef06ea09e45a340238b5210841ac803306a2128c2b980dd104a13bc3cc84392f12008a054c24b00ca024c0dc82ed01510d9634080330fe9092e252824a86a75954268854286971fd43de80d8846712c411943498eb21402187c227061d0d0e0219472867b465429e917882670194054c0a91659035e06b8132861f080c21f42dd830a4a2c1884253858a094a14bd1a323720a947ba425384a609860498b8e84a7091c0ce847f00ca129417c8bc90092142c5e58bc1159a03fc59989250d361b320dac3490a6106760ce81b508fe024c29b84a503fa0bf2123c3f7162d07f60198504833b067403241b587ee0284049853700ca06745e58b170d42025c4928b3301fa069e1768b65087a2dea0cec4850141035e25a874b099d02ce1fb8b0c814b12940b1403d857e0af47b440379e920a048bf4033883200dc25b84ab01ae6184019816701ae029401984ab096e01ac65a939f06ce073401e86710a46119454340378066035c0ce84ab0fd2131405989d503a612dc06898610fd61f6c1fb8037027206d40d3905d09f641c20d3c28720c902ce06b819d095619c401e81d30fd6029424a8033098a02ccb1a98a5089a0d0cb07817708520544230419d896e12ac06b98610066059a06bc033095612dc26280d701ce38440fe81390276067493b83f72eb5035e25b8353095600cc04040a58936069c25584b7014a131425280d6834f12ac20c80a5048e12dc0d3803330c20d4c14b813b1bcd091e05284ab1c2108ae85d82bd2185069e25584b7014a00cc1c48353083207f2052c4ab006610640b381a707ee106405284ab098a1a0c22681b31d5d06d60da84fb0272413a0dac13920b1069e2558033083202020d0c0ab22ad05ae70d83f725a1029624d8419006612ac25b84c507ee056c0ae81a125c2248465a844d0082000c0da81a70fd61fa40e681d50d060b740d9830f045605ac1a585210a5e02941c38210834f061c0d341b5895612dc0d08cb525c2010426283f7089a057424d8419006608dc05980631c56094c94e8ae72e1a1dc40e481b513220d94b778d968343106419e803388320e3c25584c50066068409b92f50086130c97085e10bc61884130827d0e6e487c38441a189561314a018247269a0684c5284ab0086130c24892e102c5068601982470956010c970934d098a4bd431084b70956010c26194030832000c90f922b0342022c5b68c1931f1091e0198419071e12ac09b4033898a08949b881590d062aec1fb815b096e12ac262986f1c364dc4a0180b30c3608943f4849b092210641c7867100661c140c881871e3641b415290628067131412386910066543a1dac64326f90e3e25b84c509560cca1c4c4b7095661820ced7c11e2a0af478c4037833a0e2485b902d214643c485c8743099200da1c4c187050e40a20cec187205504062ab90ae814b029408086a3033904061c482a302020e3a19ec4ab02cd0cae8288f170536417217ac49b0ae10a8626380bf093a0a82153c2892a76124a150c4c70abd047e265818909450206040811f050e0af48cd4081a2de02048d741a7834e0f7a14bc2971bda0af46f0429785020afc75141fd8aaa0f6416f8281214506de14a920129725b220d4c4a9065504de0d48575026e0a947b441a9a35e46341538f5a826f0a742ba411fa2de458414e917e81a710e40fe40838d1e1b62040c297231900a620681a88043008401482f480674c0c131856c8043008401483e9236500a620c91c48043047c019808301024604069926d225a46ec708933b218247640108883250606dc2658509098e04dc22d940321023f2487d8fef005218042f0818524ea0a8c60c41b7a3763844860833309c204dc84040d3a302047c019808330c249f4004986f01a61114247411f8066020c8c080e9931a132c1da80e90016002493a888b0bc20ea426b83bc81073b94752861b079902060198f471ece186c32380812aea0eb2040c4950c3637bcc30927d099600241d784c701a61114251403381023d1c7af8083098e272404184c728063cbc30485151e56144c8ec8509096e132c27b8def08b63c1493680331e6e00844419283030a0a8c06a8f6d26d606da06ac7dd023d020e9008f3708320ccc7ab84c509be3db45528f111c224cec9f88f2b23b23dac16887dd048211bc6ab83d119c102060408281083246ca040c2a10102020c14091a701aa132c76b926d224a0cf41da80e920ee002c00481371116127c94790bc876b0f8441b433d899613dc14091a71dae125422284a10ae24e54050851b23b209fc85e833d026e1d0c83b93e32385035690091250c6a3c8c4c68aa527e242f422a901723823f0c120808f01a90cce93b83cb0bc20cca1c8d27707960054c1b42a1850219641da841922cd064e20484e2830301bc021839082d707340e9803d20ba3f64820904921e21904465888325060a847c4939f00d60604828861500763574c7890672732061483581f520de0a8c53b97f30fd6) (q (ReplayFast.packedGroup 6 0x4cc0a980fb28821fd20a9c04124fa0f3c9df856e8267008c01980410265053e10d81338d060242060cbc907ee008c0198041094a136c2858c3b075603042a88c4881cb000c38440d7894a146205cc0b901ae401414d900a81af0a9415f900281733c3478582871e11019e2538041829e1a0c020815309420d440a79525019a10640168067017213a2033c65901a2618406b8067088e067c22140b9894a081405c864502650106250814f02c21cd4397841907ee0104269815f01925404187404186a212840a7820d02c2054c20c804100fe12940728403040a0dec93686470c3239bc15d889082c31a0c0a7415389420d440a783f7008201fc953816102a65d6c93f840282c304f4020415386a2010403f814f0e5e008420c83f709420194829829b0876417c7c58d3124fd053e20c8351008201fc11a835109420104016841900fe11fc074830080830fdc250835100821cd439980930a4e24840e4827d0506245420c816102f2054c0af853102f6053c14c417ba7d2504c08394f282a705841a8815327d2504c6f185ed0bc2041ca8c878d05fe0ac20bcc4a500864b8404583ad02c6004c3128315061a0c641b381bf02df0b04158416186a212843fa87f728820d0c0a9c351067901060208526826704c4bcf4041808210640998351094224841a884a102c2089c397815282670d442508041083204cc0b0c1d325120cf2099c0410832024c250835102c21ca439284eb02662484385820305e646fc8ca90f9083a18cc304928312520be432f4161883201041a884a1124205843978683061d05861a8873902a754b419e414f894210c40a2c2f90265010624f841909420d44936814512420f3c6f18e6b0082053c0b0914f1ff2054a0a7c351282612942508de300164fa42f5842d124201041e78e6b0e72053c2b8851b02c62454117914f02a71c2c7e391bf038643e20a7c4a10ffe0c4c18f8e652a4d05161a8926d09420514944888903b5051624f8419094a12841a881452a4a1cbc135927f277e4cfcc3086470026058ca8c83170632053c9ca842d0be61a0c3e8414fa9ce14a434c84b9073905161a88564827f00cc3f8412d89c6041e263854a81f702fc193807681cb106411a986107e1026e29a82a080f74efc1f84011aa4e54dc3e7400380060334391961306de50cc1fb809b012612a427a880106a203941e982633012004412a86bd0c421b041a6807b0825004625484f528660394131959f0382026c00180cd0e461bc4b09880106a20d1c4bb95ff1c36036451a80110d8e0b3a072c003019a1c8c37a86f12c260dbca19809b012612a427a959f10020d440b1965501ca05dc4bb875101b228d41f1849b2bee0cb2072c0cd0e46584c1b7943307ee567c25488010d7a1b041a69411064209d416982ce8137000c25484f500460d4404d8189019a50ccb09814504da1c8c2998209068e0954310862301ce0b0c06686f107ee00fcaac80ef0036004206cc4590761026e25483510946000c27a809b019a041c37a87230151034e6278d831b9a32946d5829319cd026e278835109da000ca9384a909ea128c06e959f019a584c39193230152188c966829103b102365c88065087e053c5eb82931631000e342800280c32f5417c8b90800703640c484a909ea567c40083f728660dbc001816309365f54b2a81152962054c070806902b1000e1a887410506000a008c4a9100210b417a400382b6000c0968208800712a427a943304c603641b7849b07d60d443a080932b3e070408e87990e6e062413683f7040e034437a86f11002008c3858213085a002c04695ff01364b44164834730820b54300840f064201fc20481cf00060c8c00880611ff63fdc1388f7a80c34ba4030900d20063dfcc1c900a80c34dd432088830e0e4a0c493818506220aa47ed4011a5d20194008806101a64dd43208179110611b4941817b25aa07ba069d2e901ca3e7c88b80d32225039607d8479060e48f407240fb82922c2407280fb03f503967c181ff208900460b7818d11fe210c433813f0552061443a887d250e0044888911b04e23e82008c70700be068c4188011279e08e411e80fb01ca18d41838ea11135084ea1980d906a2567c0e0818904da081c1eb894704f60826049802306bd081e06c818906a21d0439b84a909ea200410383f7316a0324a19826d08d2251c90f80c304c614e2103c3f706a21d0410482170426134c06c81890e6e1bd437884a909ea2004011943306de4d9c0d487530db65f2c0bb84692b9e34c203dc49b00f503661a880930952128c39b959f01b24b3406e829128661bc44bb849709e2008c42b80c9072a3f1a06cc3510e82024c25484a32866125c27884ed0e6e1bd427a802301b20344b0d95f904da0e34268942300ee582c0e495f704f6006c08a82c3040e08b4147821520f508b612682f905e634a2103c093040e0be41798c1e840f0bdc619402386a200cc3408023095213c472683810a16036428040a9ac36250cafc40238a0200cc1a88023094a142c26d80dd2a261a041a54049894a142a011c351004602a408f8497012608b434d82f1040e099c0aa806500922dd41a78b8880930124125826702aa019419b958f0d5621ac456962d05062cb2116c0a906a2047c24b809300460124103822d2cd22e1a116c049012608b4125c2ed1735) (ReplayFast.packedGroup 6 0x36c155405f80b2010c480803100be4d149fb839b018246a202fc0590086022c00a803100be021402c89010062023c01993ca811f03ec8d44085892a00c49b8854280bf123c1fb955880b700c4a0184b100b613842a1405b80b2074c4808031003a603c00e82e5053a014e09c90648063106402c952d00860074480808b002601b4018812d25120eb406881250c4a47148ca912b21f24dd48e488832506060cabc8fc7272241fa018c0590086130c48084192a5a10bc22a8031149e13741d78601238a40747e390f9011e07fc0574031893e126402c8043011601b402984c31202106400e80d1203a11540168125024246548958fc726ea13ec0b8808f1106472c41a8155006241fa02cd6ad08325ab400e80590cb204dc02d80851eb60af47a48659026e00cc02f854909ee144c7ba926d24ea3ce49b580d51ee5021600e82df050245bc99d91b9010a55cc8db40858502017c019854909ee49b406a912080bf123c1e5405b80b2196409b96ad003a178402d82df050245bc7f7838a80b7196409b86510caa19340168f5b1ee23ce47ba82bd0e263d2402d87a11ee5016e2f085ed0066137ca79878d0a920ea40d785310896143a02cc01d008a3d6c7b4805b008a01641298f5a80b301147b496ad1eb601641e3937102b10166b568033008a3da42338f5b00b249f4c308049267a123c789846f1ee21c8c231833902b1016e32486430c8e191479c8f711ea20a5c168846b09f607ba022c13b003900ae0d5838300560e147b2402bb0c2132c24784a3092a4a9a00ed0bf003a106485d401d803a429c015800d217d00ae015801d214e01148618281053a3cb48578181217d0116015801d214e397c9a780e91e5a0a94857402b803a429c23f802b008a186c02d90af054a42fc796803326e24bd40e6934d2066123c84d90c903f6074c0b481e5212a0b0c86582a90bcd016e022802b003a429c23f8059a4fa6184004848f30dd0116015801d214e430c140829d1e5a423c857402b803a429c00680d6803b0074015838d08fe0afc08083cf1e59007602c8f2d005600741fd90af00be431c02d802f008a07041c6847f010a11b47f08099213e087486280d10e464e0c74283b9045e0f7484d40998e5609442434085808a10bc04290952e9e22ec47181f0810b016c022842f0056071c84d86410131017e02d8045085e123200ec0591e5a01140e0842f00560e3423f8519030a13941dd84a9003a36741da909b1fc2431c120846f169a290c12f81d121290166022802b0822035a022c0590056011420890be808b016404290be805711fc115802b00b2084c01590c3215e18cc0ce870b01de40e47ca4035808a6324061402b806a00ac077403588fe08ac0e0842f21860e347ca84630a4600d47f9827701b2159c21588b711761c4c84f851910b2238c863824f097607c484d817100be014c03a8fe1011e02b441880f9028e5d6c819407580d201d202fcfd7215e11b48708fe08057430c38e909f0e26431c38b90c50e1611fc1158219005610bc0e083f7316a093c7eb8469213642bc7f0864100be11b404c40ef88fe08ac861811b037a03bc7f08223215e084e1fe90be837b046c861860708fe08ac217853b037a4254470924b060a00e481981c1085e430c1098fe1044642bc23d845d218d084e05081cf02da147a08dc47f0456430c7968059005e10bc96e9417037903be1fb980c81b31c7413b40599e5a00bc15f838d08fe019421a90c5217e06240ce80490e16036486180e70c0e497484d863500b20cfa06cc3fb0e4642bc23590c6810b11fc0428181214e08ac9c090cb00de4e7c0e68f9505c2426c21b82cd16f1021623f90af02020a749a790c28057106c064400d801a0e7c1f78409080e10041d0842f1e5a03bc819802b092242bc02d90c3217612ec72f811b01b2431438b81bd11ce214c042411b880e430c1f790af0c660034217840121761024796805b04d23f8424690c701de40cc015811b010a213c47181bd0e3a427c12897d4823715ac20390c307de42bc319800d085e100485d84091e5a016c24690c70922126c25d8189296212fc86585ed0be61d342bc90c90e1618143ee8303037900362048f2d01de40cc015849109360fbc857805b080e430c3198401217612ec0c48e5f023642543048e7b252e3f84863852b0ae2084c99486ad001a0e8c385871703ea12fc73f90c481df100485d83ef215e101c86184bb009a084c21783ef215e101c8618633080242ec25d80ef218a180c38b845281df01342488e5f08b20fdc077421382360ec484a862126521c5c862410b81021d040858308841b29ac12b420988ae5fca103c4450e9a18942b884d702850816040820388320cf20a8c15114ed020e020808080430194041843f0d5600820fdc0d1033e01220f7d37526c60f020e0c49d0381070e24a84a28383125408f41bf8c4225ea0d1c03309b5063601984f8830b10541f6417b83120d120bcc273009105860d789a682ab11142b883612965054e0b485692bd504ce1f28132829f0edc3c88377183d04ce6a787a91b7d012602482f904c103ee8ca80c1853a46fa048c0410946136c25880fb0756504c0484049979203040a38133029e008c019804100920eac25284da80932f240208048829f008c0198041029d04ce01180330082123c0aa83ab04a6)))) (q (q (ReplayFast.packedGroup 6 0xdc06881230022004c27a8685008201bc7d98fbf1f963e4c303929702961c9c7e7406f87ee007a008c03704fa0a0c00986850006008c037801100f60206bf0808e80df0fdc037407b80261a1400180230022516c047406f802600dc068801f007600747e984fb1f6e0ff409d8f0680c7004c3428fd30fc23f2a014c0130006008c0208fd31f663efc0878029125e035201dc4a500760104251803700261a140318471024201a40df864d2bf101a600986850082104c3cf80fa80c7129402084a3092e004c28c8283003e03247e3403b894a010428280130a321a1400185e50bda17cc01d828304fa1b64384808e807712942f680410946004c01b8685015211c201bc4a500261a140018023008206240e0820101ba14a403180370bca1f1401d828304fa1b64288808e8077129402080130312037429480370ea61f140bd83c304020704342800308e204840e3953706d6029410790d103b100de0318013008205ec1e181c1031208043428177006e11c409081ab007601ea01bc4a50046004c020817b0786062406e852900061f44031811f0d0a09f43848a33011e595407d803680c71294020801302f60f0c0c480dd0a521a1400180230be6178c0aa87d104fa28cc1a98037807602fa009c093094a010401b84b109461294011835f005a00dc0b981eb052a51f41b381b7048607ec00980410062042c1cd918d02b6403c024846f233e1c8c12d8379273e059a029c367015d00ae049802303d5007e04982830289004e00980d1003e03bc0158063040900ae00981fb009201043959861006246348cf815b08de403a00fc4a50092010404884db30c2007a009c3f7050601040098a77091e00ac09b988902cd004e020848f00a60fdc07784a504fa024c14180130046010428284db0119014e024805304fa024c011804100d2123cc3796552a320d7a034c04900a6018e03481d080b3008c3618a73016e023ca79870880a7010402984630e620202029c04104e6131c04980378026008601180608027010401b805300c6004c0ea81668027020c0318053006e19b4037849b002600842b58429073a12940cd81312fd90086252804102fe038a009c01300de126c04180370cda19e408680588027129402482c500de126c041806300a600dc3368679021a0fdc2608023008215ac05c812d2a1e4ac4692842d0016004c08a808b065603fcab281b52cf6008459140b980920b140318053006e01040b894e11462002c009808b02ea02e423981a100c901be0318053008201ba041c06300a6130402080db00df15140bc4063898200dc33693e9008200aa029c4a5006e1304953805301b6136a029c031012604c4011835e806f0fdc2608023006e113402994030c52010c97084c3012602941b398430561014e02483f7098200dc2268053058a074c252803700a613040208063035e1ffc28280db01064fa403785eb0116002c224406380c600dc2608023008247e49f4808080c7014c07f83f7006e248402482c509821134011804100c60a0c2698ae90422053c055916a80c71304020804900a60b141fb8037124211345e180930289014e1fb84c1006e11340b6804108c6020c037808b27d21b0c01191f900a6018cab2405380a6074e020907282db05b453b414580460514a12402b805600c428a80da806f130401b940303a249b40ee4037808200da0e8c041026d02a625880a8839b0fcc1cc41c7808223220dec49d112d06ae020833a8347010415c419b8046003a0b9c4c702e5065624e894681e309f4078418b892a383a0c2c0410cd5060e0c494ec8303567c24541718e4615da0b6c28302d905560208e8e82a306bc54c413380664e92096c0410e790486020873e823706bc7294101898e14b207dc4b1128503e601987f6804712940d1802281df3844018408780ca0a0c21f82eb0d560be45cd4023894a010401980230a161a0c01880870fea4ef419e40e98a3200c200fc2c50a8d003600f800c81b700cc2a440d7841a0bec477409999760264a11800913a503560998aa081833b1410f8ed2815f3c8c55280a4815b010408f818a813301040cd408f80821cda043c033254e26ec3fb4085973a2d1c2128b9080f701049918723064901b619e806980ae00c202fc541066a0b7c198405b846a01ec01840258112021c012403d895e133201bc3db007a00da02cc50d006100fe30482dc807700c41fc811f092e070424783f307fe46fc8d49179033a1c2c0ca89cd04ee3f1a018c05b007600c402c805f007e378c101405f807610640ca405b807610640ca805903a6075401f803b1bc6130c0e6803b0062016420c914f232a140c87c912b203a63c46ae81f503f247141048fc6807700c402c801d00b607540e981cd00be4eac037806900764eac034806f231a45bc87891452242404cc7881f503f205447df403b8076458489b91192012190423680da80770a1c89e90ef223a0e6c807861500760b2c217885b132a3edc441833924962b6a02fc05900b600c400e8eaf079e04e4832828720b5016e02c8031010201bc9d58eaf0062007402c808100de4eac09c8053a0b60af4842403180b2010c045806d1202016c018801d00be0214247822503b2099c029848102720aaa042c05f00b2010c045806d09862404018801d01a23abc09c8fdd20ca411c0cf8285053a) (q (ReplayFast.packedGroup 6 0x47400984f50d0a008c02089733016052410696dd00fe21b4479835f00e200f414a838d07aa039a003c4a5001a002c000815d02b6004c27a868500820044095800701925eec14181ab026a11c40908fdf04422a4c4bd868d097e0124516849b018215c2003c0410002004c342800d002204ac005815b002a129426d84950002004c27a86850082012403c9261000e17b498185711dee388c2378ed2802b129400080930016004c4b98165024e136c24a801109ea4db40ae815b00121a140018041032a039c29f80c3009228b47ef80c100de14e4b86832126060d342f682c3039e071a008c4a50002056c00984f50d0a000c020960108e2023c14180c909b60fbc02497e101824c0c22d400d894a00040ad80130d0a0104385800d09b63f2c7df8f8100220fbc1118fb6802312940208fbf00261a147e584db085e3ecc024887708da3c1c1fe8fb6801b1294005800102b6004c27a8685001a120c0b580eb25a2556402581dd05b2004c3428fcb1f023f4c7d9806300aa3c1a006c4a50012024c00984f500460034008935308e2021c7e64011894a008c00984f5001200348fc800b00064ed436d80d10d0a0a0c0d58ae702420264014400d894a004c27a800d05062ba40c38f92801b004c342800d1f961f8c7e8400d894a0024049801309ea008c0698fc71f26153409e84091e0d002e25280010126056c00984f5004601040e0811f2a3204a42b0800b0506055c0069559004a073c04e81c50561003625280410026062406e80230002056c08f81c10012002c03d9519000600343e88525052213d434281cd017d003600981890d0a01042f083c303061e7c268400b8082004c08f81890d0a000c23880690786071a004c093094a0044000801302b6134c06480410a0a13d40a2800925a2002c0068fbf094a134c06480410a0a004c100800109ea1c2c00b82e3002a249c49592e511c6006400e801b0375007609e8efe80370694237801b07de01e47d8401b827a3c0a00cc19307fa3df40d28faa802f004c3428fca802b00e400980230e160b8c303892924960c1c07f8b20801b004c34280410e163ddc7c68f8905c6249c49692e510a206947c383fd07de3c040178f8480171294000801309ea0804068811d00060be40424009802600041008e1b001600442698685001a002404786b103e600ac3ff8af8801b004c0448685004607840c781ea8013129400980010402002c3ff81af09ea008c393853102be078c4aa4001894a003400d80130d0a00040aa8009085a0fdc09084710076126c27a8015030a007425280130d0a0dac00c825903b2013c311987b0ae205dc3aa820e802b00340098685000205540908003038e192cbea823b0082005401b8fd70092005c068401d836a17a400284bd281d0036252801309ea00dc01d849b00020024342812103360034295806f02aa000c1b381cb05b5005e01f80168033129453640178026000c01180370fa6468c06880130006008c00b4009894a0004009868502aa048401d849b006e01040d180d100120ecc0ca8035009200740c28019007e01f42ee82308033004c34280030396006420481de803b129400984f5006a00dc001868500020484bf084bf08e2009c024800907660344020801d007e13ec00c8efd08b1006600986850082039c00c8024806b00240098001006e034434281210082012401a864b0dee5f5401fc01d09f646e42369024806b129401b80090766004c00081a30d0a055401d849b0006008c0868177038e12f414f8571007e4cac3e940098002004c3428121006e00d43268009002a4982004c4a50002004c01a803b0936011405680091451011600080130d0a0484326815501c900fe252801301e2000423889730d0a0484020856b0856112c07380252d420a7c07a950103b20dac12c8162806b129400081a3002611c434281550076126c020913d231a466c01a8185007e08c4227844b1f6e03648b0403f894a004c01a800108e21b0c01b84f50006008c8d1803f0db622840cc403f894a004c01a80f10d0a0654b508a28806b129400986852336007400084710d8600dc068812109ea000c011870b004e468c0e3864f23f20b1c3d091a0804f004c001802300690046252801309ea1a14001802314e602dca058058801b0d9c0524001894a00ec009801108120fbc01b80d104fa13d4342800300461c2c00e8123001a0fd40228f511ed218cc000942307623cc4013804d007e3c7415182af06c63dca000c0130d0a3da40208f5b1ea2008c001870b085e00042358f71006b5f84a2d400d803a00ec009801108120fbc01b80d102760032008c4a504fa004401a818b085601d4040816280eb004c342804100ea0382040c09300460d9c1af4035802209f414180130d0a000c01a8429012a001c384864d032a0fdc0614035894a00ec24d801309ea02043a683f704fa0a0c01a4081894a004402080e30d861afc13e8283002613d4011878d07ee00d6c5a8035271e1294049802302c60c54186836702dd0046141801107ee032203dc27d0506004c34280032a6e0202037c4a5063a2aaa017c02f0f350046252801309ea1a14020870b0022007409d806f02b23da47838f491eb6052c81c87270c5e3dc2037c03b00261a14020870b03920ff40378fb7231a44748cd983922c101be252801d0272) (ReplayFast.packedGroup 6 0x562528001282608141b784332bba19f457d840a801f00240038019001a0dc400b8f23002a003c0108023004e037c014c0012a760a241ae40278002129440084950c3606040a1953b05124fec18d402380021572010c4a5000200341b88019000e002400b8f23002a003c400849500ee02f4222857101e6157425f400f894a200424a8263001e00040b4867d0c8a577457d953b0512075c1ae40158002005c7918007002a015c10281692bba32d200bc001000e39341b9801700d6022c021802102a600040068009000e00641b880df06b5008600680071c9a0dc43e5835e802f00042528019000e39341b98801092a005c0b4851d001f003c03b40178002001c7268019002e15a423b4017894a209c0034009800e0064010800900270dcc00d40098002002401080071002006424a8013031a393400b80270cfa2bec0118643276205dc21483f1094a050c2b84027894a1254102820701f1005e00980090042005c102862901f1005e0038021002e0754bd992e10061008e7368562802f19f435d81710ac5004e25280010042001c20280128013002400ad433000d00260008021000e002400981692bba0064010801680130084a2c83d30011004e010800b803201b423b40078016001c011400b800e002c5fb801507ee004c5924015800e2f340058019002a05cc0688053033e465200ac02d0016006400a400787ee00040068021004e0d54050800b000e2f2c58b86d316660bcc0d340078002003401680a12ebe199c16b800712d225ac4b880cf119a2124014987d000200340508a8d00320bb417c802f16122c84587805d161500be8f7886b04665b34aa5812f027a1c641c68116805300040508667167e2c8c19491e7017622e42204027894a0004005800d06e20284013866700520c2c21f8a8103d500a600080270142003433387ff0016006401496f30ef65e5c35b813f0bf60052014d587087d001e00082d706aa00a400381e901a1009e0068027005708dc028402785fa003200dc4a501d1002e00d800d05e60be4176800b17922dec4ec8b648017000400682ed0142009c00d86670016561c00481311655002e000802701420034baf896910d60bb41fb801b001604c4004402797b2008c5fb800d00360fdc5928027291e2fd2013c4d5032d008e0068023046e01ca011c0b10019006e00080d100320034010801b0bb6064438280230b4e208c4b68845004e2d34123800106fe0282013c001094a03442d3802d092a0b5c0cf8475083e15c41c8919e80470004382819101a22f345ad819f232261849008aa528260ccc02f401b8042034400c8023004e006c5e64027804e0032014c19f2ebe1b7c4b688450415009e06885a7004e2f04b8a96df16f60bcc4348b6523da5db44504027894a000406885a706d6028416b819f2ebe1b7c4b5896d108621141058475019e15640b1811d09fd008e010801901a20fdc00d8b168043129428c8019801a00cc0108019048a079a00cc033001a0dc4011802107ee561c01380b10002028421f826f0031009e019806080470084019800d00461e240f34023801a0084019824903cd0086010803317e6008c21f83f71642003401382f316dd009e0198371087a0d7a012c001014259a4aa58925013e258c07e884916de2a3415b8b5680470004252800d0066028417e866700422fd45f9880106de1a8c0118bd5098e12ec068826d05ae10cc0cf8205074e114424491868047000405086a3153a25841fb88470451008617c800c803f0fdc58c401d87ee2c8a00cc35505f22ed4590400d81262e3c0008093003e00645ce800d01a200745cc879d0b4e028436f922112d225ac4b6886b1086211400184bb17220fdc58883c5018e0bba001c031023a000a00fc001012600645ce800d01a200745cc879d01422e3c36f8110803b129400682b3006603440498b8f0037067c0188f23232900360e0800d026200c200cc00d259a0004068800d0126006405095dd06d22e645c7801f003612742768b9b003a004200fc001094a09fc21983bf082d00762528001002609fc21991be8037003404995dd17322e440818b9b01a2024c00d40198002034400680932bba2e641b480a1171e00645c881031736006e0a68010803300042528801097609fc21983bf033e0b5c102845123090036049800c801f4fec05e400d96ea003c0688125001a2e741b79763173200cc27e83f7015e50cc5c78b110f320e5c0cf837d196a3d3447c82e9027a21ac5af96cd046e2e6a009c4bb0379003e0068b9d1c9a0d7a006c00f01262dd4006825d046e004a006c0010126003c0198b75171e16a405086df001a005e0168015894a1254251803107ce63ec1b0805a802700045c785a906b2028436f882312d221ac5cd8b912b5200461fb8b10801b1294019835906162e6c411896910d60fdc58881bd2b522e42005cb0f16fa56a45c34009838200c2003c00105ae2f6a001c00105ae067c13285068003066c001801304fa1a140908001008206b40ad8131024e3ccc03c81ed123a00940ca80c503b5000e1fb80930016034400384a50002047400984f50006008c0108b21164a029c5884007894a0024049800b000e004c27a800d01fe0082006c4a50002057400984f50022007c00680208023004c01184710d36249450f8b9a801b12942c080d10002))) (q (ReplayFast.packedGroup 5 0x19405086a10ff6004c72680cd127a000425294330c961b741b780d100162e442578b47000e01942c28141100214dc5c795f1270a139c21085a50ab605f4349828b114e08e4b5d849f223d005e252809300165774003850b002e2d7c03386870169005e005828c802b024c0058b1100022bec33e8093001613cc5cd8007002a524407c401595f619f4049800b171e004c72680d1002a2e440d880f8802b0004003806501421a843fd85850282024c005851711a2255c2a9880f071a18ac5af40138126002c59683f71622003e000800b000e0194050800d88462e3a005c01300160034a7182f3002900360058013046e003c00640158002002c0098ba5046e001c03280a1161a2ca42118b648027002c17c800f17aa24240f340098002001c03281b301560022007c4c10016003cb94836f048a0ab4ab28005084e0be400980332bba001c06480651f1606e417381f680270004003806501422c84211843e801f003c06883f7002a00042d2800700ca1084257857d05f2028400987fd2ebe25a443588a32dbe2c840198ede80270004005800700ca02845928329084608340098b40801f00042528007033a002c17c80650142003ca8c813107ee033c00a8421065e2c945fa842303fa04cc5a080670786042200ac00b05f200ac5e4400f8bf20fdc00740138eb21362007c27900020284b6f886923da5d7c076400b8026002c00f80010142001c0328015153625844238013028e0bb4bb9801916fa10f4082400b800202840038065002a2a6c4b1884912be23542c186a105f2005c007809705da59a44928a8d013e03dc005802523c1002e000800700ca02843c18113071a154c59981190015005e00b80b300330004050800700ca005454d89631092025c1768a8d16522d740238b42802f0004050800700ca005454d8961108e5dcc0074015803a000417c8bf305da2e1c0098bd7000e019405082f3012e2dc42f78b3e8027000417c80a1000e019400796df10e6258c54d8bf310d622b4194809705da2cfc5c395dd008e2fdc05d9496801f0fdc00080a1000e01945918a9b12c6212417c8b2105da2a345878b0b2bba01745928c67161100361798b6680170adc5a240098a0645ba003c4a5003214640048007003200341b8800b001e39340658015040a00a433e8afa801f00341b88019000e0024007800b0026000400a801730c205a42b492a90051004e00084b3020e026a005c4a50032070c2528019001e0e94003880106c2006c0108013001500860008019001a00241b88007030254ec144904a8037003c00c83a725c2006a00bc001094a02f4153836d077d003e00780190035) (q (ReplayFast.packedGroup 4 0x2e6c59687ff1212046c2b88b5f1462546414640038002003c06885a70016024c0068b990f3a00145c8881d01422e3c36f922112d625b44218845000612ec0884005800213040058093001a2e64007881d000e019405083f716220f1407f8009002203440c48b8f20fe1b7c2118005238e2cb412482b507921c12008c09300160fdc58880ff001e13040068b99078a001c032857d0a9e2d7c124875901ad002600584c1012600345cc83f7078a001c004400d8126002c0088001000e0194049800b001a2e4401980a1028e03fc11f8b9b046e001483f400d8002024c007800b000e0194050800d17362e3c0518010801b0004049800b000e019405094e3174a2c440068b2c80130584004400f8126000425280130016001c03280a1173a2e645c78421001e2e6c3fd8583002a03442d2801706de0fdc5888141072605344528b2d172212b4258847d2eee2d7c1a081a8802f0004003806500162e6c050895714ca004200ac001000e0194005800f17362e3c210853701420fdc5888a59047e0e3400580f7020203fc5c8400fae52002c5888151001e2cb2009c00b01262e7400983f70029004e0a88012802b0004049800b1622001c03280a117361a8400b8b91002a117c5af40158002005c00580932bba2dd400a8b4706ae2c445cd8337000e) (ReplayFast.packedGroup 1 0x1094a001c032809300160fdc58880051722000c25984b1001e02845c780a30846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39572 : (runProg 6 (evenMask 217) (s39572,get4 s39572 0) p39572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h64 h72 h76 h79 h80 h84 h103 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39572 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3147 93) 109),(R (R Z7117 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1117,Z4168,Z1117,Z1117⟩,⟨Z1855,(R Z5094 u103 103),Z1855,Z1855⟩,⟨Z2522,Z6072,Z2522,Z2522⟩⟩,⟨⟨(R u12 Z150 12),Z3498,Z7278,(R u12 Z150 12)⟩,⟨(R u84 Z1238 84),Z4502,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2031,Z5455,Z2031,Z2031⟩,⟨Z2671,(R (R Z6448 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u12 Z475 12),Z3733,Z7555,(R u12 Z475 12)⟩,⟨(R u29 Z1472 29),Z4728,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2212 u44 44),Z5597,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2835,Z6714,Z2835,Z2835⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z3992 u8 8) u72 72),(R (R Z7762 u64 64) u128 128),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4844 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2336 45),(R Z5731 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2987,(R (R Z6900 u64 64) u128 128),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3234 u64 64),(R (R Z7166 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1141,(R Z4338 u103 103),Z1141,Z1141⟩,⟨(R u45 Z1873 45),Z5125,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2554 113),Z6164,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z255,Z3591,Z7353,Z255⟩,⟨Z1304,Z4546,Z1304,Z1304⟩,⟨Z2070,(R Z5486 u103 103),Z2070,Z2070⟩,⟨Z2748,Z6547,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z516 12),Z3771,(R (R Z7611 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4765 u8 8) u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2234,Z5623,Z2234,Z2234⟩,⟨(R Z2864 u64 64),Z6769,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z954,(R (R Z4011 u8 8) u72 72),(R (R Z7795 u64 64) u128 128),Z954⟩,⟨Z1751,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1751,Z1751⟩,⟨(R u45 Z2384 45),(R Z5792 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3007,Z6962,Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3331,Z7219,(R u65 Z64 65)⟩,⟨Z1167,(R Z4392 u103 103),Z1167,Z1167⟩,⟨Z1948,Z5161,Z1948,Z1948⟩,⟨(R u49 Z2591 49),(R (R Z6229 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,Z3641,Z7383,Z293⟩,⟨(R Z1356 u92 92),Z4608,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2136,Z5531,Z2136,Z2136⟩,⟨Z2773,Z6596,Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3847,Z7662,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2282,Z5669,Z2282,Z2282⟩,⟨(R Z2892 u128 128),Z6840,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z988,(R (R Z4031 u8 8) u72 72),(R Z7823 u44 44),Z988⟩,⟨Z1791,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1791,Z1791⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5816,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3037,(R Z7016 u44 44),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,Z7259,(R u1 Z101 1)⟩,⟨Z1198,Z4448,Z1198,Z1198⟩,⟨Z1972,(R Z5423 u103 103),Z1972,Z1972⟩,⟨(R Z2651 u20 20),Z6356,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3690,Z7522,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1410 u92 92),Z4664,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2177,(R Z5563 u103 103),Z2177,Z2177⟩,⟨Z2796,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3878,(R (R Z7740 u64 64) u128 128),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z4828 u8 8) u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2315 109),Z5697,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2957,(R Z6865 u44 44),Z2957,Z2957⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z4131,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1828,(R (R Z4892 u8 8) u72 72),Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z5992,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u28 Z3061 28),(R (R Z7067 u64 64) u128 128),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3179 u64 64),(R (R Z7136 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1124,Z4179,Z1124,Z1124⟩,⟨Z1859,Z5103,Z1859,Z1859⟩,⟨(R u49 Z2526 49),Z6096,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3505,(R (R Z7291 u64 64) u128 128),(R u84 Z183 84)⟩,⟨(R Z1251 u72 72),Z4507,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2036,Z5462,Z2036,Z2036⟩,⟨Z2675,(R Z6468 u44 44),Z2675,Z2675⟩⟩,⟨⟨Z495,Z3741,(R (R Z7565 u64 64) u128 128),Z495⟩,⟨(R u29 Z1477 29),(R (R Z4753 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2217,Z5605,Z2217,Z2217⟩,⟨(R Z2839 u103 103),Z6738,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z3997 u8 8) u72 72),Z7772,(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4848 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2356 109),Z5740,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2991,Z6909,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3259 u128 128),Z7178,(R u1 Z36 1)⟩,⟨Z1145,Z4350,Z1145,Z1145⟩,⟨(R u109 Z1905 109),Z5136,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3613,Z7362,Z267⟩,⟨(R u28 Z1321 28),Z4556,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5497,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2752,Z6560,Z2752,Z2752⟩⟩,⟨⟨(R u79 Z551 79),Z3794,(R Z7616 u44 44),(R u79 Z551 79)⟩,⟨(R u29 Z1503 29),(R (R Z4800 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2238,Z5635,Z2238,Z2238⟩,⟨Z2872,Z6773,Z2872,Z2872⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4016 u8 8) u72 72),(R (R (R Z7802 u44 44) u64 64) u128 128),(R Z960 u20 20)⟩,⟨Z1759,(R (R Z4864 u8 8) u72 72),Z1759,Z1759⟩,⟨(R u45 Z2396 45),Z5796,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3018,(R (R Z6981 u64 64) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,Z7230,(R u65 Z68 65)⟩,⟨Z1177,Z4418,Z1177,Z1177⟩,⟨Z1954,(R Z5165 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2605 113),Z6248,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3649,(R (R Z7396 u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1360,Z4620,Z1360,Z1360⟩,⟨Z2156,Z5541,Z2156,Z2156⟩,⟨Z2777,Z6608,Z2777,Z2777⟩⟩,⟨⟨(R Z693 u16 16),Z3852,(R Z7668 u44 44),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2292 u76 76),Z5673,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u49 Z2907 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4035 u8 8) u72 72),(R (R (R Z7831 u44 44) u64 64) u128 128),(R u84 Z1021 84)⟩,⟨Z1811,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1811,Z1811⟩,⟨(R u80 Z2470 80),(R Z5837 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3043,Z7022,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,Z7266,(R u65 Z115 65)⟩,⟨Z1203,Z4460,Z1203,Z1203⟩,⟨Z1976,Z5433,Z1976,Z1976⟩,⟨Z2659,Z6384,Z2659,Z2659⟩⟩,⟨⟨Z429,Z3697,(R Z7532 u44 44),Z429⟩,⟨(R u28 (R u12 Z1416 12) 28),Z4684,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2182,Z5570,Z2182,Z2182⟩,⟨Z2804,Z6668,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3882,Z7744,(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1592 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2320 109),Z5714,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2965,(R (R Z6873 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u93 Z1076 93),Z4146,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z4896 u8 8) u72 72),Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R Z6001 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3086,Z7086,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3202,Z7147,(R u65 Z23 65)⟩,⟨Z1131,Z4187,Z1131,Z1131⟩,⟨Z1864,Z5108,Z1864,Z1864⟩,⟨(R u49 Z2530 49),Z6120,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,Z7311,(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),(R Z4521 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2044,Z5475,Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z6484,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,Z3760,Z7588,Z505⟩,⟨(R u93 Z1486 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2222,Z5610,Z2222,Z2222⟩,⟨Z2844,Z6743,Z2844,Z2844⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4002 u8 8) u72 72),(R Z7778 u44 44),(R u84 Z924 84)⟩,⟨Z1729,(R (R Z4852 u8 8) u72 72),Z1729,Z1729⟩,⟨(R u109 Z2360 109),Z5751,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2995,Z6913,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,Z7182,(R u1 Z40 1)⟩,⟨Z1152,Z4360,Z1152,Z1152⟩,⟨Z1930,Z5141,Z1930,Z1930⟩,⟨(R u49 Z2577 49),Z6200,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z271 u8 8),Z3618,(R Z7370 u44 44),(R Z271 u8 8)⟩,⟨Z1341,Z4580,Z1341,Z1341⟩,⟨Z2107,Z5519,Z2107,Z2107⟩,⟨Z2762,(R (R Z6568 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z557 79),Z3810,(R (R Z7629 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u29 Z1507 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2269,Z5653,Z2269,Z2269⟩,⟨Z2879,(R (R Z6805 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4020 u8 8) u72 72) u103 103),Z7808,(R u84 Z969 84)⟩,⟨Z1763,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1763,Z1763⟩,⟨(R u109 Z2420 109),Z5803,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3028,Z6997,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z87,Z3357,Z7249,Z87⟩,⟨Z1184,Z4427,Z1184,Z1184⟩,⟨Z1961,Z5176,Z1961,Z1961⟩,⟨(R u113 Z2615 113),Z6264,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z316,Z3671,(R Z7494 u44 44),Z316⟩,⟨Z1380,(R Z4640 u103 103),Z1380,Z1380⟩,⟨Z2164,Z5550,Z2164,Z2164⟩,⟨Z2781,Z6624,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z708 80),Z3861,(R (R Z7681 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2298 45),Z5678,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2933 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4040 u8 8) u72 72),(R (R Z7841 u64 64) u128 128),(R u84 Z1028 84)⟩,⟨Z1815,(R (R Z4884 u8 8) u72 72),Z1815,Z1815⟩,⟨(R Z2482 u128 128),Z5886,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3047,(R (R Z7035 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z7270,(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4468,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1989,Z5442,Z1989,Z1989⟩,⟨(R u84 Z2663 84),Z6416,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R (R Z7545 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z4707,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2186,Z5588,Z2186,Z2186⟩,⟨Z2815,(R (R Z6688 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3886,(R Z7748 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R (R Z4836 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5721,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2976,(R (R Z6880 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u93 Z1088 93),Z4155,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,(R (R Z4900 u8 8) u72 72),Z1847,Z1847⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7092,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u128 128),(R Z7154 u44 44),(R u65 Z27 65)⟩,⟨Z1137,Z4328,Z1137,Z1137⟩,⟨Z1868,Z5117,Z1868,Z1868⟩,⟨(R u113 Z2550 113),Z6140,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3551,Z7323,(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z4534,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u8 8),Z5480,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2731,Z6536,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u76 76),Z3764,(R (R Z7596 u64 64) u128 128),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2229,Z5618,Z2229,Z2229⟩,⟨Z2853,Z6758,Z2853,Z2853⟩⟩,⟨⟨Z929,(R (R Z4006 u8 8) u72 72),Z7785,Z929⟩,⟨Z1736,(R (R Z4856 u8 8) u72 72),Z1736,Z1736⟩,⟨(R u109 Z2364 109),(R Z5767 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z2999,(R Z6952 u44 44),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,Z7206,(R u1 Z44 1)⟩,⟨Z1160,Z4377,Z1160,Z1160⟩,⟨Z1940,Z5150,Z1940,Z1940⟩,⟨(R u49 Z2587 49),Z6216,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3633,Z7375,Z283⟩,⟨Z1351,Z4595,Z1351,Z1351⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2769,Z6580,Z2769,Z2769⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z3827,(R Z7653 u44 44),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1527 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2274,Z5661,Z2274,Z2274⟩,⟨(R Z2888 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z979,(R (R Z4025 u8 8) u72 72),(R (R Z7817 u64 64) u128 128),Z979⟩,⟨Z1782,(R (R Z4872 u8 8) u72 72),Z1782,Z1782⟩,⟨(R (R Z2456 u44 44) u64 64),Z5811,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3032,Z7010,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7255,(R u1 Z91 1)⟩,⟨Z1193,Z4436,Z1193,Z1193⟩,⟨Z1967,Z5192,Z1967,Z1967⟩,⟨Z2628,Z6280,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),Z3679,Z7503,(R Z323 u8 8)⟩,⟨Z1406,(R Z4648 u103 103),Z1406,Z1406⟩,⟨Z2171,Z5556,Z2171,Z2171⟩,⟨Z2785,(R Z6640 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R Z722 u77 77),Z3874,(R Z7734 u44 44),(R Z722 u77 77)⟩,⟨(R u29 Z1566 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2306 45),(R Z5685 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2946,Z6859,Z2946,Z2946⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (R Z4046 u8 8) u72 72),(R (R Z7848 u64 64) u128 128),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1821,(R (R Z4888 u8 8) u72 72),Z1821,Z1821⟩,⟨(R u49 Z2496 49),Z5968,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3051,Z7045,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R Z7274 u44 44),(R u65 Z129 65)⟩,⟨Z1231,Z4487,Z1231,Z1231⟩,⟨Z2001,Z5448,Z2001,Z2001⟩,⟨(R u84 Z2667 84),Z6432,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u12 Z460 12),Z3718,(R (R (R Z7551 u44 44) u64 64) u128 128),(R u12 Z460 12)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z4722,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨Z2203,Z5592,Z2203,Z2203⟩,⟨Z2822,Z6704,Z2822,Z2822⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z3979 u8 8) u72 72),(R (R (R Z7753 u44 44) u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z4840 u8 8) u72 72),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u45 Z2332 45),(R Z5725 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2983,Z6887,Z2983,Z2983⟩⟩,⟨⟨Z1107,Z4162,Z1107,Z1107⟩,⟨Z1851,Z5089,Z1851,Z1851⟩,⟨(R u113 Z2518 113),Z6036,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3105,(R Z7100 u44 44),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3150 93) 109),Z7128,(R u1 Z5 1)⟩,⟨Z1119,Z4171,Z1119,Z1119⟩,⟨Z1856,Z5099,Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R Z6076 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3500,Z7280,(R u12 Z156 12)⟩,⟨(R u84 Z1240 84),Z4503,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2032,(R Z5456 u103 103),Z2032,Z2032⟩,⟨(R u84 Z2672 84),Z6456,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z478,Z3735,(R (R Z7556 u64 64) u128 128),Z478⟩,⟨(R u29 Z1473 29),Z4730,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2213 u44 44),Z5598,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2836 u103 103),Z6722,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z3993 u8 8) u72 72),(R Z7769 u44 44),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4845 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2337 45),Z5735,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2988,Z6904,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),(R (R Z7169 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1142,(R Z4340 u103 103),Z1142,Z1142⟩,⟨(R u45 Z1879 45),Z5129,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2555 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3593,Z7354,Z256⟩,⟨Z1307,Z4547,Z1307,Z1307⟩,⟨Z2073,(R Z5487 u103 103),Z2073,Z2073⟩,⟨Z2749,Z6548,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z521 12),Z3773,(R Z7612 u44 44),(R u12 Z521 12)⟩,⟨Z1500,(R (R Z4766 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2235,Z5624,Z2235,Z2235⟩,⟨Z2867,Z6770,Z2867,Z2867⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4012 u8 8) u72 72),(R (R Z7796 u64 64) u128 128),(R Z957 u20 20)⟩,⟨Z1754,(R (R Z4861 u8 8) u72 72),Z1754,Z1754⟩,⟨(R u45 Z2385 45),(R Z5793 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3009,(R (R Z6970 u64 64) u128 128),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3333,Z7221,(R u65 Z65 65)⟩,⟨Z1170,Z4406,Z1170,Z1170⟩,⟨Z1950,Z5162,Z1950,Z1950⟩,⟨(R u113 Z2602 113),(R (R Z6231 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3642,(R (R Z7387 u64 64) u128 128),(R Z294 u72 72)⟩,⟨(R Z1357 u92 92),Z4612,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2145,Z5533,Z2145,Z2145⟩,⟨Z2774,(R (R Z6599 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3848,Z7663,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2285,Z5670,Z2285,Z2285⟩,⟨(R u49 Z2895 49),(R Z6841 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4032 u8 8) u72 72),(R Z7824 u44 44),(R u84 Z1016 84)⟩,⟨Z1799,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1799,Z1799⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5821 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3038,(R Z7017 u44 44),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3410,Z7261,(R u1 Z102 1)⟩,⟨Z1199,Z4453,Z1199,Z1199⟩,⟨Z1973,Z5424,Z1973,Z1973⟩,⟨(R Z2652 u20 20),Z6364,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z406,Z3691,(R Z7524 u44 44),Z406⟩,⟨(R Z1411 u92 92),Z4666,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2178,(R Z5564 u103 103),Z2178,Z2178⟩,⟨Z2797,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3879,(R Z7741 u44 44),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1583 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2316 109),Z5704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2958,(R Z6867 u44 44),Z2958,Z2958⟩⟩,⟨⟨Z1042,Z4132,Z1042,Z1042⟩,⟨Z1830,(R (R Z4893 u8 8) u72 72),Z1830,Z1830⟩,⟨(R u113 Z2507 113),Z5993,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u28 Z3067 28),Z7082,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3181 u64 64),Z7137,(R u65 Z20 65)⟩,⟨Z1125,Z4180,Z1125,Z1125⟩,⟨Z1860,Z5104,Z1860,Z1860⟩,⟨(R u49 Z2527 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3506,(R (R Z7292 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,Z4510,Z1254,Z1254⟩,⟨Z2038,Z5463,Z2038,Z2038⟩,⟨(R u49 Z2682 49),Z6472,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z3756,(R Z7571 u44 44),Z502⟩,⟨(R u29 Z1483 29),(R (R Z4754 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2218,Z5606,Z2218,Z2218⟩,⟨Z2840,Z6739,Z2840,Z2840⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z3998 u8 8) u72 72),Z7774,(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4849 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2357 109),Z5742,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2992,(R Z6910 u44 44),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3260 u128 128),Z7179,(R u1 Z37 1)⟩,⟨Z1146,Z4354,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5137,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2574,Z6188,Z2574,Z2574⟩⟩,⟨⟨(R Z268 u8 8),Z3614,(R Z7363 u44 44),(R Z268 u8 8)⟩,⟨(R u28 Z1322 28),(R Z4560 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5507,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2754,Z6564,Z2754,Z2754⟩⟩,⟨⟨Z554,Z3795,(R (R (R Z7617 u44 44) u64 64) u128 128),Z554⟩,⟨(R u29 Z1504 29),(R (R Z4801 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2239,Z5636,Z2239,Z2239⟩,⟨Z2873,Z6774,Z2873,Z2873⟩⟩,⟨⟨Z962,(R (R (R Z4017 u8 8) u72 72) u103 103),Z7803,Z962⟩,⟨Z1760,(R (R Z4865 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u109 Z2409 109),Z5799,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3019,Z6992,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R Z7231 u44 44),(R u65 Z69 65)⟩,⟨Z1178,Z4420,Z1178,Z1178⟩,⟨Z1956,(R Z5171 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2612 113),Z6253,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z3651,(R (R Z7397 u64 64) u128 128),Z298⟩,⟨(R u28 Z1368 28),(R Z4624 u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R Z2157 u44 44),(R Z5543 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2778,Z6612,Z2778,Z2778⟩⟩,⟨⟨(R Z694 u16 16),Z3854,(R Z7669 u44 44),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2293 u76 76),Z5674,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u113 Z2921 113),Z6848,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4036 u8 8) u72 72),(R (R (R Z7832 u44 44) u64 64) u128 128),(R u84 Z1022 84)⟩,⟨(R Z1812 u103 103),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u80 Z2474 80),Z5847,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3044,(R (R Z7026 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,Z7267,(R u65 Z116 65)⟩,⟨Z1205,Z4462,Z1205,Z1205⟩,⟨Z1983,Z5434,Z1983,Z1983⟩,⟨Z2660,(R (R Z6400 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3703,Z7533,(R u65 Z434 65)⟩,⟨(R u28 Z1417 28),Z4686,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2183,Z5575,Z2183,Z2183⟩,⟨Z2805,(R (R Z6672 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u80 Z819 80),Z3883,Z7745,(R u80 Z819 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z4833 u8 8) u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2322 109),(R Z5717 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2970,Z6874,Z2970,Z2970⟩⟩,⟨⟨(R u93 Z1077 93),Z4147,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1844 u44 44),(R (R Z4897 u8 8) u72 72),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2511 113),(R Z6004 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3092,(R Z7088 u44 44),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3205 u128 128),(R (R Z7151 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1133,Z4314,Z1133,Z1133⟩,⟨Z1865,Z5112,Z1865,Z1865⟩,⟨(R u49 Z2531 49),Z6124,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,Z7314,(R u65 Z226 65)⟩,⟨Z1278,Z4526,Z1278,Z1278⟩,⟨Z2047,Z5477,Z2047,Z2047⟩,⟨(R u113 Z2719 113),Z6488,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3761,Z7589,(R Z506 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2223,Z5613,Z2223,Z2223⟩,⟨Z2846,(R (R Z6747 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4003 u8 8) u72 72),(R Z7780 u44 44),(R u84 Z925 84)⟩,⟨Z1730,(R (R Z4853 u8 8) u72 72),Z1730,Z1730⟩,⟨(R u109 Z2361 109),Z5752,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2996,(R (R Z6916 u64 64) u128 128),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,(R (R Z7187 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1154,Z4362,Z1154,Z1154⟩,⟨Z1931,Z5145,Z1931,Z1931⟩,⟨(R u49 Z2578 49),Z6204,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3619,Z7371,(R Z273 u8 8)⟩,⟨Z1342,Z4584,Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z5521,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2763,Z6572,Z2763,Z2763⟩⟩,⟨⟨Z558,Z3813,(R (R Z7632 u64 64) u128 128),Z558⟩,⟨(R u29 Z1508 29),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2270,Z5654,Z2270,Z2270⟩,⟨Z2882,Z6809,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4022 u8 8) u72 72),(R (R Z7811 u64 64) u128 128),(R u84 Z970 84)⟩,⟨Z1765,(R (R Z4869 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5804,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3029,(R (R Z7000 u64 64) u128 128),Z3029,Z3029⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R Z7250 u44 44),Z88⟩,⟨Z1186,Z4430,Z1186,Z1186⟩,⟨Z1962,Z5187,Z1962,Z1962⟩,⟨(R u113 Z2616 113),(R Z6268 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z319,Z3672,Z7495,Z319⟩,⟨Z1401,(R Z4642 u103 103),Z1401,Z1401⟩,⟨Z2165,(R Z5551 u103 103),Z2165,Z2165⟩,⟨Z2782,(R (R Z6628 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u80 Z710 80),Z3866,(R (R Z7684 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2299 45),Z5679,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2934 113),(R Z6856 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4042 u8 8) u72 72),(R (R Z7842 u64 64) u128 128),(R u84 Z1031 84)⟩,⟨(R Z1817 u103 103),(R (R Z4885 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2490 49),Z5942,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3048,(R (R Z7036 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R (R Z7271 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4470,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1996,Z5443,Z1996,Z1996⟩,⟨(R u84 Z2664 84),Z6420,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3710,(R Z7546 u44 44),(R u65 Z447 65)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z4714,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2187,Z5589,Z2187,Z2187⟩,⟨Z2817,Z6692,Z2817,Z2817⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3894 u8 8) u72 72),(R Z7749 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z4837 u8 8) u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2329,Z5722,Z2329,Z2329⟩,⟨Z2978,(R (R Z6882 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z1091,Z4156,Z1091,Z1091⟩,⟨Z1848,(R (R Z4901 u8 8) u72 72),Z1848,Z1848⟩,⟨(R u113 Z2515 113),Z6020,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3102 u92 92),Z7093,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3209,(R Z7156 u44 44),(R u65 Z28 65)⟩,⟨Z1138,Z4332,Z1138,Z1138⟩,⟨Z1869,Z5118,Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z6144 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3559,(R (R Z7331 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),Z4540,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u8 8),(R Z5481 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2734,Z6540,Z2734,Z2734⟩⟩,⟨⟨(R Z511 u76 76),Z3765,Z7600,(R Z511 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2230,Z5619,Z2230,Z2230⟩,⟨Z2856,Z6760,Z2856,Z2856⟩⟩,⟨⟨Z934,(R (R Z4007 u8 8) u72 72),(R (R Z7786 u64 64) u128 128),Z934⟩,⟨Z1737,(R (R Z4857 u8 8) u72 72),Z1737,Z1737⟩,⟨(R u109 Z2365 109),Z5783,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3004,Z6953,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R Z7208 u44 44),(R u1 Z45 1)⟩,⟨Z1161,Z4378,Z1161,Z1161⟩,⟨Z1943,(R Z5157 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z6220,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,Z3635,(R (R Z7376 u64 64) u128 128),Z290⟩,⟨Z1353,Z4596,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2770,Z6584,Z2770,Z2770⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z3829,Z7655,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1528 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2276,Z5662,Z2276,Z2276⟩,⟨Z2889,(R Z6822 u44 44),Z2889,Z2889⟩⟩,⟨⟨Z980,(R (R Z4027 u8 8) u72 72),(R Z7818 u44 44),Z980⟩,⟨Z1783,(R (R Z4873 u8 8) u72 72),Z1783,Z1783⟩,⟨(R (R Z2457 u16 16) u44 44),Z5812,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3033,Z7011,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R (R Z7256 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1195,Z4442,Z1195,Z1195⟩,⟨Z1968,Z5418,Z1968,Z1968⟩,⟨Z2645,Z6284,Z2645,Z2645⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z3680,(R Z7505 u44 44),(R (R Z325 u8 8) u15 15)⟩,⟨(R Z1407 u92 92),Z4656,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2174,Z5557,Z2174,Z2174⟩,⟨Z2786,(R Z6644 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3875,Z7735,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1568 29),(R (R Z4825 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2312 45),Z5692,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2947,(R (R Z6862 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4047 u8 8) u72 72),(R (R Z7852 u64 64) u128 128),(R u84 Z1038 84)⟩,⟨Z1822,(R (R Z4889 u8 8) u72 72),Z1822,Z1822⟩,⟨(R u49 Z2497 49),Z5976,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3052,Z7047,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R Z7275 u44 44),(R u65 Z130 65)⟩,⟨(R u84 Z1232 84),Z4490,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2002,Z5451,Z2002,Z2002⟩,⟨Z2668,Z6436,Z2668,Z2668⟩⟩,⟨⟨(R u12 Z463 12),Z3719,Z7552,(R u12 Z463 12)⟩,⟨(R u29 Z1468 29),Z4723,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2209,Z5594,Z2209,Z2209⟩,⟨Z2828,(R (R Z6708 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3980 u8 8) u72 72),Z7754,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1659,Z1659⟩,⟨(R u45 Z2333 45),(R Z5728 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2984,Z6888,Z2984,Z2984⟩⟩,⟨⟨Z1108,Z4163,Z1108,Z1108⟩,⟨Z1852,Z5090,Z1852,Z1852⟩,⟨(R u113 Z2519 113),Z6040,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7102,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3151 93) 109),Z7129,(R u1 Z12 1)⟩,⟨Z1120,Z4175,Z1120,Z1120⟩,⟨Z1857,Z5101,Z1857,Z1857⟩,⟨(R u49 Z2524 49),Z6084,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3501,(R (R Z7282 u64 64) u128 128),(R (R Z164 u8 8) u20 20)⟩,⟨Z1242,Z4504,Z1242,Z1242⟩,⟨Z2033,Z5457,Z2033,Z2033⟩,⟨(R u84 Z2673 84),Z6460,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z491,Z3737,Z7559,Z491⟩,⟨(R u29 Z1474 29),Z4731,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2214 u44 44),Z5599,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2837 u103 103),Z6726,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z3994 u8 8) u72 72),Z7770,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4846 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2338 45),Z5736,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2989,Z6907,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3237,(R (R Z7172 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1143,Z4343,Z1143,Z1143⟩,⟨(R u45 Z1880 45),Z5131,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2556 113),Z6172,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z264,Z3595,Z7356,Z264⟩,⟨Z1316,Z4548,Z1316,Z1316⟩,⟨(R (R Z2078 u72 72) u103 103),Z5491,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2750,Z6552,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z522 12),Z3774,(R Z7613 u44 44),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),(R (R Z4767 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2236,(R Z5629 u103 103),Z2236,Z2236⟩,⟨Z2869,Z6771,Z2869,Z2869⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4014 u8 8) u72 72),(R Z7797 u44 44),(R Z958 u20 20)⟩,⟨Z1755,(R (R Z4862 u8 8) u72 72),Z1755,Z1755⟩,⟨(R u45 Z2393 45),(R Z5794 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3011,Z6973,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3335,Z7222,(R u65 Z66 65)⟩,⟨Z1172,Z4408,Z1172,Z1172⟩,⟨Z1951,Z5163,Z1951,Z1951⟩,⟨(R u113 Z2603 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3644,(R (R Z7391 u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1358,Z4614,Z1358,Z1358⟩,⟨Z2146,(R Z5534 u103 103),Z2146,Z2146⟩,⟨Z2775,(R (R Z6600 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3849,(R (R Z7666 u64 64) u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2290 u76 76),Z5671,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u49 Z2901 49),Z6842,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4033 u8 8) u72 72),(R (R (R Z7826 u44 44) u64 64) u128 128),(R u84 Z1018 84)⟩,⟨Z1800,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1800,Z1800⟩,⟨Z2466,(R Z5826 u103 103),Z2466,Z2466⟩,⟨Z3041,(R Z7020 u44 44),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,(R (R Z7264 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1200,Z4458,Z1200,Z1200⟩,⟨Z1974,Z5428,Z1974,Z1974⟩,⟨(R Z2653 u20 20),Z6368,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u1 Z414 1),Z3694,Z7525,(R u1 Z414 1)⟩,⟨Z1412,Z4668,Z1412,Z1412⟩,⟨Z2179,(R Z5565 u103 103),Z2179,Z2179⟩,⟨Z2801,Z6656,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z3880,Z7742,(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2318 109),Z5705,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2959,(R (R (R Z6868 u44 44) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u29 Z1044 29),Z4138,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R (R Z4894 u8 8) u72 72),Z1831,Z1831⟩,⟨(R u113 Z2508 113),Z5996,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3080,Z7083,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3182 u64 64),Z7139,(R u65 Z21 65)⟩,⟨Z1127,Z4183,Z1127,Z1127⟩,⟨Z1861,Z5106,Z1861,Z1861⟩,⟨(R u49 Z2528 49),Z6104,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3531,Z7307,Z194⟩,⟨(R u29 Z1255 29),Z4512,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z5470,Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z6476,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z503,Z3758,Z7576,Z503⟩,⟨(R u93 Z1484 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2219,Z5608,Z2219,Z2219⟩,⟨Z2841,Z6740,Z2841,Z2841⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z3999 u8 8) u72 72),(R (R Z7775 u64 64) u128 128),(R u84 Z922 84)⟩,⟨Z1712,(R (R Z4850 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u109 Z2358 109),Z5749,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2993,Z6911,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3261 u128 128),Z7180,(R u1 Z38 1)⟩,⟨Z1147,Z4356,Z1147,Z1147⟩,⟨(R Z1920 u103 103),Z5139,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2575,Z6193,Z2575,Z2575⟩⟩,⟨⟨(R Z269 u8 8),Z3615,Z7364,(R Z269 u8 8)⟩,⟨(R u28 Z1323 28),Z4568,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2083,Z5512,Z2083,Z2083⟩,⟨Z2755,(R (R Z6565 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z555 79),Z3799,Z7618,(R u79 Z555 79)⟩,⟨(R u29 Z1505 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2240,Z5647,Z2240,Z2240⟩,⟨Z2876,(R (R Z6778 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u84 Z967 84),(R (R (R Z4018 u8 8) u72 72) u103 103),Z7806,(R u84 Z967 84)⟩,⟨Z1761,(R (R Z4866 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u109 Z2411 109),Z5800,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3023,Z6993,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R (R Z7237 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1180,Z4422,Z1180,Z1180⟩,⟨Z1957,Z5174,Z1957,Z1957⟩,⟨(R u113 Z2613 113),Z6256,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3654,Z7491,(R Z299 u72 72)⟩,⟨(R u28 Z1369 28),(R Z4628 u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R Z2158 u44 44),Z5547,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2779,Z6616,Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),Z3855,(R Z7671 u44 44),(R Z695 u16 16)⟩,⟨Z1552,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1552,Z1552⟩,⟨(R Z2294 u76 76),Z5676,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u113 Z2927 113),(R Z6849 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4038 u8 8) u72 72),(R (R Z7836 u64 64) u128 128),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),(R (R (R Z4882 u8 8) u72 72) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2476 80),Z5850,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3045,(R (R Z7030 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,Z7268,(R u65 Z117 65)⟩,⟨Z1210,Z4463,Z1210,Z1210⟩,⟨Z1984,(R Z5435 u103 103),Z1984,Z1984⟩,⟨(R u84 Z2661 84),Z6404,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3704,Z7535,(R u65 Z440 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z4700,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2184,Z5584,Z2184,Z2184⟩,⟨Z2806,Z6676,Z2806,Z2806⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3884,Z7746,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2323 109),Z5718,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2973,Z6875,Z2973,Z2973⟩⟩,⟨⟨(R u93 Z1082 93),Z4148,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,(R (R Z4898 u8 8) u72 72),Z1845,Z1845⟩,⟨(R u113 Z2512 113),Z6008,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3099 u128 128),Z7089,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3206 u128 128),(R Z7152 u44 44),(R u65 Z25 65)⟩,⟨Z1134,Z4318,Z1134,Z1134⟩,⟨Z1866,Z5113,Z1866,Z1866⟩,⟨(R u49 Z2532 49),Z6132,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,(R (R Z7319 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z4527,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2051,Z5478,Z2051,Z2051⟩,⟨(R u113 Z2720 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3762,(R Z7590 u44 44),(R Z507 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2224,Z5614,Z2224,Z2224⟩,⟨Z2847,Z6754,Z2847,Z2847⟩⟩,⟨⟨Z926,(R (R Z4004 u8 8) u72 72),(R (R (R Z7781 u44 44) u64 64) u128 128),Z926⟩,⟨Z1734,(R (R Z4854 u8 8) u72 72),Z1734,Z1734⟩,⟨(R u109 Z2362 109),Z5757,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z2997,(R (R Z6931 u64 64) u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,Z7202,(R u1 Z42 1)⟩,⟨Z1155,Z4364,Z1155,Z1155⟩,⟨Z1936,Z5146,Z1936,Z1936⟩,⟨(R u49 Z2579 49),(R Z6208 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3620,Z7372,Z281⟩,⟨Z1343,Z4588,Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z5522,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2764,(R Z6573 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R Z562 u76 76),Z3823,(R Z7645 u44 44),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z4806 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2271,(R Z5655 u103 103),Z2271,Z2271⟩,⟨Z2885,(R Z6811 u44 44),Z2885,Z2885⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4023 u8 8) u72 72),(R (R Z7814 u64 64) u128 128),(R u84 Z971 84)⟩,⟨Z1770,(R (R Z4870 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5805,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3030,(R Z7002 u44 44),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,Z7251,(R u1 Z89 1)⟩,⟨Z1187,Z4432,Z1187,Z1187⟩,⟨Z1963,Z5190,Z1963,Z1963⟩,⟨(R u113 Z2617 113),Z6272,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3675,(R (R Z7500 u64 64) u128 128),(R (R Z321 u8 8) u15 15)⟩,⟨Z1402,(R Z4643 u103 103),Z1402,Z1402⟩,⟨Z2166,Z5552,Z2166,Z2166⟩,⟨Z2783,(R Z6632 u44 44),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z711 80),Z3868,(R (R Z7687 u64 64) u128 128),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),(R (R Z4822 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2302 45),(R Z5683 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u113 Z2939 113),Z6857,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4043 u8 8) u72 72),(R (R Z7845 u64 64) u128 128),(R u84 Z1034 84)⟩,⟨Z1818,(R (R Z4886 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u49 Z2493 49),(R (R Z5950 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3049,Z7037,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R Z7272 u44 44),(R u65 Z127 65)⟩,⟨(R u84 Z1228 84),Z4471,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1998,Z5444,Z1998,Z1998⟩,⟨Z2665,(R Z6424 u44 44),Z2665,Z2665⟩⟩,⟨⟨(R Z455 u77 77),Z3715,(R Z7547 u44 44),(R Z455 u77 77)⟩,⟨(R u28 Z1426 28),Z4716,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2188,(R Z5590 u103 103),Z2188,Z2188⟩,⟨Z2818,Z6696,Z2818,Z2818⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3938,(R Z7750 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1640 80),(R (R Z4838 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2330 45),Z5723,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2979,(R (R Z6883 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z1095,(R Z4159 u103 103),Z1095,Z1095⟩,⟨Z1849,(R (R Z4902 u8 8) u72 72),Z1849,Z1849⟩,⟨(R u113 Z2516 113),Z6024,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3211,(R (R (R Z7157 u44 44) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1139,Z4333,Z1139,Z1139⟩,⟨Z1870,Z5120,Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6148,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3560,Z7341,(R Z244 u77 77)⟩,⟨(R u93 Z1293 93),Z4542,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R Z5482 u103 103),Z2067,Z2067⟩,⟨Z2742,(R Z6541 u44 44),Z2742,Z2742⟩⟩,⟨⟨Z512,Z3767,(R (R Z7604 u64 64) u128 128),Z512⟩,⟨(R u93 Z1495 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2231,Z5621,Z2231,Z2231⟩,⟨Z2859,(R (R Z6763 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z936,(R (R Z4008 u8 8) u72 72),(R (R Z7790 u64 64) u128 128),Z936⟩,⟨Z1749,(R (R Z4858 u8 8) u72 72),Z1749,Z1749⟩,⟨Z2382,Z5785,Z2382,Z2382⟩,⟨Z3005,(R (R Z6958 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,Z7209,(R u65 Z62 65)⟩,⟨Z1165,Z4384,Z1165,Z1165⟩,⟨Z1945,Z5158,Z1945,Z1945⟩,⟨(R u49 Z2589 49),Z6224,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z3637,(R Z7378 u44 44),Z291⟩,⟨(R Z1354 u92 92),Z4600,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2128 109),Z5529,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2771,Z6588,Z2771,Z2771⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3830,(R (R Z7659 u64 64) u128 128),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1529 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2279,Z5666,Z2279,Z2279⟩,⟨(R Z2890 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z981,(R (R Z4028 u8 8) u72 72),(R Z7819 u44 44),Z981⟩,⟨Z1788,(R (R Z4874 u8 8) u72 72),Z1788,Z1788⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5814,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3034,Z7013,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,Z7257,(R u1 Z99 1)⟩,⟨Z1196,Z4443,Z1196,Z1196⟩,⟨Z1969,Z5419,Z1969,Z1969⟩,⟨Z2649,Z6288,Z2649,Z2649⟩⟩,⟨⟨(R u79 Z340 79),Z3684,Z7506,(R u79 Z340 79)⟩,⟨(R Z1408 u92 92),Z4659,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2175,Z5558,Z2175,Z2175⟩,⟨Z2787,(R Z6648 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3876,Z7736,(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1580 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2313 109),Z5694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2952,(R Z6863 u44 44),Z2952,Z2952⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R Z4048 u8 8) u72 72),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1824,(R (R Z4890 u8 8) u72 72),Z1824,Z1824⟩,⟨(R u49 Z2502 49),Z5980,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3054,(R (R Z7052 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R Z7276 u44 44),Z139⟩,⟨(R u84 Z1234 84),Z4492,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2003,Z5452,Z2003,Z2003⟩,⟨(R u84 Z2669 84),Z6440,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u12 Z471 12),Z3722,Z7553,(R u12 Z471 12)⟩,⟨(R u29 Z1469 29),Z4724,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2210 u44 44),Z5595,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2831,(R (R Z6712 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z3990 u8 8) u72 72),Z7757,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4842 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2334 45),(R Z5729 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2985,Z6891,Z2985,Z2985⟩⟩,⟨⟨Z1111,Z4164,Z1111,Z1111⟩,⟨Z1853,Z5091,Z1853,Z1853⟩,⟨(R u113 Z2520 113),Z6052,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3158,(R Z7130 u44 44),(R u1 Z18 1)⟩,⟨Z1122,Z4176,Z1122,Z1122⟩,⟨Z1858,Z5102,Z1858,Z1858⟩,⟨(R u49 Z2525 49),Z6092,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3503,(R (R Z7286 u64 64) u128 128),(R u84 Z177 84)⟩,⟨(R u84 Z1245 84),Z4506,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2035,Z5461,Z2035,Z2035⟩,⟨(R u84 Z2674 84),Z6464,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z492,Z3738,(R (R Z7560 u64 64) u128 128),Z492⟩,⟨(R u29 Z1475 29),Z4732,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2215,Z5601,Z2215,Z2215⟩,⟨(R Z2838 u103 103),(R (R Z6730 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z908,(R (R Z3996 u8 8) u72 72),Z7771,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4847 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2339 45),Z5737,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2990,Z6908,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,(R Z3258 u128 128),Z7176,Z35⟩,⟨Z1144,Z4344,Z1144,Z1144⟩,⟨Z1894,Z5135,Z1894,Z1894⟩,⟨(R u113 Z2557 113),Z6180,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z265,Z3596,(R (R Z7361 u64 64) u128 128),Z265⟩,⟨Z1317,Z4551,Z1317,Z1317⟩,⟨(R (R Z2079 u72 72) u103 103),Z5493,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2751,Z6556,Z2751,Z2751⟩⟩,⟨⟨(R u79 Z550 79),Z3793,(R Z7614 u44 44),(R u79 Z550 79)⟩,⟨(R u29 Z1502 29),(R (R Z4799 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2237,(R Z5630 u103 103),Z2237,Z2237⟩,⟨Z2870,(R Z6772 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4015 u8 8) u72 72),(R Z7798 u44 44),(R Z959 u20 20)⟩,⟨Z1756,(R (R Z4863 u8 8) u72 72),Z1756,Z1756⟩,⟨(R u45 Z2394 45),(R Z5795 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3016,(R Z6975 u44 44),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R (R Z7226 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1175,Z4410,Z1175,Z1175⟩,⟨Z1953,Z5164,Z1953,Z1953⟩,⟨(R u113 Z2604 113),Z6244,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3645,(R (R Z7394 u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R Z1359 u92 92),Z4616,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2154,Z5540,Z2154,Z2154⟩,⟨Z2776,(R Z6604 u44 44),Z2776,Z2776⟩⟩,⟨⟨Z671,Z3850,(R Z7667 u44 44),Z671⟩,⟨(R u93 Z1534 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2291 u76 76),(R Z5672 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u49 Z2902 49),Z6843,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4034 u8 8) u72 72),(R (R (R Z7829 u44 44) u64 64) u128 128),(R u84 Z1019 84)⟩,⟨Z1801,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1801,Z1801⟩,⟨(R u80 Z2468 80),(R Z5835 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3042,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3439,(R Z7265 u44 44),(R u1 Z104 1)⟩,⟨Z1201,Z4459,Z1201,Z1201⟩,⟨Z1975,Z5430,Z1975,Z1975⟩,⟨(R Z2654 u20 20),Z6380,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u1 Z415 1),Z3696,(R (R Z7530 u64 64) u128 128),(R u1 Z415 1)⟩,⟨(R u28 Z1414 28),Z4676,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2180,Z5569,Z2180,Z2180⟩,⟨Z2802,Z6660,Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z3881,Z7743,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z4831 u8 8) u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2319 109),Z5707,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2962,Z6869,Z2962,Z2962⟩⟩,⟨⟨(R u93 Z1070 93),Z4144,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z4895 u8 8) u72 72),Z1834,Z1834⟩,⟨(R u113 Z2509 113),Z6000,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3081,Z7085,Z3081,Z3081⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3183,(R (R Z7144 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1128,Z4184,Z1128,Z1128⟩,⟨Z1862,(R Z5107 u103 103),Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z6108,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,Z7308,(R u1 Z195 1)⟩,⟨(R u29 Z1266 29),Z4520,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2042,(R Z5473 u103 103),Z2042,Z2042⟩,⟨(R u113 Z2713 113),Z6480,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z504,Z3759,(R (R Z7577 u64 64) u128 128),Z504⟩,⟨(R u93 Z1485 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,(R Z5609 u103 103),Z2220,Z2220⟩,⟨Z2843,(R Z6741 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4000 u8 8) u72 72),(R Z7776 u44 44),(R u84 Z923 84)⟩,⟨Z1723,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1723,Z1723⟩,⟨(R u109 Z2359 109),Z5750,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z2994,Z6912,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,(R Z7181 u44 44),(R u1 Z39 1)⟩,⟨Z1148,Z4358,Z1148,Z1148⟩,⟨Z1924,(R Z5140 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2576 49),Z6196,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3617,(R (R Z7369 u64 64) u128 128),(R Z270 u8 8)⟩,⟨Z1327,Z4576,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5517,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2757,(R (R Z6567 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z556 79),Z3800,(R (R Z7626 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u29 Z1506 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2241,Z5648,Z2241,Z2241⟩,⟨Z2878,Z6801,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z968 84),(R (R (R Z4019 u8 8) u72 72) u103 103),(R (R Z7807 u64 64) u128 128),(R u84 Z968 84)⟩,⟨Z1762,(R (R Z4867 u8 8) u72 72),Z1762,Z1762⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5801,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3026,(R Z6994 u44 44),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,Z7248,(R u65 Z71 65)⟩,⟨Z1181,Z4426,Z1181,Z1181⟩,⟨Z1960,Z5175,Z1960,Z1960⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3665,Z7492,Z300⟩,⟨(R u28 Z1370 28),(R Z4636 u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R Z2159 u44 44),Z5548,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2780,Z6620,Z2780,Z2780⟩⟩,⟨⟨Z696,Z3857,(R (R (R Z7672 u44 44) u64 64) u128 128),Z696⟩,⟨Z1553,(R (R Z4819 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u45 Z2297 45),Z5677,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2928 113),Z6850,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4039 u8 8) u72 72),(R (R Z7839 u64 64) u128 128),(R u84 Z1027 84)⟩,⟨(R Z1814 u103 103),(R (R Z4883 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2479 80),Z5872,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3046,(R (R Z7033 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,Z7269,(R u65 Z118 65)⟩,⟨Z1216,Z4466,Z1216,Z1216⟩,⟨Z1987,Z5436,Z1987,Z1987⟩,⟨Z2662,Z6412,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z441 65),Z3707,(R (R Z7538 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u28 Z1420 28),Z4703,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2185,Z5587,Z2185,Z2185⟩,⟨Z2807,Z6680,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3885,(R (R Z7747 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z4835 u8 8) u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2325 109),Z5719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2975,(R (R Z6877 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u93 Z1083 93),Z4152,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,(R (R Z4899 u8 8) u72 72),Z1846,Z1846⟩,⟨(R u113 Z2513 113),Z6012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7091,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3207 u128 128),(R Z7153 u44 44),(R u65 Z26 65)⟩,⟨Z1135,Z4325,Z1135,Z1135⟩,⟨Z1867,Z5116,Z1867,Z1867⟩,⟨(R u113 Z2549 113),Z6136,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,Z7320,(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z4530,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u8 8),Z5479,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2726 113),Z6533,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3763,Z7592,(R Z508 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2225,(R Z5617 u103 103),Z2225,Z2225⟩,⟨Z2852,Z6756,Z2852,Z2852⟩⟩,⟨⟨Z927,(R (R Z4005 u8 8) u72 72),Z7782,Z927⟩,⟨Z1735,(R (R Z4855 u8 8) u72 72),Z1735,Z1735⟩,⟨(R u109 Z2363 109),(R Z5764 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2998,Z6950,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,Z7203,(R u1 Z43 1)⟩,⟨Z1158,Z4366,Z1158,Z1158⟩,⟨Z1937,Z5147,Z1937,Z1937⟩,⟨(R u49 Z2586 49),Z6212,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,Z3632,Z7374,Z282⟩,⟨Z1350,(R Z4592 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z5523,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2768,(R Z6576 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z567 12),Z3826,(R (R Z7651 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),(R (R Z4807 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2273,Z5660,Z2273,Z2273⟩,⟨(R Z2887 u128 128),Z6813,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4024 u8 8) u72 72),(R (R Z7816 u64 64) u128 128),(R u84 Z972 84)⟩,⟨Z1773,(R (R Z4871 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2435,Z5806,Z2435,Z2435⟩,⟨Z3031,(R (R Z7008 u64 64) u128 128),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,Z7254,(R u1 Z90 1)⟩,⟨Z1190,Z4433,Z1190,Z1190⟩,⟨Z1966,Z5191,Z1966,Z1966⟩,⟨Z2626,Z6276,Z2626,Z2626⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z3677,Z7502,(R (R Z322 u8 8) u15 15)⟩,⟨Z1404,(R Z4644 u103 103),Z1404,Z1404⟩,⟨Z2170,Z5555,Z2170,Z2170⟩,⟨Z2784,(R Z6636 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z712 80),Z3873,Z7733,(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),(R (R Z4823 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2303 45),(R Z5684 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2942,Z6858,Z2942,Z2942⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R (R Z4044 u8 8) u72 72),(R (R Z7847 u64 64) u128 128),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1819,(R (R Z4887 u8 8) u72 72),Z1819,Z1819⟩,⟨(R u49 Z2495 49),Z5964,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3050,Z7039,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R Z7273 u44 44),(R u65 Z128 65)⟩,⟨Z1229,Z4476,Z1229,Z1229⟩,⟨Z2000,Z5445,Z2000,Z2000⟩,⟨Z2666,Z6428,Z2666,Z2666⟩⟩,⟨⟨Z459,Z3716,(R Z7550 u44 44),Z459⟩,⟨(R u28 (R u12 Z1429 12) 28),Z4718,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨Z2189,Z5591,Z2189,Z2189⟩,⟨Z2820,(R (R Z6700 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3978 u8 8) u72 72),(R Z7752 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1646 80),(R (R Z4839 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2331 45),Z5724,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2982,Z6884,Z2982,Z2982⟩⟩,⟨⟨Z1105,(R Z4160 u103 103),Z1105,Z1105⟩,⟨Z1850,(R (R Z4903 u8 8) u72 72),Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7097,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3232 u64 64),(R (R Z7162 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1140,Z4336,Z1140,Z1140⟩,⟨Z1871,Z5124,Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z6156,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3589,(R (R Z7342 u64 64) u128 128),Z247⟩,⟨(R u93 Z1299 93),Z4543,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,(R Z5485 u103 103),Z2068,Z2068⟩,⟨Z2743,(R Z6544 u44 44),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z515 12),Z3769,Z7607,(R u12 Z515 12)⟩,⟨(R u93 Z1497 93),(R (R Z4764 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2232,Z5622,Z2232,Z2232⟩,⟨(R Z2861 u64 64),Z6766,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z953,(R (R Z4010 u8 8) u72 72),(R (R Z7793 u64 64) u128 128),Z953⟩,⟨Z1750,(R (R Z4859 u8 8) u72 72),Z1750,Z1750⟩,⟨(R u45 Z2383 45),(R Z5790 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3006,Z6961,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,Z7212,(R u65 Z63 65)⟩,⟨Z1166,(R Z4390 u103 103),Z1166,Z1166⟩,⟨Z1947,Z5159,Z1947,Z1947⟩,⟨(R u49 Z2590 49),Z6228,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z3639,(R (R (R Z7382 u44 44) u64 64) u128 128),Z292⟩,⟨(R Z1355 u92 92),Z4604,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2133,Z5530,Z2133,Z2133⟩,⟨Z2772,Z6592,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3842,(R Z7660 u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1530 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2280,Z5668,Z2280,Z2280⟩,⟨(R Z2891 u128 128),Z6839,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z982,(R (R Z4030 u8 8) u72 72),(R (R (R Z7822 u44 44) u64 64) u128 128),Z982⟩,⟨Z1789,(R (R Z4875 u8 8) u72 72),Z1789,Z1789⟩,⟨(R (R Z2459 u16 16) u64 64),Z5815,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3035,(R (R Z7015 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R Z7258 u44 44),(R u1 Z100 1)⟩,⟨Z1197,Z4444,Z1197,Z1197⟩,⟨Z1971,Z5420,Z1971,Z1971⟩,⟨(R Z2650 u20 20),(R (R Z6292 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3689,(R (R Z7511 u64 64) u128 128),(R u79 Z343 79)⟩,⟨(R Z1409 u92 92),Z4662,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2176,(R Z5559 u103 103),Z2176,Z2176⟩,⟨Z2795,(R (R (R Z6649 u44 44) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3877,Z7739,(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 Z1581 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2314 109),Z5696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2953,(R Z6864 u44 44),Z2953,Z2953⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z4130,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1825,(R (R Z4891 u8 8) u72 72),Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z5989,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u28 Z3056 28),Z7054,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩⟩,⟨⟨⟨Z141,Z3496,(R (R (R Z7277 u44 44) u64 64) u128 128),Z141⟩,⟨Z1236,Z4500,Z1236,Z1236⟩,⟨Z2030,Z5453,Z2030,Z2030⟩,⟨(R u84 Z2670 84),Z6444,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u12 Z472 12),Z3724,Z7554,(R u12 Z472 12)⟩,⟨(R u29 Z1471 29),Z4726,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2211 u44 44),Z5596,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2834 u103 103),Z6713,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z883,(R (R Z3991 u8 8) u72 72),(R (R Z7758 u64 64) u128 128),Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4843 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2335 45),(R Z5730 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2986,Z6892,Z2986,Z2986⟩⟩,⟨⟨Z1114,Z4167,Z1114,Z1114⟩,⟨Z1854,Z5093,Z1854,Z1854⟩,⟨(R u113 Z2521 113),Z6068,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7111 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39572 ok39572)
