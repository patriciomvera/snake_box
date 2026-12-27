import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 14496235600) (lf 57349)) (node (lf 990895282651873420) (lf 918833285130903604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516157) (lf 7822230227550390878248) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 882795697320525860) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 11208351879) (lf 3350935) (lf 1153022668266995760) (lf 11208351879)) (node (lf 57727112241189) (lf 15033172035) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 8264952088618760306734) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 675614716265152520) (lf 1892547) (lf 1892547))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1062952877763674252) (lf 6715326497336932417564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933166948361) (lf 123157516910646) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 135249326424076) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301523) (lf 954849988058832926) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 6346436652957855711262) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513262256791060552) (lf 1071941932861472780) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664330421) (lf 972859988790345750) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1138823) (lf 3326231) (lf 140753327095916) (lf 1138823)) (node (lf 417827) (lf 1135007169977540662) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 11274928168) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1107976778201088038) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490004103) (lf 3342663) (lf 8560172056890246201400) (lf 13490004103)) (node (lf 57728185999369) (lf 86871619387416) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 112161863598126) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 8707601867903835865096) (lf 7852564549) (lf 7852564549))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 9297915703657241051164) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258756) (lf 9298113881832055013440) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127639757) (lf 134149948997646) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6715326495144419672198) (lf 11275624488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 7527055295275178770462) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308434414017740820) (lf 738675560972320788) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781943) (lf 11140464678) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 99517413499013) (lf 109962102161480) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 810742496161595436) (lf 8389107741) (lf 8389107741)) (node (lf 70925010280529) (lf 1044942876092203076) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1006739467) (lf 3539285) (lf 1062957271447371844) (lf 1006739467)) (node (lf 1400875) (lf 7527055291976643887128) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 105565196386356) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 7969876220142187741192) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 918823944382414872) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381430824) (lf 8264925057125391384604) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 59928820162573) (lf 1008922871206674510) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493358686254) (lf 127553281785876) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 101715094462613) (lf 954857689941966892) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 891797948437413910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1139544861982818492) (lf 15838576688) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1105927) (lf 3522863) (lf 9445561719338782097446) (lf 1105927)) (node (lf 127005338443943) (lf 13691805772) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309039) (lf 9298059827641410191404) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 140747891277904) (lf 876647) (lf 876647))) (node (node (lf 13758472331) (lf 3195235) (lf 1153030364848586822) (lf 13758472331)) (node (lf 59926672416805) (lf 105563317338136) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035937878814244998) (lf 9298167918430513791028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 878297595318222876) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864371) (lf 8265006121918684200988) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854107422429315212) (lf 85221278613512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17181802728) (lf 891794095449096212) (lf 17181802728) (lf 17181802728))) (node (node (lf 253979) (lf 918829992434565166) (lf 253979) (lf 253979)) (node (lf 106115288719541) (lf 8265096195010743402526) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 13288824902) (lf 1777753) (lf 1777753)) (node (lf 17249050849) (lf 13153992772) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 16375513168) (lf 90119)) (node (lf 10551960965571011592206) (lf 12080144436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1007677) (lf 7379517376979811090472) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 1062939680268189732) (lf 1007711) (lf 1007711))) (node (node (lf 13356032135) (lf 3506497) (lf 1098986069003108400) (lf 13356032135)) (node (lf 31338833174537) (lf 16913031292) (lf 31338833174537) (lf 31338833174537)) (node (lf 11806492703664705568816) (lf 819750794927980590) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 9127198728) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3228021) (lf 11745222791) (lf 11745222791)) (node (lf 26941189349415) (lf 711654508266242076) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 900825483825446976) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458493610) (lf 828739302619283468) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985504407) (lf 13087522846) (lf 100615985504407) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 7822176178857304195102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1990867) (lf 738675560569667598) (lf 1990867) (lf 1990867)) (node (lf 1135041812513849524) (lf 91270471270436) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1204363) (lf 3391773) (lf 747687701318516772) (lf 1204363)) (node (lf 1466531) (lf 918839882200670272) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 9298167911833444024360) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 108862053597232) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268778629) (lf 3490125) (lf 972878680488017976) (lf 10268778629)) (node (lf 101716168335497) (lf 92369177608216) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663171) (lf 11677581358) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296242312) (lf 112163608428616) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980484301) (lf 8781388847497343172622) (lf 16980484301) (lf 16980484301))) (node (node (lf 48929945346069) (lf 783720904101576748) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104703966975552176150) (lf 95668115193886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 882790749048438804) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007731) (lf 118758396592166) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 9445615761434799013924) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 13422362691) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980123837) (lf 7084369473998944649260) (lf 16980123837) (lf 16980123837)) (node (lf 1585337444088922192) (lf 1153029265336860699) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 13624254603) (lf 3391835) (lf 8560262135479863541828) (lf 13624254603)) (node (lf 15772000427) (lf 95667712540696) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 918833285265195060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 9445615746041636225032) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 107212584894488) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 7527082315773431414812) (lf 3691405331) (lf 3691405331)) (node (lf 12249124497688531386380) (lf 1135030259721961550) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 135249863294996) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007063) (lf 11543085091) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558581) (lf 7822284265248361283614) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564352151) (lf 1098963531296833558) (lf 14564352151) (lf 14564352151)) (node (lf 140753999085758) (lf 17180917808) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 9445615762534310641702) (lf 4764803079)) (node (lf 127005875364007) (lf 1135019269370642508) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 9298077842039919706156) (lf 12953575599) (lf 12953575599)) (node (lf 876611) (lf 1062977065811017832) (lf 876611) (lf 876611))) (node (node (lf 11610988677) (lf 3228009) (lf 8707908146763358076998) (lf 11610988677)) (node (lf 90673421238059478307651596) (lf 112160387203096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 7822284278442500816950) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760168) (lf 8781713103371979554824) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7822122132367603810436) (lf 10940022812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028331806735) (lf 698139315498287116) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662547) (lf 1153002877057892372) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 954858784151855150) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 9298167906335885885470) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287234073) (lf 14496522328) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 130855037943876) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 134154915053656) (lf 548875)) (node (lf 105014031999119) (lf 864791194952532022) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 105564391079976) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635))) (node (node (lf 9740061028098481635332) (lf 3195205) (lf 1098997064119550000) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 6715317487938654404632) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115624304824) (lf 7527136368864564609070) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 9127460872) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3252619) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 9297870667660967264284) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 81373390077966) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282175639) (lf 783718705078321192) (lf 12282175639) (lf 12282175639)) (node (lf 9002857884217955877012) (lf 6715389548831227346974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610195) (lf 891797947900542990) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 108862657576996) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3522845) (lf 8781397866791225835556) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 882806692436803640) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 110511187370117) (lf 3457359) (lf 9002983986652628320312) (lf 110511187370117)) (node (lf 128105521160357) (lf 7084324427007554584600) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943860034904130) (lf 9298167915131978907694) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1098953083654111240) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 878294296514854936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664260750) (lf 94568469331996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15772262603) (lf 138551887888456) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 90169885884436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 878307491996762156) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 810734799580200990) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 1044920335634071572) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020102025499227619388) (lf 134151559610406) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 9003056033251550101540) (lf 13221568645)) (node (lf 30239724216359) (lf 112155421147171) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 864785691690139692) (lf 12684992669) (lf 12684992669)) (node (lf 15101296856) (lf 1044943975603830854) (lf 15101296856) (lf 15101296856))) (node (node (lf 1155085) (lf 3318163) (lf 9445705851019532632132) (lf 1155085)) (node (lf 8633859947400709554314) (lf 9297969744653746339864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 9298077846437966217268) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8707754990291166740488) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 10201096216) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 9297969746852769595420) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 138553498501216) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960233) (lf 7231952420594004721684) (lf 16040960233) (lf 16040960233))) (node (node (lf 119309428007049) (lf 1135001675037114412) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558553) (lf 109961766567966) (lf 35737953558553) (lf 35737953558553)) (node (lf 14161600663) (lf 11141079078) (lf 14161600663) (lf 14161600663)) (node (lf 2105473) (lf 118759604551736) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 9003056034351061729318) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 1597518) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 1135001672419491884) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1108016360619688046) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758734477) (lf 3178861) (lf 1098997064119550032) (lf 13758734477)) (node (lf 130303739125901) (lf 8265096191712208519192) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353596925313064) (lf 9445840926023005159432) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 7822230220957885309060) (lf 783715955963707422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 112160655638556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 85221546786828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 10066722838) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279055281468424204) (lf 13087653934) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 101716973658265) (lf 8264916056523206393896) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564368585) (lf 16375513115) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 13288210502) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 135255500439656) (lf 1138821)) (node (lf 104464276209806) (lf 12215148598) (lf 104464276209806) (lf 104464276209806)) (node (lf 1548467) (lf 109962437656616) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131))) (node (node (lf 9740205152083657170950) (lf 3162439) (lf 1153049056546455600) (lf 9740205152083657170950)) (node (lf 57727112224777) (lf 85772107743256) (lf 57727112224777) (lf 57727112224777)) (node (lf 140750441922744) (lf 109962840309806) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149))) (node (node (lf 9530605704) (lf 3187075) (lf 9530605704) (lf 9530605704)) (node (lf 91276186993368266130636814) (lf 756690504540028956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906181) (lf 12885540928) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788191944442740780) (lf 108861181181966) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 100615985488007) (lf 918841537642201128) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796951) (lf 7822194193255813709854) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327403610133) (lf 1071941932995690510) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023667) (lf 129753378816036) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 891802890870849572) (lf 1409359877)) (node (lf 95119098552453) (lf 1135012670153392192) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 9297942734051098345516) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1071957876786708536) (lf 1843297) (lf 1843297))) (node (node (lf 13490266249) (lf 3244369) (lf 9002902928456405270596) (lf 13490266249)) (node (lf 1044936279962468516) (lf 8264916047727113371672) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 97926681115943859833552900) (lf 9297978767246163886132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 828737103596027912) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190542357) (lf 810737553325326360) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 7084333436405832597532) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679437) (lf 116561923440716) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 918828892922937388) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015642742935) (lf 7084369466302363254814) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 738675561106538518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153060609204256988) (lf 13288128560) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 1044926379994775590) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 954875284275494988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1153030364848939078) (lf 843877) (lf 843877))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 972886377069412422) (lf 9887797121270128132100)) (node (lf 59926672416811) (lf 100065759117336) (lf 59926672416811) (lf 59926672416811)) (node (lf 12027736542807803314182) (lf 8265096207105371308084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1044909887320621064) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 756694358065217564) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 9297978754052024352796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097464516) (lf 738675560167014408) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753462198504) (lf 7305793440084505690132) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7969822186296669536392) (lf 878300895061114926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 112160789856286) (lf 31339638497305) (lf 31339638497305)) (node (lf 118761350283414) (lf 12349038648) (lf 118761350283414) (lf 118761350283414)) (node (lf 17249050817) (lf 134152767569976) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 101160438923312) (lf 10134560903)) (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (node (lf 1564831) (lf 138550008840236) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 1153055653616320592) (lf 7527046286980775231620)) (node (lf 130304812884109) (lf 138548666662936) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933703852101) (lf 1008906378532208694) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241449) (lf 101164465455116) (lf 15638241449) (lf 15638241449))) (node (node (lf 30238650327047) (lf 918821190502998046) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322573477) (lf 8265096193911231774748) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 85221547048972) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 134150485868566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121508719730829) (lf 864790095440904244) (lf 121508719730829) (lf 121508719730829)) (node (lf 864792845495992472) (lf 783718699374067752) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564270233) (lf 17180917883) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 130855172161606) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 15570108496) (lf 90117)) (node (lf 8117414155484147122316) (lf 107214463942708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499763) (lf 8264952085320225423400) (lf 499763) (lf 499763)) (node (lf 1008925627771322520) (lf 891802896575283236) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 13355835527) (lf 3375425) (lf 891820483057057840) (lf 13355835527)) (node (lf 31339370061863) (lf 15033983072) (lf 31339370061863) (lf 31339370061863)) (node (lf 96718788228421268288241712) (lf 98967723868206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 8707538817509052563464) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 3482023) (lf 10671480971) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 9298167919530025418806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 140746884644876) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615582834835) (lf 1008893184392585246) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 6420223629252828135454) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745107) (lf 698140415144149006) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 1153003976569520150) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1204359) (lf 3408153) (lf 135255903092846) (lf 1204359)) (node (lf 1351843) (lf 900825489529700416) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 8265096200508301541416) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 101158828245019) (lf 15101304989) (lf 15101304989))) (node (node (lf 92919001325703) (lf 3391821) (lf 8707746009480191049784) (lf 92919001325703)) (node (lf 101716168335525) (lf 9297870665461944008728) (lf 101716168335525) (lf 101716168335525)) (node (lf 680003) (lf 9298077843139431333934) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 9002749773083725561864) (lf 7852564517) (lf 7852564517))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 972888033719779464) (lf 123158187999296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484325) (lf 135249460641806) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253401) (lf 13087604776) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 783713201815928862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 747682760227078164) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023607) (lf 101166210285606) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 7305793448880598712356) (lf 4630618117)) (node (lf 125906229502117) (lf 109964249645128) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 8264952087519248678956) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450662480) (lf 1062957274601717828) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 2885787659) (lf 3178841) (lf 1071964470836330564) (lf 2885787659)) (node (lf 3154485291) (lf 783709903281045528) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 8560172030501967134728) (lf 7047274567) (lf 7047274567))) (node (node (lf 83417800140907063963435012) (lf 918817891968114712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369129474381414440) (lf 95667980976156) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 59928551661581) (lf 14227767374) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958123) (lf 129752305074196) (lf 1958123) (lf 1958123))) (node (node (lf 119307280507029) (lf 954857684640227372) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 85222218137622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249001711) (lf 15972810800) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 882796791798988838) (lf 1006706695)) (node (lf 100616656707719) (lf 1135019264605519907) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309023) (lf 918828887218683948) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 1044953871208480856) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3309923) (lf 8560262136579375169606) (lf 112710479093899)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 138550545711156) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 9445705818034183798792) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136348821) (lf 810737553593761820) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987412517) (lf 105563585773596) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097415308) (lf 74775045734408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986913395) (lf 8560181044298291658772) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 918841538044854318) (lf 1286299) (lf 1286299)) (node (lf 101717107974313) (lf 116558836432926) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287332425) (lf 13288562758) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249050817) (lf 118760409858116) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 16509747280) (lf 155655)) (node (lf 10551960982613777399830) (lf 13087703092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516147) (lf 8264961092519480180776) (lf 516147) (lf 516147)) (node (lf 680011) (lf 1071946881670430756) (lf 680011) (lf 680011))) (node (node (lf 7305658333200028598407) (lf 3522881) (lf 1153029265336860720) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 6346382606463792283672) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806492703664571351088) (lf 8264961095818015064110) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990851) (lf 101164197019656) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 3277173) (lf 11745353871) (lf 11745353871)) (node (lf 26941189349391) (lf 7822131141761518780444) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745161) (lf 109964048269376) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 8707691942095406694412) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 1134996726899245086) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 92369580261406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 747682759824424974) (lf 1728659) (lf 1728659)) (node (lf 1103514964915290292) (lf 11006246948) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335435) (lf 3440925) (lf 6789149506826970382372) (lf 1335435)) (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 855787295240175770) (lf 138549740404776) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353229) (lf 10402529328) (lf 16980353229) (lf 16980353229))) (node (node (lf 11342520453) (lf 3539277) (lf 1062950674377605176) (lf 11342520453)) (node (lf 128105521160359) (lf 6420241640352802766872) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728707) (lf 1135002771931119662) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 9002758780282980319240) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 855780147877691534) (lf 7527046286976412385308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663051) (lf 13422411848) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 828740400520232974) (lf 16980484269) (lf 16980484269))) (node (node (lf 31337759301641) (lf 810742501865848876) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 9297942726354516951070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007239381) (lf 891797948303196180) (lf 134705007239381) (lf 134705007239381)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 7969885242734605287460) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 13423370312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 819749695416352812) (lf 12685058221) (lf 12685058221)) (node (lf 1585337444088873040) (lf 1153029267149291588) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 11476787339) (lf 3473755) (lf 8707836088069808390212) (lf 11476787339)) (node (lf 11745452171) (lf 9297942723055982067736) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 7822338320538517733428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 891787498379329544) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108257235091) (lf 954852741401444376) (lf 117108257235091) (lf 117108257235091)) (node (lf 7717969971) (lf 810733700068573212) (lf 7717969971) (lf 7717969971)) (node (lf 12249124496039062568972) (lf 16912449614) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958063) (lf 140747421515796) (lf 1958063) (lf 1958063))) (node (node (lf 101715094446217) (lf 11544059948) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 8265006123018195828766) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577667271) (lf 11007123492) (lf 16577667271) (lf 16577667271)) (node (lf 17181884606) (lf 107764488110136) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 1153012772662542374) (lf 1543626759)) (node (lf 127005338427527) (lf 116553870327843) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575583) (lf 954857684640317484) (lf 12953575583) (lf 12953575583)) (node (lf 876579) (lf 1071984265065775208) (lf 876579) (lf 876579))) (node (node (lf 13758472325) (lf 3260777) (lf 9445777909713082318918) (lf 13758472325)) (node (lf 90673421238057828838834188) (lf 1008889885857792024) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 9003074032256896827400) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 9298059818845317169180) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197523471) (lf 10403020812) (lf 61028197523471) (lf 61028197523471)) (node (lf 1108019665060905138) (lf 9002983966861419020308) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1286173) (lf 11677319203) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 138549069316126) (lf 101717107875993) (lf 101717107875993)) (node (lf 1549287205720621080) (lf 15570526312) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 135254426697816) (lf 548883)) (node (lf 855771350710796430) (lf 107214598160438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007667) (lf 9298023796645367906344) (lf 1007667) (lf 1007667)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587))) (node (node (lf 9740205143286557491204) (lf 3227973) (lf 1153040260453302320) (lf 9740205143286557491204)) (node (lf 57727649128485) (lf 7084252369413516525592) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620231151800) (lf 864786791201767470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 118756383326216) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722761) (lf 3309943) (lf 9597722761) (lf 9597722761)) (node (lf 61026184060943) (lf 6641584557038233780252) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906183) (lf 112163071557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788191944845590604) (lf 9529851918) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 100615985488019) (lf 878297596123529256) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158293) (lf 85221681266702) (lf 64327135158293) (lf 64327135158293)) (node (lf 205616661282918) (lf 11006509092) (lf 205616661282918) (lf 205616661282918)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 12886237248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 783720898397323308) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 891813891691561016) (lf 6510338127) (lf 6510338127))) (node (node (lf 110512261111941) (lf 3539279) (lf 891820483728162884) (lf 110512261111941)) (node (lf 128104447385737) (lf 7527046284777389129752) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926090784102505085681668) (lf 138550143057966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1152996279987863560) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 774708756306296856) (lf 1220629) (lf 1220629)) (node (lf 1071961176664227982) (lf 9297933718055750565916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980235) (lf 1008918473160114252) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 91269397528596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48929945329673) (lf 900814494413422636) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 8264952079822667284510) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 1071941933398343700) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102025499227553852) (lf 135251071254566) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 9445777891021384646692) (lf 10000375941)) (node (lf 30239724199943) (lf 112161125417036) (lf 30239724199943) (lf 30239724199943)) (node (lf 16980091053) (lf 7822284272944942678060) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652184) (lf 1062958374113345606) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 24740957888523) (lf 3375457) (lf 9445777908613570691140) (lf 24740957888523)) (node (lf 1417261) (lf 7084369463003828371480) (lf 1417261) (lf 1417261)) (node (lf 12027736546106405347394) (lf 954862082686828596) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16577798375) (lf 9002902895471056437256) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657349) (lf 13087473688) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308936883) (lf 7527091322972686172188) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 698134917183275016) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936173) (lf 7305739396888977145876) (lf 17248936173) (lf 17248936173))) (node (node (lf 828746454143238280) (lf 1135001672419401772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 9298059819944828796958) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577618071) (lf 1269808) (lf 16577618071) (lf 16577618071)) (node (lf 70926889394241) (lf 127555697705016) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 9445777892120896274470) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 138546787237955) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564855) (lf 116559775957036) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 8707493781512778776584) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3195245) (lf 1153040260453302352) (lf 112710479093893)) (node (lf 103915460010125) (lf 116558433779736) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745223) (lf 918834384776822838) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 81373255860236) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 9298077833243826683932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 828747552983023628) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724936101522781798452) (lf 101165136543766) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10478020865789331144716) (lf 1135002774548742190) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288604825) (lf 94569274638376) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 16375570548) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 118760544075846) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 140753058660456) (lf 1204357)) (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 8265060171711282511912) (lf 1548459) (lf 1548459)) (node (lf 120960373571738) (lf 1062940781927301158) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9740205152083657170948) (lf 3211591) (lf 7305793459875714990136) (lf 9740205152083657170948)) (node (lf 31339370061833) (lf 9297861658262689251352) (lf 31339370061833) (lf 31339370061833)) (node (lf 140750441906360) (lf 918829986730311726) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852630117) (lf 135249057988616) (lf 7852630117) (lf 7852630117))) (node (node (lf 1163404) (lf 3219847) (lf 1163404) (lf 1163404)) (node (lf 91277957943850287122169894) (lf 7822176177757792567324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502109321) (lf 1135012667535769664) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484331) (lf 9530114062) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671546503) (lf 92369916117032) (lf 10671546503) (lf 10671546503)) (node (lf 31339772698647) (lf 8264916051025648255006) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 698140415546802196) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 134151425392676) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 1044925280483147812) (lf 2483101701)) (node (lf 125905692598437) (lf 1135012667535679552) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 891820488761327684) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 110512261243017) (lf 3375445) (lf 9445624786226239815748) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 94568200896536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117111747322053) (lf 7527136372163099492404) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 9445561702846107680776) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801155093) (lf 819744752580083736) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605737) (lf 7379481341585722294300) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551710733) (lf 123158993305676) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648378493627318350) (lf 108861583835156) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10330573028832560988180) (lf 918841537910636588) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 819741998834958366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 747682760361295894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153060609204256956) (lf 655408) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 1098969576328527910) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 13690830883) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 7527172396562072010796) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 127553751547984) (lf 876645) (lf 876645))) (node (node (lf 9887797121271134789636) (lf 3514795) (lf 1044943972181082182) (lf 9887797121271134789636)) (node (lf 24741897609229) (lf 7527136356769936703512) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736546106338197510) (lf 116560312827956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 1062924286098538504) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235077) (lf 878294296783290396) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 747682759421771784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15973843176) (lf 882786896194338836) (lf 15973843176) (lf 15973843176))) (node (node (lf 972878684850667656) (lf 819750800632234030) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953443865) (lf 954849988058923038) (lf 35737953443865) (lf 35737953443865)) (node (lf 135254427451542) (lf 13153894427) (lf 135254427451542) (lf 135254427451542)) (node (lf 2105569) (lf 135252279214136) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 1044936275599491120) (lf 11208302727)) (node (lf 26940786663461) (lf 1135023665269669972) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 6715425586424339398702) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3244399) (lf 1153056753127964752) (lf 1171471)) (node (lf 846771849111306380) (lf 6346391615862070296604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874309) (lf 12214452278) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 107761535320076) (lf 15638012073) (lf 15638012073))) (node (node (lf 10256632915856673923090) (lf 918841536971112478) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 103916265447589) (lf 116558702215196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513254010252525640) (lf 972862741059141644) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 134706483601589) (lf 135249997512726) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 846763051944411276) (lf 900818892459933748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 833265998702641304) (lf 8264925063722461151272) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622493385) (lf 747687708499165220) (lf 123709622493385) (lf 123709622493385)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 15838576720) (lf 286725)) (node (lf 1302559) (lf 954862087988478004) (lf 1302559) (lf 1302559)) (node (lf 499755) (lf 98967321215016) (lf 499755) (lf 499755)) (node (lf 778323) (lf 1044925283906158628) (lf 778323) (lf 778323))) (node (node (lf 11208417415) (lf 3408193) (lf 107757508788272) (lf 11208417415)) (node (lf 26940786663433) (lf 16912769148) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806492703664705601592) (lf 9297969756748374245422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 1062952877763625100) (lf 7379409283991684235292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333810761) (lf 138550679928886) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 828739301008605196) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 10940039198) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 7379454321087469649950) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 8707908120375079010326) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1335431) (lf 3424537) (lf 135256305746036) (lf 1335431)) (node (lf 1368227) (lf 900825483422752832) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 116559507521576) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 101165472088112) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370119) (lf 3440973) (lf 9445615772429915291704) (lf 110511187370119)) (node (lf 92919941079177) (lf 6641584554839210524696) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 954858784151945262) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 9445471630853560107016) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 105015105872015) (lf 6641602571436743295004) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 9298167925027583557696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 140747018862606) (lf 15906676941) (lf 15906676941))) (node (node (lf 13745439023113) (lf 1134999476013858856) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 7822203200455068467230) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 85222083657748) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 107763280150566) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 7969876235535350530084) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 954873083104755784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1071964473856475204) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3277145) (lf 1098986069003206724) (lf 9597722763)) (node (lf 11745468587) (lf 7822203197156533583896) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 900818886755680308) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 8707745983091911983112) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840614172431630340) (lf 918841536568459288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 9297942725255005323292) (lf 1466419) (lf 1466419)) (node (lf 12249124497688531386436) (lf 1135023662652096590) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943791) (lf 130851816718356) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462601) (lf 1008900885470511148) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564352199) (lf 1044920335768289302) (lf 14564352199) (lf 14564352199)) (node (lf 17248936127) (lf 16375513136) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 7969876236634862157862) (lf 1543577607)) (node (lf 127005875314855) (lf 1135019267223158860) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228243487) (lf 8265060173910305767468) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 1071975468972752984) (lf 843843) (lf 843843))) (node (node (lf 112711552835723) (lf 3178857) (lf 9002983994349209714758) (lf 112711552835723)) (node (lf 59926403915789) (lf 9298059816646293913624) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 7527136373262611120182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 8707908112678497615880) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 918823944650850332) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412501) (lf 9298023790048298139676) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806791) (lf 1062934733338279944) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679219) (lf 972858889278717972) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302683) (lf 95668451000366) (lf 1302683) (lf 1302683)) (node (lf 101717107974297) (lf 9298113863140357341214) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 1269840) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 127556503011396) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 17180917840) (lf 548871)) (node (lf 10551960982613777399822) (lf 1135006073083625524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516123) (lf 100066832859176) (lf 516123) (lf 516123)) (node (lf 12765696389844098957338) (lf 1098968479434702884) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 1122313) (lf 3547567) (lf 1153030364848504880) (lf 1122313)) (node (lf 57727112241161) (lf 6420169582758764707864) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744825) (lf 100067235512366) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3162487) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060971) (lf 8264852999531353325596) (lf 61026184060971) (lf 61026184060971)) (node (lf 119310502125765) (lf 9298059838636526469184) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478765) (lf 8707908114877520871436) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615582834823) (lf 774711505823563816) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 6420241643651337650206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 85221681004558) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 101166076067876) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597579) (lf 3473693) (lf 8560036937906308562980) (lf 1597579)) (node (lf 29140078370853) (lf 954868679756505152) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 6641611587432091074604) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 127553751547952) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490004101) (lf 3359055) (lf 1098979471933440056) (lf 13490004101)) (node (lf 128104447402121) (lf 6641602569237720039448) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 116559910174766) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 9445480638052814864392) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 734172511369134104) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664260774) (lf 774704903049543708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302231115) (lf 116561655005256) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 9445615749340171108366) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945346057) (lf 878300894926897196) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 7084360459103108497438) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 85222083919892) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926889558125) (lf 129753513033766) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 9002983975657512042532) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 1135017068199903304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 1153029265337311300) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13624270987) (lf 3490139) (lf 8781623064364780814404) (lf 13624270987)) (node (lf 15772016811) (lf 8264952076524132401176) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 8265060178308352278580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 7969885227341442498568) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 954846689523949592) (lf 99516339626131) (lf 99516339626131)) (node (lf 92487031301390908245950482) (lf 8264952078723155656732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12249124497688531337228) (lf 123159530176596) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040943791) (lf 828743699055116308) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280490633) (lf 11543273516) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813337) (lf 105563719991326) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564253847) (lf 11006861348) (lf 14564253847) (lf 14564253847)) (node (lf 17181819070) (lf 108863999754296) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 9002983976757023670310) (lf 2617368583)) (node (lf 127005875298439) (lf 116553870327875) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581247) (lf 1008900880974069804) (lf 1581247) (lf 1581247)) (node (lf 942147) (lf 1099005862830047336) (lf 942147) (lf 942147))) (node (node (lf 11611119757) (lf 3309929) (lf 1044953867785797712) (lf 11611119757)) (node (lf 95119232770189) (lf 10201186328) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852103) (lf 105565330604086) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 9445804897225986129928) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 918820091125661724) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 738675560435449868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157))) (node (node (lf 1279038238836817932) (lf 11678277678) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288703145) (lf 6420241649148895789096) (lf 106115288703145) (lf 106115288703145)) (node (lf 1549291054346862616) (lf 15838961772) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 140751984918616) (lf 77978150488493595035746308)) (node (lf 87421510402190) (lf 954863187500105782) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124558540946620442) (lf 7527172394363048755240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 91269867634726) (lf 1728715) (lf 1728715))) (node (node (lf 9740205152082650513412) (lf 3293509) (lf 1062977062656868400) (lf 9740205152082650513412)) (node (lf 31338833158153) (lf 702645109988229144) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349))) (node (node (lf 9530605704) (lf 3342711) (lf 9530605704) (lf 9530605704)) (node (lf 25841409253391) (lf 7379454319987958022172) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125705) (lf 9298077853035035983936) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429720636300764741676) (lf 101164599672846) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546515) (lf 810740302842593320) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 7527046288075924013086) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 1044920335231418382) (lf 64327403610181) (lf 64327403610181)) (node (lf 1684411689229664310) (lf 118758262374436) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1089541) (lf 3408159) (lf 9445480653445977653284) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 12885450816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 101165472284728) (lf 6510338079) (lf 6510338079))) (node (node (lf 11342651529) (lf 3178833) (lf 7969885260326791331908) (lf 11342651529)) (node (lf 128105521160329) (lf 774702704026288152) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 7231952413996934955016) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190509587) (lf 783715955561054232) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189365801) (lf 6641611578635998052380) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772246155) (lf 13690847308) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 9932505108) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48932092846101) (lf 900814488306475052) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669463) (lf 98966650126366) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 10403102742) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 12348489776) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 828753594659766310) (lf 11074117765)) (node (lf 56628540203047) (lf 954875282128011340) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091037) (lf 8265006130714777223212) (lf 16980091037) (lf 16980091037)) (node (lf 17181712604) (lf 1098987171132375110) (lf 17181712604) (lf 17181712604))) (node (node (lf 24740957888517) (lf 3408225) (lf 9445804930211334963268) (lf 24740957888517)) (node (lf 26941055131685) (lf 7822239225953552613400) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027628456416746422278) (lf 1008905279020580916) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638257863) (lf 9445624753240890982408) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339658901) (lf 1134996726496591896) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 8264961085922410414108) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 10402988040) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936169) (lf 828743700665794580) (lf 17248936169) (lf 17248936169))) (node (node (lf 972861642219094152) (lf 1135014320024813612) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 918821190637289502) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577519767) (lf 1007664) (lf 16577519767) (lf 16577519767)) (node (lf 2105597) (lf 129754720993336) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 882806686598234160) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 14228414548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819226783) (lf 9298113870836938735660) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 8707502788712033533960) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3244397) (lf 1062977062656868432) (lf 112711552835717)) (node (lf 130304812884133) (lf 9298113859841822457880) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 8265060179407863906358) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 90169349013516) (lf 15638257833) (lf 15638257833))) (node (node (lf 30238650343447) (lf 864780749256523806) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 10469621788) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 882790748511567884) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724904574675183108148) (lf 108861718052886) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 103914386137229) (lf 1135014320159031342) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084382990303170461848) (lf 7379481348182792060968) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101272265) (lf 16510050422) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 134156257230956) (lf 1335429)) (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 112161460944936) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 1071947981182058534) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268778631) (lf 3227975) (lf 882806687403638840) (lf 10268778631)) (node (lf 57728186064937) (lf 7084261376612771282968) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 7822338317239982850094) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 140746616209416) (lf 7315693637) (lf 7315693637))) (node (node (lf 1163400) (lf 3375485) (lf 1163400) (lf 1163400)) (node (lf 91277957943850287122169870) (lf 8264898035527627112476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 8265096213702441074752) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 129751902421006) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282224791) (lf 107213658636328) (lf 12282224791) (lf 12282224791)) (node (lf 65424767508503) (lf 94568603549726) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544182333624451366932) (lf 9932333076) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577880247) (lf 135250937036836) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 1098968476816900132) (lf 4630585349)) (node (lf 99517145063557) (lf 918844280247222339) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 7379508371979579588652) (lf 4094009373) (lf 4094009373)) (node (lf 70925010329689) (lf 107762542051396) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 7379454317793297612932) (lf 3391829) (lf 972885277557784644) (lf 7379454317793297612932)) (node (lf 1044936279962468488) (lf 9297933715856727310360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 125907840344261) (lf 864790089736650804) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465157) (lf 864780748853870616) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681343016) (lf 7527055294175667142684) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 59928820162629) (lf 9298167931624653324364) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503516619794991923246) (lf 9932767252) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330573028832560971784) (lf 94568939372588) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 7822239229252087496734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 85222217875478) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153060609204125884) (lf 14496235568) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 1153012772662280230) (lf 13221798021)) (node (lf 100617059377319) (lf 13691543628) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 900814488709169196) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 129752774836304) (lf 827459) (lf 827459))) (node (node (lf 10537246859) (lf 3539297) (lf 1062958370958999622) (lf 10537246859)) (node (lf 59926403964941) (lf 864774696573861912) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 9298113875234985246772) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 1098953083654373384) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136316053) (lf 774708756574732316) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 864776895597117468) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062962225558880396) (lf 85221278351368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17181819116) (lf 8560172037099036901396) (lf 17181819116) (lf 17181819116))) (node (node (lf 972878684850651272) (lf 864786796906020910) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11511025036863824265240) (lf 10603839518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135254427353238) (lf 13154607172) (lf 135254427353238) (lf 135254427353238)) (node (lf 2105537) (lf 140749837434936) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 1062950674377408560) (lf 13355786375)) (node (lf 31338833174565) (lf 1135023667417153620) (lf 31338833174565) (lf 31338833174565)) (node (lf 70922862567481) (lf 7527082325669036064814) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925351) (lf 666607517010395144) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3285391) (lf 9445777919608686968920) (lf 25840603750411)) (node (lf 1062952877763674276) (lf 6420178592157042720796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 116560447045686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 9395896332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10256632912558071889926) (lf 86866653634590) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 123155772080156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791076940) (lf 1044920335097200652) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 139104664461525) (lf 140747555733526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990878240020267148) (lf 900827139937992756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495894168) (lf 95668786282536) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709622493337) (lf 90170355744804) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178761) (lf 135253218738246) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 15972810832) (lf 548869)) (node (lf 10551816850382935736334) (lf 12080930868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499739) (lf 9297969753449839362088) (lf 499739) (lf 499739)) (node (lf 778315) (lf 1062939682415673380) (lf 778315) (lf 778315))) (node (node (lf 13355901063) (lf 3440961) (lf 972885277557686320) (lf 13355901063)) (node (lf 57727649128487) (lf 16912449603) (lf 57727649128487) (lf 57727649128487)) (node (lf 11806492703664705601584) (lf 7527091332868290822190) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3195253) (lf 10671480967) (lf 10671480967)) (node (lf 1433647) (lf 7526983236581629083676) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 7527172407557188288576) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 7231952416195958210572) (lf 16040943819) (lf 16040943819))) (node (node (lf 87421443301511) (lf 10603749406) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322458773) (lf 756691604051656734) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 9530466318) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 9445777883324803252246) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1597575) (lf 3375389) (lf 140753998184566) (lf 1597575)) (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 1466523) (lf 123156577386536) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 107762541953072) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261111943) (lf 3457357) (lf 891813886658396216) (lf 110512261111943)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 1008901980485697582) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 6789149491433807593480) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 6715389547731715719196) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044953874296258696) (lf 138551351017536) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906676909) (lf 6125057700878335901710) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301653) (lf 1135014319756378152) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 8264925058224903012382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 828747553519894548) (lf 134704470319301) (lf 134704470319301)) (node (lf 1024123) (lf 11140726822) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 9002893903664964468772) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 13423108168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559197) (lf 9297969755648862617644) (lf 12953559197) (lf 12953559197)) (node (lf 1585337444088922200) (lf 1098986069003108379) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 11476770955) (lf 3359067) (lf 1153029265336959044) (lf 11476770955)) (node (lf 11611234443) (lf 8264925054926368129048) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 109963242962996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 9002893888271801679880) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657363) (lf 83568118751256) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 7084360458003596869660) (lf 3691421747) (lf 3691421747)) (node (lf 12248998395249496195084) (lf 15033172046) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958119) (lf 134150351650836) (lf 1958119) (lf 1958119))) (node (node (lf 119307280507017) (lf 1008913530458210348) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515577) (lf 864777995108745246) (lf 1515577) (lf 1515577)) (node (lf 16577667283) (lf 1071941933532561430) (lf 16577667283) (lf 16577667283)) (node (lf 17181884654) (lf 16509747248) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 1153040260453589080) (lf 843811) (lf 843811))) (node (node (lf 10537246853) (lf 3211625) (lf 9445705852119044259910) (lf 10537246853)) (node (lf 90671650296583557193433100) (lf 918817892102406168) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 864791189248278582) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353597059760200) (lf 9445777875628221857800) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6641530511650192507012) (lf 954852741669879836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 900805692616146972) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523106831) (lf 698136016963354636) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 1044916484390387732) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 107214061289518) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 123155906297886) (lf 106115288719529) (lf 106115288719529)) (node (lf 48933972287513) (lf 14496784472) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 127557845188696) (lf 155659)) (node (lf 86441664369572064459407374) (lf 1135006070465912884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1007679) (lf 8265006128515753967656) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 91269867372582) (lf 1810643) (lf 1810643))) (node (node (lf 40134926082057) (lf 3178821) (lf 118753162035248) (lf 40134926082057)) (node (lf 31339370061861) (lf 6641530511643681980440) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728441) (lf 9297978763947629002798) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 108860778528776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3211639) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 86871887822876) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 918839882334961728) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 9445777877827245113356) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893319) (lf 878296496611885096) (lf 10268893319) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 6641602572536254922782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 882790748645785614) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135041811574325428) (lf 107763145932836) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1335443) (lf 3490077) (lf 8707610890496253411364) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 1008911880586788928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575925) (lf 6715398563727063498796) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 129752774836272) (lf 16980353181) (lf 16980353181))) (node (node (lf 92919001325701) (lf 3408207) (lf 1153022668267192376) (lf 92919001325701)) (node (lf 101716168319113) (lf 6715389545532692463640) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 123156980039726) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 828737101985349640) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 756694357796782104) (lf 14161207443) (lf 14161207443)) (node (lf 1071952929991475342) (lf 7822194192156302082076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7181295691) (lf 123158724870216) (lf 7181295691) (lf 7181295691)) (node (lf 139104127590605) (lf 675621313334919188) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48932092846103) (lf 864785697394393132) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015777091751) (lf 7527082316872943042590) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 972862741596012564) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672658419772) (lf 130853024677926) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 100067101294636) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652184) (lf 108862053679174) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 9002983993249698086980) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 98966247473176) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172895966150788) (lf 112162266251316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 8560181037701221892104) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 10939990040) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 138552693194836) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 1153002877057630228) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007061) (lf 13087637548) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558569) (lf 9298023791147809767454) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577667223) (lf 11141341222) (lf 16577667223) (lf 16577667223)) (node (lf 16510730430) (lf 12348686392) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 639043) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 11543363628) (lf 12819292335) (lf 12819292335)) (node (lf 548899) (lf 1153049058358591592) (lf 548899) (lf 548899))) (node (node (lf 13758603405) (lf 3342697) (lf 1071975465952673872) (lf 13758603405)) (node (lf 130303739125925) (lf 1134990677303214104) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 9298023804341949300790) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059530792) (lf 9445831918823750402056) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7822230220957683957892) (lf 774706001822973982) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 7822338307344378200092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100948774286038799349235726) (lf 747682759690207244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329415253) (lf 9445777882225291624468) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1279055281468424212) (lf 11677491246) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 106115288703129) (lf 774711500119310376) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272277) (lf 15973179502) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 140750642741316) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 134155988795496) (lf 1106053)) (node (lf 104464276209814) (lf 954863182198366262) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564861) (lf 900812289685913640) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 972868789379727398) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 1099005860212703280) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 8264843990133075312664) (lf 57728185999397) (lf 57728185999397)) (node (lf 140750441922748) (lf 105564793733166) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181))) (node (node (lf 9530605704) (lf 3449251) (lf 9530605704) (lf 9530605704)) (node (lf 61026049777679) (lf 7527028272577902870556) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 1008911876090347584) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845393964) (lf 107761669537806) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12282159251) (lf 900827139132686376) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 774706002561171486) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 1062934733740933134) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411689229664310) (lf 127554355527716) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 872488965) (lf 3440927) (lf 828752495148138532) (lf 872488965)) (node (lf 99517413531813) (lf 13087801408) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 1044936279022436408) (lf 6375989279) (lf 6375989279))) (node (node (lf 13490135177) (lf 3211601) (lf 8560181070686570725444) (lf 13490135177)) (node (lf 828755251310133384) (lf 7822194189957278826520) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 7305739390291907379208) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004497941) (lf 878297595049787416) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 6715398554930970476572) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 1135019264605536332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 101165002326036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48932092846089) (lf 900827139401121836) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 9297969747952281223198) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 10067337238) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719085) (lf 13153894448) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 891803990382477350) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 954875276826345539) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298023808193998979228) (lf 105564659515436) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17181712600) (lf 1107994370387132486) (lf 17181712600) (lf 17181712600))) (node (node (lf 42334217805837) (lf 3473761) (lf 9445840959008353992772) (lf 42334217805837)) (node (lf 26941055131661) (lf 8264961083723387158552) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217785703672605851654) (lf 12080234548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 972852292208951304) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525703317) (lf 1134990677303123992) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308953267) (lf 100066027552796) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 9127813128) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919785) (lf 9002839851673342902292) (lf 17248919785) (lf 17248919785))) (node (node (lf 972878684850667668) (lf 810743601377476654) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 8265060166213724373022) (lf 35737953542169) (lf 35737953542169)) (node (lf 135254427451590) (lf 12349300792) (lf 135254427451590) (lf 135254427451590)) (node (lf 17249050849) (lf 130854232637496) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 891813885987192880) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564847) (lf 123156845821996) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 9445372551661757775880) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3309933) (lf 1153049056546455632) (lf 112711552966797)) (node (lf 130303739076749) (lf 123155503644696) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 112162400469046) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 9395634188) (lf 15638241481) (lf 15638241481))) (node (node (lf 30238650327059) (lf 864777994370547742) (lf 30238650327059) (lf 30238650327059)) (node (lf 99517816152213) (lf 1134992876326469660) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 891797947766325260) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576213) (lf 129752439291926) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572181645) (lf 819754099167117364) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495992488) (lf 7527055300772736909352) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101272217) (lf 16509788278) (lf 15101272217) (lf 15101272217)) (node (lf 3482023) (lf 129755660517446) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 135255768875116) (lf 1597573)) (node (lf 352291) (lf 1135007172595253302) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 9298077839840896450600) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1098969578946330662) (lf 15101305037) (lf 15101305037))) (node (node (lf 11342520455) (lf 3293511) (lf 7969876246530466807864) (lf 11342520455)) (node (lf 57727649128457) (lf 8264852997332330070040) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 6789140484234552836104) (lf 7315693605) (lf 7315693605))) (node (node (lf 1147016) (lf 3391869) (lf 1147016) (lf 1147016)) (node (lf 91277957943849737030778894) (lf 92369446043676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107668906121) (lf 116561118134336) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 130851414065166) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282159239) (lf 954870334661230632) (lf 12282159239) (lf 12282159239)) (node (lf 30239992635415) (lf 9297933719155262193694) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308436063486623764) (lf 10403086356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023655) (lf 140748495257636) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1153011673150652452) (lf 1409392645)) (node (lf 125905424130181) (lf 918844288233209928) (lf 125905424130181) (lf 125905424130181)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 70925010329681) (lf 972885282054144068) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1138699) (lf 3424597) (lf 1044942872669454404) (lf 1138699)) (node (lf 1044936279962452104) (lf 6715398552731947221016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713432342661) (lf 8265006135112823734324) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 882780299124572168) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509573) (lf 900809545872900120) (lf 46731190509573) (lf 46731190509573)) (node (lf 1369121227842879528) (lf 783712102304301084) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 44535388872717) (lf 138552156323916) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627121710) (lf 118757188632596) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 84122774184073) (lf 107213927071788) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 882790749182656534) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153060608667254972) (lf 15570108464) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 8560118003799113007142) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 13690830915) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592287) (lf 109962706092076) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 130852286480464) (lf 827427) (lf 827427))) (node (node (lf 11610988683) (lf 3162467) (lf 1098987168514834502) (lf 11610988683)) (node (lf 26941055082509) (lf 8265006119719660945432) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 123157382692916) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 1152996279988125704) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638579221) (lf 7822284264148849655836) (lf 31339638579221) (lf 31339638579221)) (node (lf 1062970472097464460) (lf 882790748243132424) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17181819112) (lf 9445615752638705991700) (lf 17181819112) (lf 17181819112))) (node (node (lf 237595) (lf 900815593925050414) (lf 237595) (lf 237595)) (node (lf 11511056563710483300376) (lf 1134993975838097438) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 135254024700054) (lf 13154345028) (lf 135254024700054) (lf 135254024700054)) (node (lf 17248821441) (lf 108864805060676) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 1071957873766367280) (lf 10134610055)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862534705) (lf 810743595673223214) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 7231799291609604079624) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3309935) (lf 9445840978799563292776) (lf 43433863667727)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745221) (lf 9298113876334496874550) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 129751768203276) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256632915856673923078) (lf 107212987547678) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 134702591025317) (lf 138548935098396) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513262256791076936) (lf 1062934733606715404) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664461493) (lf 9002893895968383074326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873428) (lf 918833290969448500) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864792845361676440) (lf 7379508369780556333096) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311307448473) (lf 828752501791981604) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211529) (lf 140750776959046) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p33461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15542a8861aa4f7220448a48e1923623843385279844a09d2486c919121949de36a850f24eb1aac37e409b805203e204cc0990002026a939c3b304e949ae252926aa3ff20a441a4891a3fe2242938c1f502dd49be01e9258a4db087436683a104b549ae02d926aa3531b5c8d4526b8a321332903c21d03560e6c9038098a4d30c3c12c5267860e0442921c479042d47561cd836b23aa490a932c017004e1ad42d784cca4c7457444d52618b92186a92fc6ed24bb3efc472525b8622096292cc49d0d42165425b51eb894e14448f5517d811245f292bc5f324ab160c2ed52538ece1ad434752518b2e12da927c6b50b5e47b2890c4a522414936911806911da025c402c8d110090f0e0e3807901790f061e0841f0785492e35486fca3b3086c8ec5243843a490a924c46d2285491e427881192222042922c01b002e0682921c6c500e2096a920c21d0242069c1cd825b02fa214491fc8fd10390e4e04184e0871f0e4c20c838ea47b1874328515b8112456a91dc18b0bb548e60ab86290b79330e91b8cc3087e30ea91bc435085e10c4623523588e61f2a79fcf3f1e6e06cc7e84f3f836206dc79f523387aa48aa918ce791d320db4742522f84460154122522d88be18d48de522b959e0f6c6605229824e059a913c77116f51e3e2fd86508f131e3c33b8788a24f00a40719126a44b1f8432a485992062162911c6c30dd9488635c824ca43f16a430d521d8ece1e1a90dc7670d6a1e1a13bc47108ea09da90cc46f077523be44088ee8463086c02082e50461485e3b3878aa3d310548f4891ca42b0894370827690e3245c4385213894a1ad426786290b6e122a100c1e3040116162c2876a920f246c4835211844e0b1c01951f580d247d2907d11107e6059a906c6cf09af127c26b520b893e01d426c490b91fa242a904c2250dba1a3a903c25b240b237c3fe520385521b7403d8272a4030254420c84123ff246c3ff51fd91d2219e4888866a3f7237c47251f99232218a8fbcfbf116947d624f84d723e702548f8c89912321ff28f7c923117f245c45f51ed894a146c8f5c051099947a64958878a3cf117424151e591aa191a25ac49d0969134e24f84d29f7f246444c4f979f7e47947d5827b1f2d479614982871f113efe7c58fbf05023e828f1c6130c32156a8f0c21b04611ebe3d387aea3bf127434b84fb0969036e06d91dd901a210a8edc7690c3547661b38699008a08ca8ebc69709fe1bb28eac3dd1096246443951d38f021ef28e8c12702d1473e2968546a39b11e43e6512388e2448a8ded1bd0c8d472e31284bb0ab547263d187caa38f07842318175041547160f0846501fe08328cec45d2339470e3be87770d1d470621f87110f6546fe32491bd890e46ee46c88db1111085e0f28216a37311b43ef87cb0db2112431087bf0e0205c28dbc5e30c8546d63ef91b388da1f320f7c1df0c8e16640f751b18c561efa0b8c7bd0f7e1d9c357868e82d705ac00d81708937088c02786b706fe0abc12544998936105c24c47ed80b613223f5c0150fda1faa8d7c7070a6d209648b8824a35b11dc3e751ab8d56131a8d4c22507620aac13a51a78d7e1bba8d2c699046116ce23987c88b4f169c2d9861aa3470d5c21551a18c4a157a8cfc34f0779467621a8486a3372464472487791fa21da8ccc4a50446017401951978b06186a8c2d1850bd546563588553098d464e2879188a323464437648159236205247cc91911f136666cc861aa3234634473518f8d720174265489591a222528c6c91b1081462e1ad83f8a3131b548c15187825210aa424c059070e05b23fac7f51091033e0f480cea30b23ac462c8fd1189460e25384e0a2fb129c8be47fb907a19243fd88dca2eb18d431b8c6c906745d4419456f8ade46063fb8838a2ff09dc36e86e10f9d45f637184e0a2f7089413b5179824e06828bbc45103fd22b645691759256234a8b9c161029e00ca8b8c14b02b600ca0ffc62903fd45be31285baa2af078c8ab516d844a1b8c13b516b888e125a8b4c5830b81459e449880d922220328b2c449092d45560f19154a2c724ac456481791fa205a47ac91111e945863b38784a2bf187c2ad515d923622428adc6e304e922c641488d48fef1fdc45848579242215a8acc91f11a945360f1914ca2af18b48aac4470401454e44a88d1108d442e316910aa2a321ac48b882aa29b18bc8a6514f9122246c473514d88aa08028a5c86b122e248a8a4c2c50659451e3fc8926a28b1114248514387de443a8a0c227045210aa89fc2c5060144f6299861a8f631e9c3d8513ba256121289cc885105324844145137846e112c17d5135895212ac30d513382661db42de5131869e44be162844b085544b60ef81eea257247c4425129889a05542455127840207f4226816ca24b09447d0512383ca062410b51218d6a133288fc83f11bf2464425488b8ff6222a430c7fb10c11fa63f488df0ce12176481885ca23b33c41e48cc690b724ac42d511b824e00ca10cc1e5043144662c185bc923f248448f51179106445649588329077236c41d511381a20c02888c3ed221f110c248510d88960bf2885c1e301ee114410051098c6618d45ee47f98ff220ba0ffc1e302ae07fa883c1e50316085a245c1e303fd12262458401091144160ef843303dd440e0f0863508be082a880c5310ab1) (ReplayFast.packedGroup 6 0x912983d1d923231a648c85305a31a08ca981c07d251d4c0640b8844a5ff055497ec44d25f718b424552c3809212dc119858d2585470636291c08ac71b1414682588abb1574308856290ab1b3c03a83110aca21528e7c32912571b748bd4705865224aa2d6d1cf22fd16962d685a485e301cc90f40c785e21c1406352f988ce124a8fbc0430a7e47da434c85910d14bde32392f590f623528fbc57b116e22d48ae8fbf23ed4bce037929306264a22978c29d0ddd4bbe1a78388a5db1b8413952eb86ae1612974c2cd0d1d4b9e8a786eea4c7498c94942d18b6e133a063c0c705a14b962358496a5c7494c8bf51678d3a030402182e301b2459c25a46f1850e1bc2970d2530af54b7e239842aa5bb20a488252db8d2a1b9a96cc6930dcd4b5e43f8826a08b01b482251c1a3824692378d1a511be1bc296ac479043105460a88130a2ff010c8bf46a18d4212da969c5b109994b4618782588fdf1fbc08052cf80a21aac26552cd8da61bf2965c44709154abe92e86eea0830d440985029a05241048158287206d3e4631681fc9f1f3e442728f8e8fdf20443f752a98b7649a630a855aa4a722e444946f191ca1bbe37886590ddd4936090803f01821faa890c5b72241491e3689274a46714cc06752079c06186a8fdc53f096947de25a865909ad473e8a7919aa38347ec8cd51b9a3361a5c02388e722ba12da8dac6c309ad4696036830f0d8a09628cdc6970dd515fe36184d723ee15fa8bfc53f23bd215642a920ca09703740195045a5961b3c1878854a0871f9424c503b8c4607f2794c5670aca3ca2816c101248e096242ac8a110aa0962814d02920760a0c816502985160a74814492b8dba09ca490c92120961394822492189f213b4821491b902e005240cc1a91031246603b9182922f13dc92649118512481a44cc6931131240e112917e91c713cc95448db80c64aba46cc06724d1197e038865e91a3129492948cf88f648ca10dc21b234923363d391c0919746e48da48c98aea473a103c1e1040d08360f0820c8f6b1e9c3da422f843608ba11ac21b046908ce10d823283e3077c0f841f383be07ca0f6c1df03d912c624e84b08967127425944b9893a12e2107c1e1041d082e0f0820a841307841044257843a095a12cc21d04b1135624f84d489b7127c26d47b38f4e1eca446c4ff233520f6446883c90632234418487d91b621f2454c8db11b1220646d88a8900f220440347f391a21fca44fc8d1113d207e468881e914f240c453486b922e21aa43dc92110f51fc649087f091472484451487f925621fa436c92b10d922e648888b8869b246c1a6480b9236202a3f3c9190fcd19c647186708c1b233c30648c79196183243fc8c70c1921f6466860c90f72324306441590fe1052434c87d08291fc643d8414869b21a41a640158fe200523f7c7ef00291f9e3f380148fe71fcc00a52cb8d9e01d42b384d6a50f078c943529380de4a4a964c5ef24790e4e253839284ef089413b522184464882118c69f0461483603a920ca35f12a48d751c58c6e47128ecc29723b11fb625287eca32b12948ca51ab894a46aa098c1e702610b4611382d084e708941394271844a09c229bc4a90a6d07ee0f181fa83fb078c0fe420383c6080a126c2230499092e111824a848f088c123424984460922137c22504dd132625284c8899f1294267435984520d62122c223048908560f282148427079410952c788821ec2265c4a50995131e25284c6a35302148d451c988e647228b6c08922d9463e252918e9e4f01bc03a8f26a58b109421083bca4fb0fec22183fca4a3160c2eb4305830200ca12dc6c5043a4afc12d42ff85fe106c18252038a22460a8cdc04724a144c636d918289b31b0c26c919b244520be358927c864f11bc8984323905e105446d887e84eb0aa403d822524061b74191832704e94b0e1ad816c90ab220442a4899853a1baa26cc49f11321362960c5330abd09d613a83ad875a10aa93dc0510a360f0a8eac28b23a9208693d8820a57f47ec37652bd8d2e488a95dc22507661b8413851278c5a449a939c22524e522f649088bca5730d6c0a25251893a1a5c92852b7a272120290fc49f09b116d62da921e896f127425b52b58d2a1bb2959c21d04b5456e112915aa56300e40d98096a4b7087492d515b8762456a957c6c524d14ab6064861aa5571a5c35f86eaa5531a5491152738dc249ca477c80711de1baa953c8ef100d4a660e59298a54b481404845a58b4a186a920c07124814a8e31285bca5431b54270c4a700fa138294fc5e315e51cf637f873c91e7246c47948fb922223ea94ec2e30d3a150c941529b90960cfa8fcc21d23f107360e69299809a02f2480c73d10aa220448048fd8d5623f2935c7db0ca923f62d8926a90f324ac43c8414903b207447e8802a52f11b43ee8496a52b112c1c85269843a0a1493452938d8e15ac26b5291889e0e22888c46d2221230e44c8919118617aa947c4a70daa145c270528d844a456a3cac79524f621522e1c1bf017916fe2df860f0b85133625284cca517135c944c10110222272943c62903f947e612c8341109747e442552858dae0ab493ac51d24e920660238597024212dc0be888f1232206232fc65f0cb20e6c12d527d894a015c93e52838dfe1c52940c12102f949fe3408683006549f62ab84ca8aab)) (q (ReplayFast.packedGroup 6 0x52c61c3948aa95f0b2c19854ad894a12a42ac54ab8e461c6c34754a98ef21dfc34754a788e2067410b54a58cfe19cc3c5418988e2062410954a383160852a50c4710332084aa4fc7290ac11bce458864689bb1bcc26e8520a93b18542ed549b841a52664198646a8fb17cca3e4eb789ca13f475b549784ba0cbaa4ac7370eb5524e04f811ca92311543de54418c5e5102a3ac62f28e9523e0aa838e85d310c419b82e8a05f3a84827828d205d523605a811ea9171adc12654798c5e51e2a44c3eb1a13098c15b43338aea3422197c33308420cbaa43c157250d517e226945ea7d74fac46642e985860ba2a42c0d1022d520e3948558a9031f6ca3dc74b28f551fe01986890a6d518e3d19462a8fb055c2dd52c588de0974962832ca8435084a19547b88ee1f32a3cc15528e951de077914ca44b1884912547588aa122aa39c0ef03f951c642d831884e31b84138546f8ee20dcaa36c7d1093151ae2368490a8d3162c098546788921efa24ac44307de1252a32c08104dd1fce3f98922a8c706441df5461816a045aa2fc15503f5218618e88610ae14fe609993f8a8bb11a48a153d3887a4f4c3b888311252510aa2dc3b1010a45e2a2cc44327a9515e3ef8654a8a3514418e5455810a09baa29c6b3048d21be3f8886f0745514641d885ea89f094418c544da886451c0f9544b8c3e49aaa24c61d278d511e2a486070c85511635b86b30f81455e0779156a8871c443da544188aa1efaa1fc45503fd50f620882d506e150ee2968548a87302d41f881dc8fe722fc2cf426784ce4862338c7f30ce150de3cd87a1286b1c9c38f868ea86710ec3b887b0a80f114407681fb028e054c04e80b52422501aa05c453281550c630f8650a85703a4a15542f858a11dc198542d846e0e22a15c0df006550a611b82b6a84f0d3c1c654258a66157c2ad94238d621332a10c87d124d120e241941fa2561ecaa0ec0f1023d506e3ed86568ca71f5c3295419849e0e929f0c43b27c21ec2a05c6212815505e35a84caa82b1b7413854138e9611dc196941181020cc2887c451221d503e2c38130a81b20c4460540b8fc24fb2a04c91f0f61443e311910ea80f03b40fd830105f6054ca03420f8c6e03fc10754078d66092aa02c46d088a1f6424b540388821c2c3d9540182aa0e329ffc23707154ff62c185d8a7f703b48a653f98eda0e329fbc25107494fd604e8110a7e714b42b853f182ba0e329f7c07702214fb639587bea7d7249c4548642a787046c08f82fb00ee0abc9e153e98e5a03c41805181a30215c29e8c47527a14f9e22293daa7cb1c2c18053e3826e44b29f0d14b06e54f7e1c893dd884a0bf29edc46d0fbe125a9ecc16309154f5e2c987b4a7ab11a424b45a38b46186a1b1c34710f10bae1b182eaa7a710dc06b814103e54f460858218a79f17f49e6c61d0ca54f2e1f98498a7931f7c236916aa78f17bc32948b38dae09c2430c861116506e641181b8a78b229c41653c3809e02f29e0c6df09c14efe4408926a77b1adc12353bb8a6e186a887c0ed0401208e414882288cf119c1f0910ea773097419553b78d5a091a9dac247048a19cc00b8272a767188c10053b180ce13d4367809723e2487a9d7c6a526794eb635693ab809e09229d4c28f26794e9e28b819101794e960318090a67706c499d88410131446e03f911aa747480499e53a1900a02629cfc24d01ee05aa8e7c081239d4e7601d920127014e6e36293998d321baa9cbc08322614e5602a811e8d43166c350470581021c129c9c6c50dd94e4601c850126354e3e02a8248a71b142437753718d724dc29c5c84104654d8602c9360a5871a9496143df88fe0f7a938c05324e14e2635c805d26214e1e04283b124f10e0e02c8383048a1144914538580b21adc1c3824aa707015c26452d38a1a4b4a9c0c69926794dfe35c805d099d46be06491aea6434c8404c537d812a4c864029320a6f7221424253798d8613dc01d93778d324dba9bac06301294dce151915aa6e30174266536f91de02529b6c5c50c354c069808232a6d714e425a5369836e02629b3c5b10fd9497e35f856524bd4d9602e9312a243016c8905313854e4c4a9a2c6ab2689496e364925aa6c70b7c06c536185621ab49afc37d04954d6604491928e830da49ac473f8e7e19843a0535d810e46229adc6a509694d663518232a3f71a948fd53578d8e00dc2b291f4a6ab14c43845353869e0efa9a8c6d507254c069808144902f205c428534f8d56146437e534d812a481412c534b8daa144c37e53498dae1bf29a3c08526254d1628784caa6871b8c139529380c64a4c8f88092a62f0dec98b534180f602f299fc4ef0dd5202640480d8982b14fc60a525fa4be135a99ec04105be478299dc04706ce08ca1e1c51f009e0acc1e1533980e20e6c95953378d6e092a982d30511cd4cd61a7846f077d47f619f91fd0ddd4cce3399182a663112c89f532f81e21572996c15d22314cae0c28130a65301e40e280bca64f0acc027807b26254c963568248a6471b8c901532191da1bba2bfc5670afd4c7e02486a526360d9c98ec8970fea08ca98dc597096d4c5614984ff26294c66036830f0d8a47e298bc2f304894c5635291e122a612da989c6d70d5a4c4693c827304960c9c124530f8d72092a986c42106014c2e35c82489187230c1785309809e) (q (ReplayFast.packedGroup 6 0x28fe51f8dcb05be397251fc9b314630b7c6e549e3883a109c27184ef09da508c7028e630b5e16c416f8e6d1b620e441b689aa936f10a421194b0933310742148a5905f637946e989bd0846184c252801f133235d46b78d6d1c86139403a86cf009221546c087510ea635f48cd88e711ca45748c688df1f7e477c10d8259241a0cdc2ba84970caa28c24ccc9e3083a10a452c82fb137a186430984a50ab6007c6f2811f1ba6108c717832d0ea2394c4db899913cf0b7c70049998a7e139451f80b91331278e2148a59137a186430984a50ab637946e98423065654544f18d8b0ea2394c4f38e191c221b0c27785ac93cf1b3c1878d8f09ca365414385ac93c7278c4f3853f0ace363aa8acd6f1ace159c18789e694b337940f481e723321864309855b0446047c02780332a26374c6b581e903ce088c0278033233229646ee4d9f8a3e1bf252cc6130c2e14fc2728a3f017226646e78287050637ac6eb851f26c216ec6f38d9f0b2e2962a89c4a71bc1263e0f381e9131a263c0194e618ea60cfc1a08e6105a60b7c23f8f931c6a013c1579266aa1f543c6bb551188461d443ab87cc80131394021857b23ee22dc004880b01b1543e2b28d80aa1b15942bd4daf88fe19046074da79b5e06dc6d3550b8ea226f2952c067254a496aa84ce151c2237ec29f82df18b538de14d8e36aa0f1b4c3e754b1865a38ba8eec6c723e939968ee80d89b33447c92d4d6180b252c26afcd5f0a0636626afcd6109f6357a71fce65255638faa82d1f329f1540e1d882beaa0338ec700937980d24de2a7fc09500d23782a7ec0c125e715ac97954fb80de4a2a9c0c293270153e6034921ea9ef079c0f1805902d153d63809208a9e70a046fe54f184820beaa77c06900ce01947148e0f22b636f2a76c27905420a64712935f1bf95396034829529c953ae14494e5836e025a93fc1e703d249fa6bfc81d02f926f66e989bd1bd9024603281a50121359606080d8937b107421483011aca539c6aa89bd00a23774309861900a2158417194e49aa737842748dea937b18643098d5300a2013c2b08d7f137953a60348693053e13dc361936ea9cf023408f54e58a86319a4dec9bd18cd538e25a94e191220252194c1e903ca0ca408851678a86459a47bc8f7112a12d2a6fc84310ce0cfaa6ec3b12489536e0f381e5034606c40d28dff1b720ec40d054d58c6a526a940c065034a4a02a68c6d704e5381e95380989b33142471e4d7f9b3253446bf4d9985be0b8c7034d8b9b160c4c1878e1c9b17186430986171b160c446cc4e2f83d207940884d65883a10a418086190c2635947178d7129aa157c6fe82e51372150471554d59ae238bc20e8429060218640f3861303d2088c8cc9267006615847138279094e150c34e80431c52536c51f84b50172225c6ae880729a9536e27484eb1c5a0acc6ae54d99c220c3c6c7526783ce07a49334e4384f235bc13d82871ada4c946be4d659aca107421483010c32079c30981e91c860b841718d6d0446466401985611aea129c33c8d77049226f46bc84e5147e534e05c86fb0a494d360f481e502220c1c9a654c7a40a0252721cd65083a10a418086190c26390c2b089bd1371499e12482230cf200ca734c4331377117c24249b983ce07a44dc89bb006526f64de85410a7a35d24decd790a8638f24dbc1e703d239744de8033137e26ec73489b6937b26f44dc89b31cd315cc6f24e5d83ce07a472e80330172263a72ec0b91319390e20e84290602534c0f381e9094a46640198e431ab6263405c898d0d121a0c34681e703d2531a6adce530a3a35666ac827b0522356a6accdfb050a3562729ce5305260a1c6fd4e539c0a09ec70c4e4383d2079c25280330cf618643098e689c3719843744d65883a10a418094d30c32079c30981e91afe386c6b28033044619ec70382df04f626347298e431cba39a62af84ca9cbb1a24341868d03ce07a405c94c69ca7107421483010446381c6bf82df0c32184c256856129b226e26cbc0b90575359620e84290602534c70d8d7f03d2079425284a71c86394c02186cf00ea359470382df0d4a09ec8f08d97107d359670d84a71ca601d436784a51c86010c33c81e903ca092413c8e5d1cd20acc6b284eb012a1ff46cbc8df25a209649338d969cbb09e470d84a71ca601d436784a51c8613a434b8e5d113e487a72ec6cf11da4cfc72e54d38c32079c30981e9044a00cc25284a70cf21584a698d7f1c86394c02194db1c0e092413c82a5054e3594734850300d21b0c34b936ea9b7129472182df1376536629f8e5ca9ab01a404a54d38c261864252856129a6184c30c84a50ac20b844dd94d51aea14f46bc54d5894a5352a6bd18d11ce1ba2a69c679094e1294a6982e3137653562a185411c79534e0f381e31aea35dc6b6869d049209e415182a5054e35cc6a98d7d007a140c03486c30dd6239c476915d100a12dc04b858d034606c40b48d68a9a30b846b651d38c4e113c8e954cf8dc602249c454cd86fe091aa65c0d703e153260ae83f103b1531e37d82bb044600cc11f868ea98b1c74392868ea98712ac25385d8a78b15d406b81f1278a50eaa60c6b10d5e16e2a5fc7d322761eca443c871110d52f6383861aa977089c112832aa97318a4066861aa96f06540cd8032a96b17742ef85830c0552ce2c185f10b75) (ReplayFast.packedGroup 6 0x9e43598d75049135de28e872d259d35d617b80b3014210a420e93c29ae722449584d6f8d460db49804d6d85624d2a12bc285061e06ac1cd93a5240a095a6b5d11f23c135a627584d69acf079c0f48225011200ca6adc6a50092354e90091e0982f0a840d58098982b09fc04a4bf9862e1b242b4902c97ef09fc28486c526ed2fd693f918297df159c6f04bed810638ba5c2c01702212c56040811094b311043d94a53a38a28fe88b8484946338b427b8e2893cf108c3e649e3982e2fd407f8b8493c302249a149c7910a12022bfc4ef0afd26fe6e98deb050e373a4dec0ff1b0926e64dc8e0f053e38624dcc285051a38b24dbd4df270115c62ba857091334a9c44c499f89e24d5a4cbc3112536496a48dc91b0289256e0d693b09263012435289b9275d246633c867b006522566a98ddc816726f40598919112a1d4472d4895823e22541128bf7123238f405986dd1ba6079c30b81e90dca26dc4df804f0066129c72784e912620a7471a9273270e177a498c4a703c6256c4cb80b70a4224c44e385f1133d271e2c6813929ee36b24dfc9191af2374c44a80b3136e1b741398307023e26f47c982932702210c4338e60936f047c44a822517ee246471e86971af2374c0f381e904f20aa41528e351f264ea48c688e7015600cc2538e4f136713a495e4919823e22541128bf71ba6079c0f48d6b123209e415682a5136e129c4d949b7936e39047028e510a7e010c16f86a523c213944dcd153096926de30c86130c2e263c4db917f0b5a225c36187f52702481a4dbce3b1c021b0c4d4d1912701263e27784fb1c75246644a80b30e0a046a0b7c47b07fd02ce08f8895044a2fdc6e981e703c624644d4827905520a944df80b31ada35f46c08d751ae6012434c84fb2556239c8ae918d096e08cc8ec858d06b635a4026816e8167374c08f8895044a2fdc48c89a904f20a944df841d08520bec30c86130ab602cc4e389b9136e257c27d898e937318646e9811f112a184c1128bf70ab624644d4841d08520a9417d8279137e26f405589b8938f39447028e6b1c82159416f853f18c502ce11281e703d2129c37180330166460a4dfcd791c7a397c72d8f93275e1afc34b94d6935337946e9811f112a24644f0822517ee079c0f489bf009e00cc25389a8937f374c08f88951232278430c8613044a2fdc2ad89bd0852107417d89b9137e1b8c0569182937f1864309855b137e318c5f789c70a7e35b41498d7c938f39041498e00937f543c4df853f015a316c27284fb1ca126fe71d85651c8926e60f381e9006626e433c86870e6e26fc3af85750fc2271a4f0c2d313ca278c4f049e5809e499a4f1c22517ee26dc4f184fb1afa0b7c70249e3844a2fdc4db81e70c2e07a44f1895f094e1b8c0198035009a279416f8e051c161afc2d6829d1bfe456c93991830a2a176a4f2c1e31ada35f46c08d690d4a0a4c35f91b92556165c4738d7b231a145411981411629278e5fb89b703ce07a4268898f1ada35f4a878293133a305c0568032931f0b7c29f8e051c164b8ca864919823e22546e982ad12320b4c9d6898e93c335e416f8f92936f279c6ba49198852108c44a86d7023e0ab41398331044a2fdc48c89a99bca35ac6f08def1bba00262b2853f001126366e5828f1bad246628b8918912b22544c689b6931f28c46b5498d912a263408f898f1bc226662889396931f374c08f8de514b2107421482fb131a542c30c86130ab6544c6b58ddd1bd613ec51f495f8c32184c30b8d7705be481a44ac98d083a10a452c82fb1bca047c6e989bd13c6257c6c587511ca6266402082df13524e044218847101a22544c7917f29b1263e3588051131e02e426585391aca3644028927f240526a66ca830f1c3126666fd830f1b11257e6e989e3084610a4195898d083a296417d811f03c6266434189a912be0b7c06b8e0313c2480c8f149999bca374c4f1842308520cac4c6841d14b20bec08f81e703d22fdc4f2951309c600cc4cc8e5314a60b7c70084fb1c09294e0558bec933318643098617133246245294bf783ce07a42528051006527966e989e3084610a4195898d083a296417d811f0c32079c309861703d2156ca89803313ca394c5fb851714a7294c7094bf79ca61864309861723125424529c27b240d279605680ab17e9278e21184290656263452c8de5023e374c6bb8d6f1ace35b413d830f094e079c0f4899924fe00cc8c180b91321266630c861300a2156c05680ab17f22fd42b98bf6931b29646f2811f1ba610a40f3842303d2266460a832b131a35bc6b38d6d04f6159c1878bf913ca26ce0558032931b108c2148c15065618644cc841d14b20bec6f2811f1ba626f430989e3131a156c721853f1366294c16f80ad18b5294e6fd8f271b121b3c2b380c1061e4a2a4d9c1e703d200cc4dc8e5d14a5263621184290656278c0f381e900a200cc6ad8d8b0ea2394c4c680b9136639745204e638ace36124c6c98d1336397616f85671b11356e4ef80b91ab626424f1c1e703d2139472180510066278c3a88d8b1352279416f8f289c8738046c78e1105be159c1878c32982b266420e842914b20bec6f2811f1ba626f430c86131ad626dca858e430ab628fc27784e51c8128fe7298a3f015a02ac60a8ddc947f394c0f381e9147e00ca721ce5303ce07a4028803313c6)))) (q (q (ReplayFast.packedGroup 6 0x13bc46dc09f13c51bc63788dea90230124408488d8d420db498e480f806a355446d84e30de2040428d888d101e39447148e131c76044c8e08d90911b0284059480f820210a40f3842303d2012c05c811301420cac446880f1cc6266c4ce8032901f203c71548db8202079c0f48225112e01ec059804b006602e46bb88d9933a37947318de0912f00d46aa489380921a948f0488d83ce07a44c889930065204625a915323c11fd62b291dc806b00d4378d5111bd91b06352933a806b02346f694e7006a138c4178d5f1bd500d601a8dea8767159c8fa4329a2ba4dac07c4035a9ce37b40f181e907660ca401a803d007635746b2432987662364a7383290d821bc42538d6700ae38f2360c10100c2022436043298766236408083290fea0184360c0831c561b0470a47f586520ecc378ce1500ce38ac08086c5269a1b066c994c711b50ca608088d9094e359ca73805300aa1a5c518808907660234360832902391b069558e5e87672364a7381010de226e400b805700a601544088dd317da0ca45fb869714624aac8cd8e0b1b661b0499d8e711c720ecc90a8307111a224c44b8867100e1fd41a08099046611ec0d1918a911b22342e58e3e9463005c0f288e711da45748c68805096e025404c8065034628c46cd94dd0b9a369a518ca3129b52fde0f28e011b521a6472286bf0dd6239c476918d100a476404c80911c62068ca6e8dbe97db023408e4a31827608ca408d4e71372014c37888d90202204404a809900ce01946d18dbb0b9a06cc70b4811a9ce26e402a805300ae007437888d9020220144768a311022019c5fb4811900a23b43ff915d094e04046f68e111022368c38086db0d42466c70f86c10d5e38843b3868e946338046fd8697272526e637888d9094e539c0808ded03ce07a46b38a310a72155c5f68d7d012a1ffc3fe915d11be35a48ef8e011c22088c46d8033010626e26bec1e703d201840338033044637ea5f6d4e70de228c446c84a71ace04045f68ded0aae14e408087ff100a457447691df27363842518c8d9094e359c37894e70202078c0f480f905a628c410d8847100a2fb604a80671b9d28c66f681e903c603e417b84a71ace04046fe8dfb00ce1b1404a87fd100a237c47688db0ac6466c5f646f191b2129ca73808d020237b40f181e9006a00f401d80391462359c6be855701f20b4c17b8dfb0de247f45f6c9b9060e2fb26bece011b521acc4df82f7049a0df415e48d9a9ce02346f688d9006a00f401d80391afa155c6ee4d7d83c607a407c82f71c023684358882f099e16c429348d99afa360c0808ded1c9e01a404a87ff22ba362429c88d91ab936260808069012a1ffc8c68ded03c607a407c82d305ee086c7c94d7d9b0604046be87ff29fd35f60808ded0c32078c309861703d245748c68d891bba477c29c80f905a60bdc10d8d7d240d362604681011bda18640f186130c2e07a43588557105e133c07c85270b5e0b4c17b821b240e383403486c30d2a0254953933e9b0701540298057020207946c187ff012a0264034806700ca068c71d8dab1c06384c6e08697267653747194d83820254048c6915d020237b434b84b70b1a35f46d58e030d4208cc72a835b02761abc04c878b100a1d9c4768e570d82466a6bec10100d21b0ca824d719f7e487a6b4c5390aae38ac8ef8e269463078c0f48a309acb03e417b8f929abb155c71e49b983c607a46c789b91b1128c601a803d0076389c6fe89b98aae0bdc07c48d98d2e12d2450c6cf11b1204670c8e1d25563842407ce15061e364a080cded04f2544440789b9102226fc059808904f254444078811137e02cc6c189b90102021430b88a1053e365451881011aba177a518ce510ace396a450d511101e26e413c8811137e02cc04080851c52363445085671c5520464088e2d053237f2408c29f05223812407c98d1aa90406380951104f2109c30b89b90dba360c9c388a1053e0a447288d951b8a381424f80690d6626fc0598d7d004e005c01b80c12412092c124837d06fe0b4c6d8876b034a048495d83070202203c408880b0fd622744008d650cce35a404985391c82138c8c748a1aa22360c13c8a311b7a38a471694ef05321b0c6fe84d70d6626fc45080b31ae2201c00b8037012653b40d28da49b07360c150829f1c49360e71b8e2c937f01544df4d5d8852108c95d941124e535666ac8e0f1bfa09fc6ae4d7b8222045a6bac7a3078927960c881d6937f1acc17b8248931b35d46e7807b137e09e46e980b313ca26326bac9bf1bae0a0c6e949bf84f2185c6ba81d1038a35ec4df92730bb535de08980b2937f35d413c89bf016e35da6bdcd7504f2029403d89bf1aef1a9c3a892cd08461f3a6bac2790852108c30986171aea35ec03b807b00fa01e41958dbb1b7a360c6e0828704f60c3c6e28db90ea24eb49b0849b1b8e35dc6cd8dc90b8215ac6df859b194935ee6ba827903ce0794059804b017a49fc4f28d7b1b6a06841da8d8a9af709e46bd93871b7236f41498dc493cb0bdc4f24d8b8c2e145c28f85d69aeb35d46c0c017009602ca48cc1e703d224626bacd7504f2362c03d8d7b0d4e01f46c080a12599362e6ba817304f2185c05e8d8b1af6145c28f85d89b1705cc13c81e70c2e07a411292730066129c2ef4d8182e6185c2ef4d7b9ca638b4a798e0e9aeb) (ReplayFast.packedGroup 6 0x4e6e3fc8dbca70f012c17d5379a82a09c43e4537780f649e2495c07b12554dae2cc87b09c631c9c718535b833a0efa9abc175074d4d360b98216a69734bc2f38d4c9cbf18a472f53478a821eca9a1cea505023b9a99fc45b07a21212481c47912054cee2128390a63b10d43d847198f461f3a38bcaf707b6309a32dc7190cb61c5a202c40509014c6e38e9354a63305741c75317846e0bfa4f2c3e513c91d3e3a791aca62b1cb417f439f873e1824106530ba26a05c2980cfd51f1a0b9477c48b3a0aa22cc83d52e982b20e228d8c729236107260e48216a5c7063c26f85dca5a708a48ea52d1858a11dc3a589df234a1b848a452cf8e96473295ec54321394aee8a38dbca5570b24215439f83c2445442d839f10f10c160c38304a54b11e407d8218946308dc385876d14614936436885b04a20f3c92652398be6160c91c52a1923e1eca897c1e706a244ba937c44124de44b2087c5e103b50436087810ca53709040ac838ea5171e8c1df527f9e56519482a527184a23e8a937d147258d499e17488591059497e61383cf1a0149369fb8411063148860428272a43f11748ce82c328e2220a90cc6310c3548563c2838ca41b05340af8032a4131e141c74e338df638ca903c637238d480668083d115ed47f689c8486a3f712ec2ae51f7871e36842df51e388ba117c5d351dfa96e085a8eec0d105d1240e481808104314646212841b08524642086c10d006547661a9876aa3ab0d440194e3d8c4a12ec71e85b8a38347142329450873f0c641cf8206a37344541064e5d8f4239728d2c32d22ca0cc28cdc0570a5146468a092e90855462e22f845b177d449e22e9126a2cb020493c515b846e0aea893c45b1915447e47a8842a05b10ac8a082c90d1d3ca612182fe9e4f28fc8e34e7180ae133a736c2511d123e84735c07b04dd398e12082fe9cc311e43e74e5f82c6080a72ec79b0d1d36263148d889cb7116c89d4e579116121272ac74b0df61d6a729c45f0419394612783c49c9f114407b83009c8b05d4103474d8e9a4d52721c4710855290611b8a41071139060b981d69c7f0b243844dad889a36b271ec6150ab138ee1658bf49c731ce418d4e3787b61222181c377060523863b788e09c6b1c4477f4e3381762672718c44b04860b1417e47458e8a1d243474e2f85224e8a716c053273d38ae6bb94069c5313948fb4e27850a4a925fcc06d17f1095e03382569c4b078ca5c4e21886a52fa70fc4a928fd387621e93c49c33019ca754e1789ea539270ac4372879384e149939c9c23012498a4e0f89de497a706c2872631382e361933e9c0b0a9c9a345ad89f616b2701c4fb2381244603389109c03006489348d98d4623626ffc47328c5028e05194889bfb160ca3e4dfb8212524a6f7c5752875024601c80909bd718aca4f4de7889a50026ebc43927c5373e22593fe9b930a649bc4dc7808247ea6e2c0472635370e03692d0869b08841a64dc1834e47526dfc43d299536f622081f09b7701249ad4db98d6e53326dac50124dd1a8602386a09b670704a2d4db1887e510a6d6c62927b1194e31086529b57016c9694da980aa4c5a6d3c2872349369623582188e7b15ac36383130e79368e22381fe8aa71acc2a942d18d6a0b426b3c4a71acd368602e930a9b3718bca484d9585664eb26c9c51d259d364602e92209b1f11ac8834d8da56e532a6c5c4852272532a6c4c48b040203148b94d85888220a448f912d27f24b1a6c1c1391b0311048964d7d84ba48626bcc61f0c9d35de076945e9ad31f748d94d6581de521a6afc17522053576210841705f9355622681fe9237030401f891a97ef1f8c8b24bf588de4ee25f7c4790f95290e296860c9483109420c823705f928c622593dd0715278e31682008e6b1cd48d849df88ee1d2c3e449b98c6e1f2c3e384590e724604106499d846e0afa4c9c41108b6264c240499b88b60cdc1618481082a264e1cb83188aa7015417b824c8a9f153c2a9861a93231abca7a43ab8d861a5c91188e51f7e53e21d4c3ab08160ea204dc05303ea026c938456380ce158a17ac6b305ea09224c7d15d231a4b0a168c05b05a1257e28e92a091b7012435284b691b30db41194897802e460a446d2652305185e95f825884b70e6c12d442380fe044201ac03508463552213c3f3056d108e21180771aed108e6f684270846223403c807d0c2e109c2ec488d89c63604059927f105e460c408cddd1bce139c6f044239b02109c08081e703d220444468d851bca108c01984a717de257a211cdd31b0a108c11294bb13be0c3c6e7488d9b02079c0f480b9111a00cc25388d8911b108c11294bb1322373c6c2830f1ba5204630b807d00f21762407c6a510211bc635280491119109e44b842700fa14546c08bf4884f00d46aa86f1101e37b46c08427016620bc46d8de11bca257c2b38d771b09257e0f381e91482290c01948db931e393c2748e3c884f3604378880f020237b4214841d0846109c0f2807b00ee0cac4c9899b1c26393c6c891a5061e213c46d8867131e0cfc358924f23da20bc169895f0b62092412682af0719266e03b8d850202203c3788993084601ec2148077065601e403081e511b6127c0808ded09d213bc71e8e151b861ac48f6882f043a46942d88d79109a49346d64993884601ec2148077065607947148e2b1b1a)) (q (ReplayFast.packedGroup 6 0x47e618891f886f3112c120929b06f20e22871c43303e142d685a90c909d6438a17ec22705f93b362748ecca16b13dc28190b4ab674dc42ae55b18e1600d2995c58b265556be35486ad071547e636491f8ab5b1aac26655aba22e51c2ad4c43308622cc21bcc44b06f1569e21e833b1b195696226815f00ae07eaad1c44d25a60e341c5822324195686ac489baab23088cac847fb8c6a1fec104405f847a017a5e2cbc517272e4c6df8b0286a303ac019415186a20542acfc67b0d121cda9d5c6b327554cae1a8932aab3b117c243559b80a2132a2d5c41f0b09168e2d585a2ab331ac43ad55979cc2565623c85d5042d40b6225902ca57b4af485555939a26315c6df8b62ab23089415b521f866e487a9efc44b27bd563e35884c69ce31ac4738558d883e105c1c8558b878e1212ac4c433086210d459955879066082aa4cc6352932082a96fc34f25bd56162e78216ab0717942f48d2cab03062c2fc85d8aaff09f47c5557da22a471aabdc44d03c647568a091d5085555e603e811c9f5f0c4c1878faeaaef19fc3398784a773088c11493b8aaeb01fc03b81d8a87b10d4a1e931caae72a842f28be293c703bc4f153b98d1a19ec9dc55718c6a117cab7c64910660832ab6cd1f0bc6342a1d2c45b074955ae57085e51a3d55a651f820caacf11748ce9471173d2e0e30781309703559c5c183371701559e19c833b1719526e31a845f293555961c68767242b518c90a43a388ca07841d155639b7e44e4a385561816a0472a29cda128a648bc2ae555f8c4e470c3de5533888220a448f8dbd0f660344a9943a3a22a21b443c8207062a0e8a132c2650579551623195449bfb18a46fe4841812e21048f054f3a9e6302c60183c9181d55760e28216a42f485c3e5555b82723362057c3f1047a02bc15b5559845a303aaabc26f1cd602140e9551d83be078458641fd8c5a054c0fe51e7830654721aed12b23cd0b9e1f4849883e7077c1ae82e703e555561ea8d22aaa70a3482e4b79826e2de2938c3cb24e1554609c8f4aaa9f3e7caa6d3bd28a61eeaaa5c22d1f1553be1a394ee86e710bc1b941fd81e607f2aa4c4350f65551e18483a2aa8b20dc4389356aa870b0c21b87f09c9f1cb47275357868e0f349ab554188761ed2a9fc6730d66510a972c44725c91cd62298734910f0d1c22d9509110e0e92a9ec453085554eea878834aa7308ec17f53ad8df24eb2a77c43929de5432a9bc46d2a4554d61e683a6aa671c2c17f43239bae11841a38322a9bf10e409b94f91bad1cce11d873305fd51be3d19256a2a310e4a86915128dd48a65b08adf29be04dc7b992291e6d548669195211a0148a6922922886e30d1c1b855318ee204ec9f0417f8e161db43da417ba31a4782005c17f001605eaa97c8292a192de609d8b78aa5b54348a39432aa570f5c9fc8dd6847308e405782beaa53543c72b55198446089415c441188220d14a8c54ef828253baa93c355077d54962359523888a125aa90c3c919bd0b7616e8878aa371bec3b054078572546c15e471988e61c62434c471280d0b9e1b3835f10d20b9a1aec43706b935f62358bf697eb2fd42128d7caa3f1f7424c41bb837620aaa87c4412a1d54761aa8d7c86bb209c416887910b20d72a8dc04f291554661de824f06350d76208835d05cd50663c8941885ab0b5420a55178d5a092a0dcc1370371545635682feaa271c2c2ae5511a92618548e5550f9052247c896836b258d51be0a0946eaa1b10e40a0912caa172214a84c45b0909541e3398786aa0309c4a0a87cea9ff20a4896530f80ba4c3aa7cc82b10d60dbaa7bc6a90f0d53cea798cb507aa33aaa79c3cb079e32faa77d15106e54bb622092ed1b7953b618082fd29d7015499b54e7895612942dc52cf8faa4b3aa72d1ff1b7d537e5e58adf02ea33aaa6ec46917ed536e00b8168a5d308f497454d9889e1e0431387c0a99b01442ae54cba922013c1c4534ba6962bda900d2011a45531e88a8173041152fe16580e3246552ee22d8480a9731ab4354838ea96336842ae549f8be2160ca49c4bb22dd4e3e2268e5f02c64e3aa48c38928c60922130c261065d52262c185f10c4a12ec2dc41998332064c019547fa8fe0214195545b8e16516aa3fc33106561b7493c51978c4a465aa3ec443252d4ffe9ff8d9aa51711e40ce928aa8e310c42434e39849e38e2a32c837037720940dd538fa8c64e3c1c4546387121adc1c64e43869e390aa2dd2a11069514639c875ea8870ae415f807b22f519c6026816884ab18ac39487c084a709541298670a87b44ac243543ba2564b1a9adc34f26b5504629e8dba8ab318942ac5407833a084a9ecc7a326a5416614b9058a5db20c49ec43bb87764bb41df531b8e864c6a7d5cfab1d163e8c1468fd2a8031b44a8353ff870251d29fcd1390909208e41181bca7ef10cc9f1c13922594f160c6826686f310941bc82fc8e2f1c5c6914eb39d66417413f903e86eb112c1ba93c4a70f112c1209386a7bb3ab475982871dcd0eee1a783baa73703449cd53d992521ed29e2c2ef08553c4e10b807f04310c5e7d08f13062e3f0a9e1c31120454ee63c2838aa75b1bd434753a3884a0bea9a1d3431d593a1e743829505123e22743ce8704fa3a127d5cfab05160a2474a4fab9f560a8474341b9888206e4896539f90da209a9cec13303b1) (q (ReplayFast.packedGroup 6 0x12ac7c7864d0c353e3e253911f1b32583a6eec895094e3ffc94184e71bca405244ad627094e12947f78fdf1bba13b4b0f8fe28ac312947c78fe10ab23e3c6cc85610b3713a480145618ab2129c7c78d991fea13fc7f984a5112a1eac33c84a90d1615842d187848ac315642538f8f1b323fd427f8a830c962354414859b2c7636f453c8a6101a215826ccc4a71fe24034b1384eb09c61a0433c86fd0eaa09e43ab90071d223eec80282b505660ab434e8fcf1f263e9c02480751b32533a7c7c55909c61a0433c933b1f1e1bf288fc4f909ca3fca7c7c55926764a0c25384a50eaa1d5cb0d84fd2c4a13947fb8e8f1f723fe434e82b505663f347c7804905c2447ca67561b84f24cec25384a51fbe3edc7f48fe709e2159436386ff1d1a0ab47d2890180ea0c44480925aa677129c252933b1fbe13bc7f2533b89ca13ec7fa5283894e12947f784e51ffd447e88f9282a28f112c11b933b226d158625484a5095618942e0856102661c2c8a38d80a85b0d3c225942cab97572c6df54c3843e08843f84559a986156454155eb8f0a40222acc5592bd637966f2961f201957aeaf596370ab24004b0d8a78abd7292cb1c85fb2bd536161a783e11b0958e6a618a82ac6302dc29154c38ab2530cb1896372c722354b1dc829123e36f42a18a58ac731564a6154e78c4a539ab1bc5592c4d534e25384a529a5530ea618648ac4f12947f045598ab2292ab0fc64d226915662ac961f2c4d58b641588bf0b39589e2fa8a82ac3f589cb16961eac6b11e43ee96338886125ab18c8d52c5b247c52c84a5105258b46de561f91aa587c2ac85e11506530c323561fac3e29822acc5590cae1f6c2acc5591505587e30f961eac5f15047f34559894a530c2ac88d51052247cb158dbd14b258b6068870b0aba2982a61c63314e1156632384a5094e148c3d586790d161564a61878514f212942f28953037e5852b15c4411052247c9a38dbc8ab31564b14ca612c4f15d453856258a7e14f495d5147a28e29622cdc829123e36042cd92c6abd71294255861d2bd616ecb11c76d2c4304cc93755eb894a12acaf5561f89521294a56855b0e16587606892bba5762962b0dc5950b2e49ba2acc4a9094a12ac31285b90ab2156c3b6870b01a24bb28cdc04b2335210634f8840875b0ebc1d64c019b86198438a4b1b827604dc58d4aa598022c4c09c8aa4a53301ec94c561980c6142404a561780ca585a6a9c0690076354ab0bc03b03560a5404b489180ce4a744488904a7ab111c9ea53f18f024fc2498c53f1261241634e8904ac1f583c807900109de3fcab0ad6151e7216547a356158b32165c7f556138d3e533ab08d18f01e23682b07d60f200613cc7f8560f8a0a13b47fa560d8d320a4c70549118d9e13c44885607809212daa67c2e1051e47826b3c05d1ace533a89dc441227629629afc7e925454a9e14686c5254d4b660e880bca3af580c8ae88e725b1158e1888562a29f49648a791d6921301bc2b391b4920b010cb0348e188fe30423f4c05926bd004648289090fd2203400880d88e2723cc4708712ab9b16c4ae6560ba3e21352afbc3870aa54a9e37592a72bed582667883d11a15447688e8d0aac0f150c25a56058d261ba2b01c69b0b2a14f4258461785c24782036c06d050e0c3c30b56018d6a4462455c8ab106236fa26bc4e50a7a1a7426b8001096957fe36a86fca4d3189493485c08c2f1b1430b43a388be10bc1a384810746220a0ddc13903764f8aafec45f0c6a46faaf9c885111220a448f88a92be307bc96354eb88d6085a43ac175238e0f34a32484185c20a44420487386fe53aa2e1c079009a170a1eec39b07ba21cc43a88df0cbd21d643a8873120e237caf846638cc61dd2425d5f321c242ec27c90e6867b01d4188925b10960cf2af9d5f321a2139487955f389a213b4af955fb81de1572afcc27d20b94a7601b929c982b00ec60a55f780ce4a761428094a4171b3c90548f78a86010c47b929cabeb429c273909cabe7431c27390e0abe31dd43319338abdf3e347d1827f1d1557b68fe9104abd718742dc55e98c2a18442dc54db8c4a16e28a9c02329b512e63a09153097107b60f695e791621912af2c4490f75477e23591deabc705d42319498a23318742f79118aa270344a8955e19b02577e8ff820aa7e30d3c1f293f0abbb1ca43ea87b8abb711243f191b0a6ab11dc3e447218e424d52aecc0ff23011fcea1987710fe5575e21c912cabab0204a68457f80de15fa70bc03b1c2d380e1438e029c03078c7004c59886631628f3c3eb23cd1d36166874c91b3011446c499b885200d4385841d0601217e42f899a89b301d426c4819893a20626c6c43d1b19573e21995ce9dc3575407c4ec19d8213ec770529f8bd24a7aaeac02902d1574e21e81f098b310f462c52a1886a4a82ae8c021002e03e2ae7d3f903e14cae0a4932aab9b16bc1c655cba28e2332ae4c8291b7a03442258301084a3612ae3cd851b7a109488955c591aa1922ae1c057099539c62ab8e70859f0b3c3844ecda16a3b047668ee0ab83185430885bcab7f10f489655bd883e105c1c54efd8a863bf217ec22305f956ee31787c0ab73463c2df55b7884a0d3c8d24c598882316272fc44d1cbd52d637e92cd0daa52d20a8c58702a156d628190bc9c8707947214d8b887a362a94dc72b29b1) (ReplayFast.packedGroup 6 0x4bd4322458fa7c604e44114561914e235a19ec7d3263906f619e90c1067a57bc0de44ab8e96525a0deca61037a29c2254c2c5064f11dc97c41bd867a078c89a833d0c5215d431981bd20ca192446a88dd123e222c33c868b0f0a078c5448a79086a2334a1989cf141635dc4a990a9143a0d3c19389f108ba46742428339078e373c4d14495a3761212233c5750c910cf619e849512da15843ea84a7094a12ac7ff8fef149613946cc433d892a25b40de843320ca1f4425484a50956292c19e85e128f6436c4c4863508ce20d488a882911a607c432280d11bd658a2255c1df09561a022acc0b7023912ae01384a5005a18ac313947b2c52298453c89f114e218cc25589890222119c07f9115107a3c5c6c388d30b1e290a255c4a70956560224ac1bd092a1f544b6843312a61a04538862b0c4e18ccb14855914f11a06013802d28f644d44f88a7103ca04444de8988892b12540de45598bca191445893e2892b41942b041bd946e1f740de849888cf29c44c491c513e106f651b849508ce11b43ee8639037a180ca6991c924fa125a0deca37067a156c0de96352c6e292a0deca37092a06f40188027034227f480044958fba009c0168d690932363c3a58111023a074419e855888cf28dc3ee846d0d0e1a0433c80270d1600b45018467279626b46b484992a4612545fb86fd0e961e1c3b081110e6e04740e894e688cf28dc23687dd22d619e40188027003e1a2c25284ab005a119c49b81670b82520c3c395db01f202cc89a4937a8fa28da233ca3708da1f748b58a0313aa06f431c8679094e00c4013801f005a189c3128d6928f61ce408889610886119ca3581a107da4ff42f894b50bc202f43b0864502321c2c46988d501a24454451893712fe37bc4bd493793aa24dc8e38a1c92c3275433c8031003e1a2c25281670f0e16fc2f0864511a6235488a8829131224dc4b091c7238a4724509496192c2375c4ec4a0388da1f748b586870cf2007c01681e52c6a44d4a9283b509322fdc31280f90e6e047c3b0955d056a0fea412c825238927f625384ab0bc217624eac6330c6a25fa4a4c13b10e920ce32288b11bad20964198644837b06f451b855b8fba47221dac473042e2fbc1da8498837b58a42ad95ef12da29c42bb81bd12a615664d68a4a837b3774af7835b0062007c0d181671512375c4158825026e068c1ad85591496287432094d3079a0d1c1fd89a3037a3d3414894de8ab7156c50e8a3708ce282a2adc9d50ab625224ead629094a26c6396932e929358a4af7896c8ab7156c51b846d136215dc5019143129126c63ee846d12a626b424a89fc935b17e4831455bac7658a44d889ad2bb62754220855aac7758a451b843d1416156eb1a89890952129431a91c7106a20a49f181f101a2156c3128a78928b0d1ca6f45718a5a03fc2b849378c6a251449b89492c73471429680ff0aea4602b1bd4d320c60feab18c2b30df9589e229872b0f754fb622993ecac3f08b419d90369bbb18ac6ee459faa1a50342cf4f39895e3ce29f0d3e11252102c72b561b8ee23d1aafac33723830b0c07f91c0abdf12a4252862d01de156aa56c0ef1cbd520e33c868b0f0e1e2ca39c62728cf1f8c3959466a5f31d2c19852838222558288fc3ed093143be22a820287c30f8497c50b7888642da86dc479220d43363169472a19713ac74a4ea3a07a40cc1428ea2a18702dc0ee50c183c618bc89a50b7869e0f841c650a9886a4cfa6ccc4a71ffe3664274901aa13f08dc1c7508f9162192a743ce872bdd421e3888e1ca10b11b424a508382e6440a832c7d3151107b609c81ec8b1f163c3225063894e1294b184f8f86724ada6eec4a9094a520a44ac6570fa21f8444a8a8892430acc12545618ac22a22480c1e31bb9212e44a8a4e867b2404253833d210e139c27f84f921b50cf64809065094e423c19e911f21de0ad4425961a867b138c34086790dfa129448084ed0eae43043aa90c3223e4214425827905660ab4490906305c20cf2425c84b0fa2240484184ed1f1e3664843508f894a3f7a841c4a51f1e129c7ef4f8f90961f447c746178d3e185a425c9011096419625384e709f23fc2425c4a7094a212c480911f210e420c832801f223e138c33c84a726524b342ee5083a10e129c25282b520cb419423f908309da4212843c4a7094a421c85b85052165421e27984ed217d419625384a52bea13b484d4901a23e129c252908f04f252b494182ad056a421c84f90a920ca2404425847f2c3d240685e92830eaa1d5c86690cb0aca1bfc480561f946e423c88f84a5295a4a0c15a8498a15352b42729000a13f427c27290a892031b1c480561b893228daa56c4a71fe5423e25394ad1fe5421e84784e5210d52b627186810cf21bf4a564921894e12944908f92a99f111494b54ad894a4a0e94190bd09d243b2941c4ef09ca4322877c4e30d0219e437e50cda1de139486650b5a16a13d42858501216d29f627384f31d8529a653e84af14d1447e88f928309ea139c2528e8c9d9f13fc7675283a23e4a0c25384a50a023f7a941c4a71d1d447e25384a51fc63fcc2758e928ac315844b648958ac22254311896c912b158444a91349bc3187ca564ddd8c4644d244ac1e312d9204625384a51021158625384a50ab21584408c8951bba20446f084e51bc937766ee88950952))))) (q (q (q (ReplayFast.packedGroup 6 0x53dc3ab81131f823f547cc8fad203a0cac78e8369061e275a706c447088611ec00e802f056a0fcc9078a0713960894111894f026e3cd47998f311e820b7c7798e0d02263c42755c447088619ec112801d005e1a3411189a1056e0aec213920f0f0e25a423d894f140e08941119231026e3cd47998f4300ce1d448fc8f44884f08941118426935712643ab868d04463bfc7ea8f99295253dc4d58369203929161138229088a0bf4ad8842a93f70a4413d8eaa927324e40a0892c92cf04dc4b3493f803a00bc0b6867b0d1a1e3449f8a4d13f6291409d961aa9df0d9ca7755358792542aa91c0b52b21542ea99950aaa0b116c22e89daa9eb0d1c8a8512ba86644ac01654ef86d249ba4b1c1390276258aa73d4e71ec213f47ac54e789d613c47ad49f9887254aa49ec9f9079a0f2449e49f992720f444fc54d39fa23f743208fcea98b0b8477b54b783c611548a054b586ce281aa4bc473228125764d58933026e2572a47d48f292d52ae3a5832ca95328e47cc82df1f8128e617282e31f1528364aa8a0d07ae28e2a4bc22504463e347d1827b1f69523e11282232afe3e82a45ca3329071f4c5425465868e54d2384c71b0f9a105c21087bf0c221c222d9ce5d0b6551363cf87c6a86f0f24a7754358e961f3a996c781265950ae53e8ebc947f28fc105541f869e099a9e0c15d22314eb63d3887a8c17151c305859ca723117419b95628e430b34390536988ea042c109533b88be4c163e992f98e22486a97ad11723894b763549160a5a705c43e5401f8206007a95fc79f0f321a3a90dc435283e121a908c7df08da1f2a906c885026620a46c05203a22a440a8fac219003e085a8efc45f23ab519410551339052247c6c091330f61470e88a91c4a37757648e2459f8282167a6b5c03b04fe019c6b592b2816300ec2789504814b02c40528032a3730a1492d51918d861a5c27486e6a2e700f427e806729c545c60628053003d1b6628093688403086420b820082e31b643df870102e1450e1ff8fb49323264438087770e6d44d635285972c0d2a960d28aa49037369c90293a4869b1c0436d868e824b04941cc834d103605f248dcd81123636f288dc61f0ca90e1631a95870c890bce02a82f3070a522a3e0c0571ce2133c35a87c0a18313c404c401f803e446a832c01f23bd418e00f95a2a05b007c816505f803e4b4a82cc01f23a9412e00f957aa057007caaf5029803e48320ccc01f03310c1600f8304821b007c0865007803e464272ec01f1cb93fe600f94369b13007c6c44faf803e53d24c8c01f13213d3600f94348e8b007c3a24f1f803e52da77ec01f22e13a7e00f94aa9c57007ca624deb803e52a26f2c01f22e5378600f942a9bbb007c7154d99803e48426c3c01f2385232e00f88ca82e3007c0b8468f803e1a3a019c01f006535ce27e941091df1b140338699052a00ec6b992b311de025c1e69305272523be34c88ee9ae71b1434c8295257d1dd68c1867d0a6d17468c1867d0ba2153c265958f003214dc2d3401180221dd26a9c07d2405198e34a8663256930b602c93128423021410883b922f124860278920982b35cc9c84b99985a310407f8b8e963701442644aa58076019404b498f824e06fc026898e95130f24a844a83a782176253cc789243616ea538c01f2b224eb2534c07b055a0732530c6d7055a4dda527c0671829292eaa18884946f0aa496c4a1d8d864e62509c4f11aa5282e14887f48b73160c2f785b8940711b43e749b78882035ca2649a7884a106c1c448f785260b7c4db4351803e03841a848a5803e039c8254895955230141eb8c108fc32c6c552468ba9f6000c8fa4679aa1a2e62253c3d5067612220dec0fb2371007e0de88950bee007a0c4c10b03110bde45f88a482f7401c2538ff080634b7446a402d885e0f5c2424027886a48b200fc1bd134e1f8400f80270239007e00f802782f6009c016947b239a044200fc11b003e269c01380bd02f61d7c15982b50cf200c434592c90caa1884311878514e205a41c782f711ee40224fec0fb1f5e0c5a4fac0ed05f527c63ec91b293b310f49f14989a68609fc14c9072894b40a4252828f052609ec82f44a5894a09f482c490187de523a47bca8914161dc453c42f782260bda253c56b1e350bde0bd82f7094d06f60de8a8290971a7447b44a782f6129c7f88f19102315a47fc42f78ace159478f417b837a2a0c48081bd150605ec6f0861f0e1626220bdc1bd150605ec3f2953705ed05ee0bd8a368fc31f443f08811109505ee4d3817b14c229c42b98a4a934f06f454185f51129166e8159037050a3a7a252d055050241ea17bc1bd15061f6c3a58895004e007c01680f913b105ee0de8a830e96129c00f84a5005a27c407c82d328163f847f8926b1f7618744d389f5200a1d4417b90030b363e4c34b86c30dce0124473829302f527d60de8a83112a379433c868b0f5a57aa4d3c9f514d20ce452794d3134d27c60de8a830fb61d2c44a8027005a276608d811108f256145f749d5823603eca6a43e188860f824e7d03f20a60a1c81a49bda11e375a0f6c5e503d9203e170880e935b034408d49a38a7e14f477f4989806a44d24bfc0fb290925ee7f08efd200925b621e82e303e125862368bf68b374cec25384a51fc2166c7f84953886606ea49bc4332bf91a1eaf3950c8d03) (ReplayFast.packedGroup 6 0x10cc22e83391f1e0c344d2844b05f2281ca95948d12a90c3622e89690866077c385822504461e9c52c913b123a249c1e387f920663604503835f06ce21e4184830d206a1d4c8184e57878e395a7c7c70b006a4502753ca0707ae253a732d2a1110938d6a99937a9c1b10cca9a49f588a227d24edc0411cca478249ac9db126918063008656939f08944e78e0d20ba0a0484c4e0d84f60a4c8394d79844a088c2cd827b05223a9a522ca45084d0dce1e4834706e529ee39582fc94cb1f548d84a558c6646fa49cc225044e24e2526c4332bd9285611482232521284622a894093b725c40ba89da93570e041fc493392d2253c49989ca9317284423089dc92e707140e885da927311dca55478788821f4c1e78484872300740178787283617bc0b48391127217bc706867b0d1a1e147a3439192d2262c1c88787283617bc50283c70cf61a343c2802f003a05a483885f5099a25cc4d5894e92e725cc50a913b2a26573a50ac45f08b62614a538a1493570e443c3941b0bde28141e389691b96117c22d89ab0f4628624c5c3910f0e506c2f78a05078e262c4b44391845219eca0d868d0bde1e143c3802f003a05a41118391082e28141e390710bea13342f0896908661f4453a87cb0b9638d44aa8a4d0272539c2c74a1f929e0f4450c4a058cf60074017868d044605a4904498b92aa262c6e58a7a935726143ed8bee9317117c22d898b140a287a4b9ca552b9627023c3c9690f0e0f1c7cc83e512e626ac30e93c10eda29943e893c694cb10cc4b18a84935729d433d868d0f0a1e1c4b48f9907ca25cc1f883c70bee10cc4d58485110a20a4896813320e235e4a188a649af319ec346878512d21e1c7cc8433078e0fc44d583e512e612144428829225a04cc83895cf0bee088c4b1913b0b32272c1728f9492e711648838972935717dc21987d11af226ac7c78a5d13425204ad389ed13960ce4838920d09013e3e21989a514ca520422589f31f1e41427ccd0811c1a3e643e88a75140e50dc8e48a189f333e6454250818bee48f27ccca752a5a281a3c3c9691f321e1ca4089ed0672548c4d04787950a26ac11487870fa2281c6ff8a19068e0f248a8944914e926aea4090808f0f19ec34687870866121ca1e88851c1a20a44d54f99950a3e642258e359c6a25a28fcc5f7283538d64e5801d0056512c52e959f01f2035c71a50efac4a3fba840c45f08b611744b8912313b540ce2259032a0e308a41119294a0a310cc113822303e2034417d50338452088c1c59623071129964e889a52b4e299216dc1df1106221443c882905b6574a7ccc22904463e6280ed2c715093eb613d829320e13e661c4815d27710e3e77f838f078e25a42448885105236045424eff871e0f1c114822302660e442278f8b09122214414891f12d22a146de8a5905ca272a25cc5f50cad0e3ea918fc90d065464ac880b904460e3c25c88fd1aa63ef47dd8fb909da291a25cd5190eae088c1c7802f00560074012906302d2163413c8f8b1f6a3f147e08fb71f761a7c024853d09713bd6a548ef51dfd3d161118fb51f1a0b84a8c8fdd0eae3f5277aca39298a3bd2758c3472a61384616f8e109d5718d48e34ea59abe2862743c3370901258ea1d8484928307944b1493388663634240888510524fdc8d88a54925b24cc4968477236225026e5c43327f24fda502c471044a08a40ce8d7493ff18acaee49f78c6a1214ae7888301a2445410680fb023125ce22f845b12e525064a0893513af0cdc6c649ab9b0204cc88c432b844a089c23a832a92cb25944a08dd713fd259e2f2864692c711e48a0494ba90629fa49cc9631272252a4b1c96312ce28124cace610eaa2fba49ec62f21dd24ee49e89f714220f5c49d4959844a088c81f95f92101109e2368426925f08b419a903e884f00741138025045200ac2138449296e10ac05995db01f1124632388b12ba5109e33d868d1356109c24889cb132a110c223848f13ae1e1c4ac8dcb056a3aac4974dcb8e161d824acc9590e1638343b086830cf60ad437e92750a3e16fa4ebc4270922265424789ab07e619ec3858683016e1bf43b04995939626ac11382290856088c6e582e11ba5256600e802f0396059a248c9cb084e12442238443135608941138223132a129424c8755065a25644eb8335291d25661118225094a09e4341867b0dfa02dc4ac8968932b26ac2218447134225a4503952312b30074017816704463d144a7442793563a1c7588499088e110c2138ea51f3124be017801d02ce088c4ac8995125e3d1609b8f449f3319ec112868d04461e1c4fd89a09d4b089411189cb1f32268475982e11d4a0a1481a44278cf60074017868d0446109c90787871f5a272c7d8cfc905c23e7a7d6c2231f323d1c4ae8fc505c23e6a7ccc7ad15093d1679a82e11e613ac624b8e879356089c1148e870856088c6e58dd31d470b844e54e87891e3a8c11182251d0d38365428e0d140d3a8e2479591134127ee75189fb20b609fc758432b82160caa4d5c035135645024e7c2250446273a788d051050e40ca4d5c4431e2226aa799ceaf04fe415278ec3d9129d3c465038223044a3e5c11389cb045a3e647c58751066a0cb44f64eab844a088c7d88fc504f63e6a706c77114e926ae75589a1088e110c4d58e0d12d126ae11282270d1a088ca8c84991356)) (q (ReplayFast.packedGroup 6 0x3efc40d8fb322fa01867fe89092015000e7a480611e463f1c0018ffd0a1e257c74d803926b23ecc00782851f3a01748c99371010e16347bd81a50242095c0488fdb0ffe0ac440a92b92a2d000e80580611e4601bc7e386ab1e92159c00186d1076616bc1ef8fb3001e58c47ce43df8d560f7a2d7c06102390ece271851d0a323a6c80980390366582c04940039f8e01847918f4920460ecc271851d0a324bcc74d9013000606cc94943b380c20ecc355811d07bf0ab49a443b39f8e3ecc0078f9d023a046c159851d2c2101d627883b280c33d2403a807f00ee020c0408f7b1d363ff47d9880d1f3a3f1c01c8121034a018400b828512b6404c28c93710b1a0f7c7ed82b1269e545c368835b2046051440b925a87bf244480540759e9237d45098f9d26ca3ecc8c98ffd149e404c28c93710b5e40947e3807504f20acc1588e9b1fb600e4427836b201643047138803204621dc1ef93f080eb284c7ce805d149e404c28c8fc71bea4d947d991931ffa01d499282d3208a408c4cb8283050a370a822c6d1269d370e74d8c5da5b23f6a527d1931ffa3f1c5098f9d149e3a6c6fa93651f660a147a481b300724ec2527cdf526ca3ecc02e82b31b2a257c28e8d9310be3ff49b88fc70896402c2768a4f265205446cc93e8949f257c7fe8fdb05064dec92390229427402c7a4880d1f663f1c0228a132026293c271851d0a1e3a6c7fe8291036601a43fa88412875293e50990131f8e08ac5278e9b055a257c0898d930e0a3ff478082fb204613b416f856518b9293e022808d0522141c0d9811f013220bc3ff901f231a185a509cfc70a324a1474d811f052220bc9ac901f1ffa1a7c1708a12909f06dc0d8901311fa3d22406cfc7001f003c7fe880d1d36293c7f6895f2032213c791899920460c4408988f71e01213e4068e9b001e3ff45278fed12be4064288827b061e369c47b884f1e02219c417833f1adf0b8480f4a4fa016293c791880d1d3609ec6b7893127f135be0078ffd101a3a6c03e84e309f6462480c4a4f901a3a6c0078ffd00fa402c701928f203120364068fed0d9e293c80c880d1fda1a9413d900b240a45cc811853d2771293e4068fed0d4a00ec28192a6901b00ec033800f1ffa09ec40690190d321b14527925b1b4e408c791939709c64a9a527c03b109a237c8c693c72702185c271883f9e0220bc80f480d8076019c0078ffd04f6143c406883f1e460c3c9ba87ff0ffa463446f861704b2407c32c882f267a3c0241fc00f1ffa4e5c9029022901b20348098507201520360078ffd0d5600ec13d8dab0b9a3d247bd8091034a1ffc713918d2782408a367c4fd2015003e527800f1d3613c4805400f949e003c1a1cfed09ca402a007ca4f09c650d4367807504f601446c986ab099a14e42c6900b09da404c92788fd204a3d2402288d9107e210c46f880d10ce370c9598f23022601dc78082df01b2003c6b781a3017a0ad47ed83d10685293e52790451d35293e527900aa877407c3a89022949f00eca1a827b10aa408c52787ff231a4f02a1ad0190d3250d4a1d8e9b00764a9aa1dd435208b41148055435a03213bc80553c78d32239437550458d9e09ec8228f23278e40644d493f8a78f09ec8228f23278e4fe60898f00a78f09ec42a902312620b7c7f68d930a724f1c42188f510ce22e41a185810ea2407c32d87d327e31d5481353c780824f0630b93b98ea2407a9bdc855201504ae148803b1e4603141128081006637948b8812b1ce23fb427e87f51ffa462428985daa40b293c9029080a6df1afc11285090fea4dbc3758ffd00ca23b47bd880522e202647a481b32323173480944d78aca464447388e522ba3efc26b535f9e92263c4735357836606b47a491711ef54d0628c851f1fda3a6c29e869d007a01a4a71533783c6160c2aa8dfca65b1154add52e98d521a9c3dc478f8c3a1e3c37e52d386fe4cda95dc5b11ce14a86090839d034e05f294ec04f26814a6624d82af26bd26a614989a896172c44a198b0aa52b079c6f0899aa5230bfc926d30f0ab948f621991bca46310cc4418885222a20a488181a92259221e217888684b701c412d503188c240c2907c5f3265929f627a8a7ca41b13e4b01520980ce4a728dcc19128dd454635f9604a103019c8dc47098faa1c22838c477286916e630e85b894d3147c5345033889e4fc2803c2a925312426277890893271aa490e49218842401a42fc6ad124107ce21e81f284a7087412944119112217a205c40b0821100e2018992910f0f24443425b8516096a818c33924990de60ac83789f33107cadb4f8f8d4e54fa717c0411c5d1b0614a86c09c9f118c9ab4a7b87e24ba2506d2bf0f952696224846d134927c61ab876a934b1f6496989f0803f085c00f92d4892b0b147274361892a191a184c45314f50bee078931485f3272c17c844505fa1cac222822704460bec0768308861b089c114846d08550c2654282270446111417d80d105fa1c2c95d896885f324e44e5822704460be417e82ff221a10b422984511466281c068896913da117419c95cf078e0c244d2952314190c260ef80d1044a088c3d38dbd104e20c449492c706c20da443c83091f110be649c89cb14660be420b822704460bec068870b0e56089c11189f512d24aec54242f993da08a4113870b006a54f411189f512d2) (q (ReplayFast.packedGroup 6 0x469a10dc2a30fd1043603480010b62402c707899f0d263c04738901e81cb3f1c02280e50a1a404c37184e3053e4c84112800100b606dc0d68fdb1ef6049c6d983b1006609dc8bd810d295d039607281c1853e3f1a072c0450a1a404c37184e3000203947ed9321035a3dec6d983b104ee473c10c40e5808a143480984e3036e4c82022c00100b644848128695008a0704157822f1d3603947ce803b0e82463447383b32846407c8a890230436488c7fe808922610ece0728f9d038200048909025008a08bc74d803b0e824634473884512160da42c685b10cc6142c80940e5845e3a6c15782250002448481281c1008a1a5402d9371231e16342d8917d20263ff428581b70d86230c48b8ae31ef600dc0a5815d010a3c0401980e51b2108be157800100b601ec1178f9d0d724dc4152824b02ba02f2117c3b320260abc0e0804500024484812869509a60004890902506d21d0411780411e0220bc6b78fc689a7463447388e306f50ece0009121204a0704022869500b616c43f6937128463f1c29c8f9d203e0b841b4822f1086463447a88e71c361c52157cfb300020abc2d89371075f20347ce42afa0260abc282900a855f07041e386e5000244847d99025008a1a5402d8df504b6291c60c8f7b024e0abc74d8079037e00cc26982b9231e14cc2da42af878e306404682bc838301140009121204a1a547ed81c11f3a088c9b880610b1a16c415782a320263f1c74d8fb30a164e4c47288eb11da237c46288051b4e48247918f0126ae17aa0e0cfdb008a000489090250d2a016c1d783b3101a3ecc1548fc71d3600ec0e085b10fda508c29c901f0c2e0b84421918d11ea239c38a86610dd507061d782a91d3600ec7e383b30002404c0e08f7b00ca06b47098841107d0706112805b024e0704042803309a616a48be85d689a7016c3f683df9c0247421d9c3af052e0aa41ef8e9a875f0ebc74d880d1f660ecc1efc4f706f50ece0228c18875f00048038297901a3eca022c00104f201147ed80611f3a0a641408e9b200e3eca030c6b90fd1011613c800100b60a8414b828b1d363e747d9929d0d724dc40ae824a800300047e3403992123c8a001d17d1f650006001901900023c8c0228f9d007201847fe86c3075e404c279900b07be0ecc7d9870520461594269889f11da4b6c812849b25e23f6a1d9c4f3050e0eca1efc4f304f20a947d983b3a55e482a1d7c0611ffa0004791803900ee01147ce86b900ba000c80c851b249e47b42f98063204a02f434a82a520163ecc2778e0b24ba482a031c279053a3172030c039008a3e7435c80011e46000c80c8f49133214448f58d532046463c3718fb3050e402c03090130a0a404c2c6858325323f6c0da9185234d018635c8d530dc63ecc8f585110d7a01dc02e85f3017a17341578f7b24823f6a01cc00320323d2474d803900c2018c10dc5092015018e74d8fb300ce406414f937c80c301147ce80011e46000c80c8f4900c2408c38282a31fb606c414f900b0a124c82030c00320320a7c030880511da4e348054061800640640228f9d1e92402c14f80390a121fd404880991ffa3dec0d893731fb501160008f23000640647a48045001e1a641498fb300c23a6c1ef901f0d62018c473918d2702086c46c8f0105a640942ab8e711322402c9b7902280c73a6c80c8293075e018c7fe43af801e3ecc80c829304561b8c1d985af044a1c148e78701057e0ebc3a98a0c87bf3a6c0078fb320320a4c022822b0c2e211c8c6880511ce018c7fe86e307664e6455286bf1ef6408c3829503239d0ece271839280c713dc50e4061801e3ecc80c829300c24634473806307be3ff2031c081264501869c093f88003000c80c80011f3a1a64149806100c63a6c2888ffd2016242492e8e0a80c7018427180011f3a003c7d9800320320a4c7a4804500c64dd470983b30ffe2014780901f231a23b435885571ce2086c46c82d3204a26442d7d0230d7e4e62030c0011f3a003c7d9800320320a4c7a4804500c2407c30b918d11ce000c80c837b07bf1a6436186e88767000c80c80011f3a0a4c7a480450c2e211c4029375012237242858f7b23223ff2030c0011f3a003c7d9800320323d2402280610626408c36e830705261a64358882f1e0203049c082df13b6211c29c88050996005c028827322f63a6c15f809107623dea030c00f1f6623dc780806106f745f47fe40618d860a4c34c882f203e535c30b400181f6000c80c8f4906f6000401f80391e023a6c03086b900ba03ec6fa82a500f6359c4df93111ffa407c36e90230ad61cf41ef88ff09c6227c8da437b8d72017407d8003203237d41d98e9b06f60a9403d8d6726223ff436e806f204615ac1ef84e3236a53f444e8f0111f626fc39e901e87bf0a94b08811a86f70ecc74d80fb00064064030cfb3061e369c42988df113e2394030800320323ecc14386c50d7201746fa91eb1aa601f428886db231e408c197837b07be1ba48a88695203e174481243df9fb63ecc00190191e923dec1e081a70736370455f9025249e075a1bdc07d055e4ca4124824b02a236641bd93e88767000c80c8f49053e095c0d881a51fb63dec1d98fb31b4e214c402961920150ece1d882a326e6021413792791ffa0c1c35e86dd09ee1a2c2b5902284af0a7c12b84e32641095e14f93a50ffa) (ReplayFast.packedGroup 6 0x1a47a480470dae024c3ff915d0d42409492580891e0221cc7ce8d73226a407c80987510a263f1c8118a0b1ff902260228fed0a7e371c48284b31f3a407c2c6837f1b721cac3c4407580123a6c0348f49036206947ed91a91ef5002603a811b00ea3c046fa93271f3a01ec3828fc72046402c16f80451fda0024058407582263c8c025807b2016022403a80b1a51e3ff203acf7b00d601147f68df5264e3e7435286d726ee0e5403d80691e92139440c90130a3e28dc05e8df5264e3e740348f490dae3f6c0eb80750a3e492c8124089809601147f68df5264e3e7436b937700f601a47a491a91fb64e9c7fe84e50162071c04440b1809601147f680bd0a3e02267e39013051e4c7a03ac0451fda1394378828f1f8d01b60228fed007a1a948f082d309fa12d429c8d73203e1d4481180531e4603147e3812b01f101a60228fed00d24d847ce806d2baa53444f0807b1ffa3a6c27580e500e901b680580451fda01a49b08f9d0d4a01248d48f7b00da3a6c53490070396404c27185171ffa01cc0448f230ace135444d915d282212dc92c901f0b1a40943ab838107fe4f540b54089808a3fb4382811320463c042b28e2880db402c0228fed00d24d847ce86a5009246a47bd86d71bea019427e806d1e4645941908fc7075a0a4471780951ab63c043ff82d3018a014c0fa8328810b03ec08e40798a7a4b84a08406d81f62fb2034c06d023a01a40368e9b1fb604348058705204601147f6803d09fa1fd41bd406980da3a6c7ed8df509c601a47fe85130112404c616810d1f3a01147f68e9b036e402c36c87ff100645744628d73203e1d5c81386410bd901a60368e9b00d23f6c6fa810d00f202043828c2d20463e7436380b1201501e67ed806d1d36043427180759e463a6c03480451fda00f480585672c160252036c22500f60134a68830700da170c09384e30a2e00cc082900b1ffa02fc791806f00e901b603d94d1060e1b5c9bb846f1bea4c9c7ce804d1fb608940228fed1ef60efc1aa8033017e01b4271851720163ff403980751e4603147e38f01051e24c203ac56725121352036ca6906f613442ee404580da3a6c022901900ea4a147d9407580ea0004022901911fa01b474d851d00f2170c2ee4079808a40640368e9b00c30acc1d7404580ea3ff480580611f3a011444f88ed2c1a3f1a022c0611f3a01b474d80452016138c03a8ffd0d86242479181131f8e26a47804061808a01b474d800100c240942db82d11ac20e1c9c2910b017605aa030c04509c601d47fe86c300c23dec178889f11da4b6a030c6b900da3a6c022900b09c601d47fe86c30002016c6fa812700f206fc8cc80bf00c23ecc152824904960e0c9c48d9906ee1b742159023077208442b28e6b1e460c1ca7d406180da3a6c0228001024e06fc04290250d2a138c03a8ffd09b209e414580611fb502162db884880eb01b474d895f0a22011480c406d80da40640428f7b00ea3ff4043919280eb0004036901900ea3e749b08fdb1bea016c0428f7b1c0a3ecc14488fd202606dc11181c31e4645c478080372761070e03a8f9d00da40646fa800100b602147bd8e051f6623f480984f526c23f6c14481b71f8e22849d08852810b0004036901911fa05cc04285dc821b0a6c7e34085800201b480c88fd00ea3e749b0808d02e6076c8098fdb036e1aac02d850f23264d649a29121099a008c7d990250b1a0a241ee835b1b22442c0b3407580da406403a8ffd26b20a5a03ac0e5000201b480c88fd202613d4034803b00ea3dec0d680970ffe1ff48c68fbf05e21b1c81193c11f8d01d64068fb3044a0004036901911fa404c27a80750a7200ec02d8127235202147ed80331c2e02fc3ff8801101622e4805810d1e46159c2bd410d844a45c47e393631e0101d614b800100da406447e901300b64d147fe82d1204a01d47ed91a90bb903961488fc680eb1a8c01d8e1706d20a549c5406d821a01b47d980e5008a1b9404680010a4e01d42d8937f1f3904360368fb301ca3ff402284e3000212f480580751f3a070c10d8081010a3f6c7918f7b121247c460b407580da3ecc0728dc91ff901b60368075011a00044068f9d06fa50746c8406d80da2014476828d008a138c00082d1204a1a549c9406d875e01d4146804509c6000435c837d1f8e4824780806d097638b40d1809880db088c000807506fa154c80f8693008a138c7e3806d1e460a349bf85b120264d5c99040759f8e01142718fdb05421b94046800100ea3c040868fb3057a1b1447792091f3a20149c2822e821b00dc02284e301ca3ff40348e131f3a070c04080851e463dec0d5825680eb01142718001021a01d4072c08901c90436372808d1fb63ecc15e88ef1f3a088c9c290250d2a096c0368f7b22e23c8a03acffd1fb601d40e180851ef606ac13b82a3202501d67fe8fdb021a408c36182a10dca02347ce82bf00761c1479180752015070e7e3829f01ca3ff403486c3044a011427180011bea1ae410d8fdb021a408c0e18f01006e53a404a901f100a3ebc47692b5204a0b443b4854e83873ff404680450dca070c7bd81ab0a4e0a8e14f86c3008a138c00092bb2016407c44c90c08387000402d8127006609dc80985b103860f7c9bf4277811a011437285e10a4d08be47692b52049043614f804509c6043480981b71c0e)))) (q (q (ReplayFast.packedGroup 6 0x1f1a023c75f0e021d82022c5f50ca1010e120905e80730ee41db842a801f1ea43cb4009824201ac3f3400580d603043f74003801240640228fed000613ec8054003801e001474d80451fda00f401c88ed100a000c00485250a52025403285cd1ef500e600780090dde4062002d00b1f8e00147d9800920321b1400780451fda16b470180611e0100167e3800f0006002480c80451fda37d403d80050d7a1b0c7fe85152016404c0448039203e14f44078f9d054a4c4435b902525ce483201cc00920323f1c00180050d863ff4805851520261afc811800f008a3fb434b8df50dde239c474915d231a219c6e2917f1e923c040218f9d009236ec4498233131e236c29c82d306b6163404d82751fb61d4c01c9027093202ec4704043854a26fa002c00f000601147f6800920321a5c37588e51f7e402c2d68f01000a14547fe890900c100160228fed001e002480c80050d2e1bac80585ad1e02239c8ae88e910ce46347e38003202614848a78dc5204a3d240728f9d0466263c1ad80b70073012c961812901724a344f0846f060e0efc0b78340800b01147f6804300923c047ce82a5137e407c058800f008a3fb400490190d2e010c78080491f3a0a944df901f0dd623947df88e722ba011c7a49385204a0014001849d0962165438990130dfe14548118ffd20161c1401c400f80c6003c74d40638012070480c400f8012406404b800f203e019c7d9807b00c6408c13c8009203237d44df86b3009e4eac7e38f0104964c4417a82ef053a1b8c7ed8ffd06ea0eb4a7e8e6b064a3c8a033c00900d24062031cfc704f2002480c8df5053e0a1c149829d1d363ecc7ce8fdb009e0bd413a400f84f2002480c80451fda3f1c14f828705260a7474d8fb31f3a3f6c0078f0122ce212c79187052045003e24d90250006002480c80451fda37d46d4827520461afc0078ffd0a2a019c805400fa016002480c86bf008a135c7f64003801240640078e9b0382000c7e388ed100a239446f80631ffa01147f6800f1d3600f4004901926ea3c8c9cb839320461b8c2b18fb280c701147f6800f1d3600241d59018800701147f6800920321a5c91186ed1ffa002480c86c50005003e00780631831003e0318009203201b47fe86c3001e3ecc0228fed054a0aa47ce8fdb00e626cc983935e80e73dec039800920321b0c0228fed136635c447240638012406403180979f3a0a4c7e3406384f201b40078fb300f6002480c804f1f8e0a740318fdb26521772044c009203201147f6804b009a013c7808f491f3a165c708406d8006003e0049019001e01a61438fc680cf475c809400f8012406436280451fda003c78085ad201501860898f22801f002480c80451fda044c8058fc71c063c8a004c0091f660ebc0348061001e3a6c0228fed0d5a013c9818ffd00da404c28f80671e9202240e8849b017a1bf481280770da21a847919263204502260078e9b00da404c1e18f7b0a3e01a40048fb31fb60f041cd8cf080cf003c74d806d20260f0c7bd851f00d201840048fb326c23f6c1e0839b00ce3022036c00f1d364c0c7fe806900123ecc0228fed00da4d8424d8f49204a1a8403ac88f1f7e482a036cfdb201617840078e9b00c24c0c7fe806900123ecc7e3828310aa408c3aa90270932195c6d7406980d201860078e9b001201847d9406989c601a47ce86ad00da57fc7fe406d808a0d0a033c2831f8d003e0048fb3008a3fb40368fdb00ce13ac2808ffd20263f1c0078f9d0d5a35b2033c0091f66025c0228fed00123ecc04480bf1e9201d40338c150d3a4ee205fc06d1fb600247d99361075d01d60048fb300ea025e1428fc680eb408c044806d1fb600247d9806700d23e749b08f4925621ff446f8074811300247d983af01123dec0368fdb00123ecc03380451fda00f49b082b11e9206947e38285012e1ffc3fe915d11be1a848409025204621cc3a88f011122407a044c06d1fb6404c0048fb30b9a3ff404480691f3a1ab41588fc7050a420481186d10ea21bf480f9341201502260048fb3075e214c402884d22ba00247d9806d1fb601147f6936105623d24350902510e63c049048fc680db00247d98067008a3fb401e8289011201b44298805113e386404b901303563dec2e6920b1ff9022602286cf1fd901b60048fb30512019c0228fed007a53840348f9d00123ecc1448067008a3fb401e80891ffa02fc7bd85cd202636d4805902501ca196434e825900da407a072c0451fda12d46e2853d0a7e3d2480f95f71e0102fe0048fb3051201147f6803d2672197c36484b520461d4480f80b18a7a402a044c0091f660a2403380451fda00f48f9800924163eca03ad0811f8d01b60048fb30ea24f0c7e34069852e00260228fed00120ab474d86cf008a3fb400482ad1d3600f41558fdb1f8e0a9c7ce80750ffe20048ae918d10ce584c80f87570ea2409c811847f00123f1c1538f9d04f201147f693af1e0201a47a482ad1d36402c0368313068101d60348f49008a3fb400482ad1d3600f41558fdb1f8e0a9c7ce8279044a4dd4b0b8f231ef645c480589311e0101a60228fed00120ab474d82ab1fb60a9c7ce900b09fa1b02004c0091d3601147f680691e9237d480584fd00ea3f6c3608f9d011202049ca93128113002408e407580123a6c8d48f7b00ca01147f684fd00ea) (ReplayFast.packedGroup 6 0xbe032802b80ce08941118f8b1f4209fc744402583f6105c10b401d805e0c242138a33003a00bc012844f0612109c03382790446272c503833b07aa08b481b806507fd0096012801d005e0c2403391b10056272c52e833b08622504329898514fe01944a783db2b4e12044b4888303c64454a4b8ea480cb019c13c86830cf6089411180b70dfa3e5a015c45d08be24e44a08970804b00bc184842700ce00740128279044a088c25281d107fa089c1ff844f0ec2263496f402580ce09e4341867b1b3d0076032802f0612019c094801d00c60f6c4a7401d805e0c244e5801d005e0c24213806500ce09e41ff844f044e009411282231ab200ac82c845923a60f1c094833b27fe24ca032c939004a00ac08e90db022100be033802f084e111417e870b02020c32017c02f00ea01945198167072101d603382f906760cd449c89dc805f019c13c802f017e01d403382250446073c0e58eb30cae0192017c07500ce256411280670446129413c86830cf6019437e878f0c0200ba034c067044a088c81c905704fa41da017c01d005e01a40b6407580ea02260338223044a3e5a03ac0750112019c13c86830cf601942fa86fc811301d4a0d806480eb3d3c033822504463acc4e7905d207e09e4341867b0dfa49d4271851f0a2e422c849908d00ea44d2033c0890166036c07281a10c72019c113822313ea0cac09581c08343039406d80b31342022486d863900ce01947e4894108f2490c0d0844d129e291c2f48fbd0b9e1f3ca53875507f254620d0c225044605be37d8d96825728cc19b89ec81cb29fc0b3808881b7022450880b3934202240338225004a00bc111812b0166036ca5b914d28ea1f5423b84732882366c0d089ab1ee20ae415b89350ea2044c18b40db844e022411189f50d1219ec012802b01b61cdc49c81b681b704ac4d0808901663f040f18fbb01b605bc07281c303f2450206dc0b31f82088c7c5808903d63bdc0df80410462150406d416f8cf6007407786fb09963edc29e8a5c8167089c0448223134204ac4fa806703c61a2433d8025005e1a341148167016618b4314862f0e6e07040df81f903ee4504a4b84770342070c0b782b50226485449d81b083871d6c3e28760838326bc4e889c50fa60be20dfc2231de902ce09589a1011202cc072d519044e088c4fa80670d1219ec012802b127203943b08111023603bc39b94b728ea366c23989aa81cb5464113822313ea019c344867b003a009401587d501ca0fe4226904b13c61f14a4a40e58faa088c11282bb0172546411483e308e635d449c81e30d060074012802f005604448c1811b01de387c30d92610b06583c49f40b3825626840448067044a08a40b782b501661f4417c87d51e8a039449d84730f460ef2072cdad00d102ce05c82b500ce059c059944100ca0392059c939004a00ac3a880b3036f03bc088811a8167089c11189f50d1219ec0128d930e6e52dc8a6947508e6044c8bc81b11276287c6d680b2836308947d18f151ee60c3c49a416f804a00ac08e89390221059e311926a82572684012802b12724a0a072c22320423f247cf82e105f102ce1128a2b144e288c4ee84af13fa3c5a044c089084e111417e870b006a0c32044c96914662684072816f016606c40958fc9036e02241118f8b003a00bc0b394b51e6906de219812b090e22144148309003a00bc11181bf02ce3cd44ae9563036e25920dfc12b0866121c44288291f920c240df87b71dfe57b20dfc309003a00bc11194d902d23cd4871894f027252a44e0412b84460be40df812b0112362c0db8a5c8113089411183c7143e0ae43ab8088837f3a9c17c8433044612146c588851052259439494a92ba506deae78729295106c60598a33134203940b7801d005e06c40b38a07024e10cc1118f8b1e6a0d9c09b836d12c625520d8c433024e121c44288290362112c82841b18866049c2438885123e0e3c3b6901c824f0be419b8126816728cc072816f0362252c3e8801d004a00bc111802b061206dc22791d3236205a407c8a1501660f1c8a0892d14ea04e479a81bf1e6106de00e802f02ce06dc5038137129d06de18482231e6a3cc40db81bf9de60b7c4e541b784463cc479a8309003a00ac07c87291d463d0a0d8ca33244a0e420b7c0e5134205bc519948d07220c2400e802b01a203e4a9183c712d2573c3e8911a82df28cc07289a12a4625a40b783f1078e088c2198a07068e06c40328a852b9e44eca858a39139506c621982230612272c49c89ed066e3e2c6ea82db090105be1f58a1882570c2400e822300563f247cf82f905be0b8478190210e5203e2094c427146503960728129084e24e4a82898a8253109c094893913ba1194a53897482531174093c93913d904363ea8f4a81cb039422c8a4481cb28cc22e845906120e444a5830901ca24e44f940e592d20b4c341867b0d1a08a411182f92a663e2c6e98885205a1224a778a06817f47241fe40bb8aee46fa058d02f016241bc13f8ee481630a641408ea881374bd48ce409793463bea04ac0d724ce36fa044c01d005e53641f18169142901ee4bd89a32c5d01ce4c49343206a0a34829406d8c3a17ec32740698cf60074012868d00561e148318a0480cf078c223830c80cb522c4a58a2e80c70894111859b1af23cca030cda100b216fa024d41504e2)) (q (ReplayFast.packedGroup 6 0x12742518771286647bc2d0423586a20aac3e984350bc6163429c81a30f561e9c24e8013000e128c33284a1046a24744918925125222fc453888b088e168422c814306b611fc6f88feb081a21fc9bf863b1f36151c1b389a9091111fe3d5878888b319b424e86650cba204c40a890d11ce1e4c3738003081a1d9c22c92dd1fc9116635a84cf2b4a1e32206c49d093e3fec7f5840d202d111e3d384a3094216646ce887f0c763cf211ac58d0a72001c332865d093e23343d894330eda1664b0a8f3b26fe3cc411a918d11ce1b9c7a0840d8a1e46aa155c2ab14ee0aac20687d30f4e128c2508a5f21b64bfc4c38a0903c218d4a10440da1b61034213c635130d103651a90db14ee1e9c24e84a30942261c52f81e10c5a4bfc43f92cb141222ec20642ab9b46521c155933714510aae0ff842d02ae1e9c2f084a309421f4c15581e10c6a117c14e887f02e6220cac581d68557521c06881ff082e368c8bb91071aca0aaa206c1330ee21682203c3c904ad0296a51818b02aa517c99581d5018a0294524440382aa4caca2f81cf031e02740ea4025804a528c0a98147075505862c1814f02c2100c71280e50066137c9fe44038b0618a40f1821504024ab407240258316441ca518025083e105c083848b1706073a1c1c3ab042a0e0c10043df893a128c2ce43af8b0618a41d7878129b2058c72f882f0b810d4617c896b06a22a1c22a82af130e18d453287d514be510438d872303ee1f1c53787390aea0e421eec7d52882366c38d806507871d1ca2642138b0611e40728e6104260f0692a85df0be24e5a1dfc7d523910ebe31785830f02058c2f885bc87070374072435185f20d441c18a3506eb11b43ee916a86a30dd41a8437d875e490a1a8c49f146a261c92183510fba0eba1bac2f90fa6261c86d895106fa28241dc837486fb0df41e383d114360ef623c87a326b50df63e9837d077318cc53743b7894612840f0863525ed0d76466833706b905362c58195029a41021d9ca572bb628b21d8ce590b96399a1c1c63507050ebe5f785cf0baa439a154c49d09420aa4aa4418d830606340e743ad87560852155c49d094225dc4b789790fa60aaa1c1c7a707050eae083810300650e0e3e98382873706dc9214391893e12842b688ad0c890e3e08394a08707128c25081e125ed0da625184a10c8e0da44698409080e21fa1bec43506d10dee24e84a30942393472492f686eb10bc1eb8369894612841b0840d081e4bda1a8c7d125c90d3620183a686871f4c32343418c4e0892195c071250d0b4622a862f0f8224f402d82d1099e1ac49964329854a260c2ba897c85f30a9454042afa4864534a3a821b25a90a96157941b06520be4a0d85f706560a94a0d85ef06810caea0d85ef06560d064c0941b0bde17dc4a682af093e48443ef91c90b9e172c50b81751ee90caea0d85f70bc21274251859d118220c44a882af05f2360c4ec832b27ce274a195c063055d0ca6a7585cf24210bde2a382f70b390a8623282a0864b1f9432b43218a62017218bd2d71b010abe1578a3486274b549cb9596861b036c01984c50b750c2626585b8855f0abca0d43058bb21b7c1c942fd802e4cca157c2af05f3059c4b542af8bde17dc2f082ae85eb10cc1eb82f1a56e375a150c0ff05410b6e07282b9898252ca15bc19d0f464952157ca7712a2127425181392c5a4fda156c34f07ca37fa13ac4bb04ea1db471e95e90e1658748e542ab919a1c44154c925114e152a153c76d0f661c2c71e42a582722542151c6230ca90a8624f84a10c6e15bc106429fa202017214ec1e109461284306883d04150a6e41a882927ed0a5e21a89ba852b02dc0ea4293816e0762148c0b913390a3e36f8d52851b0e846b5428b84761be415f42838ef60172140c8cf112909fe5858afe84fb375c9cf946484ef1284251887a84eb189493792c70266249c9cd92a884b71794a1987f3124e1814454896684b31144076913e84af10d472d931c812f025c1e683d11981025e56783c915c101ee03d80968497051c0e7424999be35343b88d50846347f40f8422f9b061794847422988ee4522113c76b0b0a183c30a855f26fd007600e9294844b00744d24223803a283200fc01d003d086e00e9170842300742d940a5803a02920fcc01d069907de00e92be82e300740b841f5803a47d20e7c01d1149071e00e83508387007483241c1803a40aa0dfc01d2051066600e8198836f007418241b1803a39720d0c01d1ff104ae00e930a825300746c44127803a3d32080c01d0e89039600e8f1e81b7007477e40bf803a3a7a044c01d1c5501d600e8dea80e300746f24069803a3782033c01d11a1019600e8d8680c70074465405d803a1a3a019c01d006500be038926c80570174969401d811200740338279005e1a0c3ab82230cf61bf427187551f1600ac7dd8fc11f86147428b8fb700f23ee2017c02f00ca01d2017c9390d0619ec11280670446129413c86fd09c600743aa875713da02fc0178063206e41f483c907f0a3a145c83a806900f3159403c402f805e253c033822704460f6c78e8a33140e4434213402f80ce00bc00e87d101b6049ca4740db946608940338223005e129400e8427088a1d5c17e40bf803a1f44033833505f100be032802f00eb00743e88074816740f482d8281212d019600e848d1489) (q (ReplayFast.packedGroup 6 0x1e05282f90c6a128425181df0c1a20f42f080010b7e001c20084330872110414e8a3b141e05cc85b8a21238e255c1f7858324aa076414785d8800f178405281df0942128c17c863510fa249c00082a1000e1c2c52c800f14ce160c951400f814a077c25084a305f218d443e892705421c2c52c827711aa00040074007814a0be431a84a10946077c306883103e203442f095c1054209dc46a887d124e00048d0800714b2299c007c46714e5001e05282f90c6a128425181df0c1a20c40f882a104ee2354324854114bd000e15080a503be128425182f90c6a21f449392c704ee2354324860d106207c42a0912d111619bc33680070cca1974334845f090a0044259400185f20a8404283b71bd2000c04280a505f20a841db8627044a102431a864711aa20a48968133081e526424e849f1bbe378c2e58001001e0da451a40858006160c31385e10faa004ca60800d0f7a1ddc04287c7289a04aa042c17103f2175a009c5830c4e1ee43df877d001b105c20e8223297a1f32001c0a5010a00340018433084d0036042845f084d000e0428395084e1eac17c863505420294336849d001a001c332865d093e004c8818a3f053a36dc41a91151bbe378c2ea88291106000c0f8912d096606d43c9890f122a463448388072752111c6e68df30d6e4dc48f584e30126355a009c085072a109c2f082f90c6a02940ef849d0946127c250817300260aac1e3849b03ae076c099912d104e21fc6ef828f1bc50aae2f082f90c6a0a8405281df0946127c25084851106221443f88291bc644b436f81330552075404e80b72305004e0428395084e0be431a82a1014a077c25184a10006004c2428883110a21fc414847f2259004e3368013001a19940d7839d05561e4a23fc49d1bbe000c0b98085072a109c15080a50266003c6ec95cf01a21784a4e82f9055207540548973016e508c264860f0abd109e3ec8a34872b0be431a82a1014a0a9424e849f076e191ca4c88d5105244b46f48ddf1bc6172c28685c50c0637dc0078dd9093e378c009800d034625cc6ab839502fa0e848be8dd0872b127c6f1866d0cca207c91f891310061e5c0488395074209e49468dd0801f0034332839d2542208400743b388e64f62042c2f9054202146fc83b6810b0a8424f8fff054212747f782f90c6a02940ef84270942128c306883d0766144423f8401010a083224dc2a905f111fe05282f90c6a128425181df084e183441881f101a244b41d9851109c620f408b82f90c6a0a84009800d000e03ec10682091d3a118c0d48d7f01250ece05282f90c6a128425181df084e1834418888b107a21f4150866d001a126c23f843d1b7e44b41d995d308be121488184b3036a0b5c20a835f02490ece17c84b50bc60eca25aca252bb628f2259c2a12b39126e2298735098e563c35a87ba88ff0be44e185e31369109e1508df8852717fc149436b9b1e261a008c36b12da004215cc7d123650a8615087d105721d0c8d942b98fa20ae4150839188da088a15cc2f90722190433a867305421f44052849d0942109c22481c114ee0ae4af2870b0e621cbc4e6847f14bd0ae6052876d00ea282415c940d2a19109e17c83910c8218f415087d1014a077c251849f09422a1c53787a7118e1fdc2b6873923650e4605282f903be128c250849b072229bc3198a870f4e1a021c8c6750ce60a843e884490722070403a8a77084e282224dca6f05f215d42bb8a5f0e4a1f44524848d8dee1d821c8c7232bc90a8651a848d05f21f443e98a8714de0e44320849b0e8e1d2c3a189ef0542261c11187230962441c15444b18c4e01943dc449b8fa212343e6439185f21f442468a6f0c66126c1c887390f99126e17c87d1091a29bc3e98a87014a128c2ba8a5f14ca27fc20d844f0eda4c6c504859f14ee01943a387cc891b0be420b8a350fa62a1c532847908ee297c4c389ef091a15d4537448d854229ba1efc13907bd11fe455854488b315dc32244478cda19741b58772884f0294a868141105622fc1ef4317814a077c25184a1062d10362c491d882571f344f384170256186c38187be87831d0c38443519cc2160c1e0821485b71e8c83842b9814a127425181410b41029615280a515010aae410817c84071144076820282c3399401640a592d602940b08a8705560d440b0914d28ea0aa453b85e31492137c12542ab893e1274a3b82d11fbd03ce07180f3006508d60e7914c82c302940b0419b8c52066c0728071057105861ee8a86814b0d4405282a90556254431485e10bd2292451a82350b06261c92192d502c2389416d42ab855218a43d381e30bc2128c2509155259625442f48a490b06058430d89870192078431a807110f6137c41a93fd238e067c50d42a992a2179453b42358fa61e9c25184a103c218d422f887f053a220c0d7829682871f4c21a93e10679007e23c801e814b0d4405282ab14ee45dc6d1948701a228d43e982a90e222732052c351055614e43d384a3094208d40528143146a282486d8771130e37c431a887d124e36c4a6789cc828716340aa961526fe240451a40a586a216342f182ab0a72068c3d385e1093a128c250876d08fe0d6c226945f014a050c2068ddb084e21fa206c0572425050e1a885e30b1a14e43d5849d0026001c25188bb0b4211640a142358fa608d409981551412) (ReplayFast.packedGroup 6 0x57c0fd453586220ea2290c3110ddd0b3e3198404849b086421085210401016629a82ce80ab093402c805512791cdeac4869d19851cc662c81f086a306743d1835087bf247c1ef472f809e01344d393868e274724024470980a2133a383cfbd1f520a1474943dfa8060f7a146c6cd05190e463a183908b77189426185ba8e033b7c7c181a51ed11bfe0e594688de317a464c46ef8c664fca376c6f900b91bae3df87bb0c4e5292374c5e519f91b9e5548c2b163e360c61246e38d4e545236cd1cf05791b3e4d391368d93014402685ba8d8b162436246c79506158a045c4df04c6022a362c79d13e11b0e53c85bc807700ec4204287a01e3ea41438fbc8d833cfc73c8e8b036a3a4a35fc835222a20a448f88d32be10a267e78e9105123e9a0f3c1e7230d1ad67b28ed7034a3e02359c5f327f91a8e6d6956a8d430f040fb805d0e8e1f1a34ec43b08722d92343c5e30d0d1a5e28584ff1d7d1a5629680ff13711a4e07f85b28d1f259c4588d828d1b189c907468bac4e0f041e180748d130574a4f4683a48a4742340c577201919ee164931a8cdf112c520466d8dbe1b4c29345d783ee1f1a2a3c7830a8d021e2c185d7010e4952334c45b08ba3222332c0e52485198e22d845d191919865b485e316f5197e46a88292a1a2f8a32ed4892c46527a32cc45b13f1194e5e48bad2a1a2c0a31ec8a90b4112f625e8bea8c77176c2eb818f22610c1618292d48c2f189c00740f5898a03d42ae430583160c1491d460d8b82173c92145fb8df21d6a2f6d52d1a61167e3ea859e8bd7235446e888b084d17662ec85eb09d2432a2f5cff50a063a3a2eccfdf1fca13dc74645d1879253d22e1c3f11c6517061fc819f1fa116de18082ff00b236622d9c6352add16be0cf83f91f9d033638380cd0a6d167e8e4859f033f067c04b8cec8b532b242f28cac8b434424324459b883e55920cfc0970b35065e0cf81970065167e8e483f91fb9167668c91c5192d166e56c83d7196d166669f8ccf15d2096c69c4597991a32cc8548ac88b170f4467d45879a0a0f4457c45858e0a15322b7ccc11a4e1dc468f456d88f21c7c39381f7044615963a98e608aaf155c6fe45638c1e176a2b0c5752ae1155ea0b92388aa71bec8ad4303884a0c0a2a6c34f0789096e09d825a8a97178c32545478986536a290c611019d145e2c4876a8a2700a42c593ba8a2300640b6893c8a1f10bc54444b3831e12ca286c72b227d13ce21d940889c7350c2f28aec89b334c42578d4e89af3454688943319751356550802d1769134e2fc92e284e350541388a02897b2f8c25bc771176912d62bc91b68967061401944a389be148a250c185028e075a24fc77115e512761e68eb0869b008c00b816c863b11740ba834d040e20e488a879110ba220c18e87c68937178c25786450ac21532118c433046105f62298a64802b05f491f80148023161c008447f8e8e049a223c3f32a3d109e21a950f1375104e0aa909e881f10e40f844098fba51ea202c64922b22332200c5ff04e90f7e41495c6877309243c48fc4863b1ce418e434d88be0f440ba8207107220dc88a885d10e2220c1a64131846e4432004c131006500060008008800b000400243b78002246a129c00104a500560008014876300043f343a780021faa03dc07b12f50e762318175027257821cac72d23f50df607b9314863b101418e437b88ba27e21b5c3d11e4d0a9e15387b086d347fc6eb434182ea0e12194c7911c9d0c5e9df8dee85f318bca3342ab906a20dc3f888712a8d0aa612883cf06724152152c71101290a862f28832853b55148e3428fac460e2a13bc61f28ad084e3ee92e483f354bc46a4171919a4564233414f88be0cdcad591c482570f1c51840a5848a4ef40304085904e24744b68a588023053ca49400f8faa4fb2001c625038e13149544001800628d404285e10002029417c81df094612845378633002225441548171056e2fbc50d800f110604ac43f417185f202145378011055225443198003146a178405281df094612843c887a31436116c0b883d1001e4ff4441817310da21fc20983a682e3565400040858542029417c81df09461284537863325ee0214095c7a70faa2a1a049c1f70425021605282f90946128415081df25ee000424f83b117dd004686d8000801f029421982a1267d001e41388d3123a36f49a38648800300044c34003800600041b540038002261c0018a870f4e0a8405282f903be29bc319827711aa119c0018a870542029422082f903be128425187a714de18cc43e89270f661c2c003849b0c1a20c46de80d1062e04cc2f092c70eda57048d08943026e58d4500400785f2029425184a10542000c54387a703be0ee497b40038682000c17c800f0c66001c4a3400f8fb2000c15080a505f2077c15284a3093e128497b837b1cce39642868602800f0a8417c8633000e192c46a88bd14da0f7c0524007abb60004003832912f1001e3ec82a1093e0df2001c3410935000600082f90542000c00783b680070be431a82a1014a077c25184a1000e00443d384410c1a21f413b883d1062249c46a92c70f6607bc0018a2d0fba29b4a3d91c513d100460008a86800f0004003800f8f4e2a1a003c001054202940ef84a109460be431a887d124e003c003876d258e2a1a007c2f90c6a00040998317150d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a4ab58d0b1a3218a431a87d1239233b48e3883710e220d445186950f22393c66081631cbe52cc06884ad1191032609587d10192472404b8bcd08ca18d457086930bc217a46858d2719da2d8c8e38175106a578441481b51b7a034408f94d301720ff2064c12b0fa21a2c232809715c20da40f1862f1b36510435783af07821a841ee851323b614dc0648510875f1f448e483af2ad60e140ba8cec86d31f448e486350d2655ac6768b6323a6471c1b48cc08d271f448e484650c6a0e14322817511a64454349468b812e2f322d0c433220a069c4dd44d581da397a095c6e7025618d422f85a109aa192446988dd222a222c10581731592357c22f802d19660a5c1e38c8d0766320a31ed1c919e51356373812b08be18d432488dd11161e3cab880ff09aa18f48e487190ea631bc32488dd111600b43c6860d01da2dd231ec6350c92234c88a8d5f2ae203fc67d45a18dce04ac31a864911a644542d08d5f0c7a1f548e48c8c8c7b04ac31a864911a6445437385a11abe2374445957101fe1e3c3ea868b2392312a2d0cac909ab1b9c095957101fe2bb2095c09717b2025c5d486e7012e1f14550812b173a1f645f5412b88ba04ac3db863d111104ae5f58b8b0b4210d446a88dd123e222caa487b109aa04ac24247d988ba1f623e2c6e7012e1a2c22e8b9d08620cdc88491be8e8b0f043ea87c7289a1e640fb80bf0e891f063198bdc8f730b1c16485368f5333bc4668c488e7b2b6c8e38ce48dcf325c04b82cf0c92234c88a8bcd238a3462345c7d50d16167a349cbb9238a339a167c6330c6a2f1a15bc4650d250a861e889d683db11743c782a082bf17945bd4097856e07b404b87d319660adc22e80970fa61f440f691c917de473457c8d4b0b0e341469f87390e8618cc29681f702be31e41618337254a21820afc66506ba15b417f8b7f0456090c4a28ce2812f025c650809703da0adc0af8d350c6634fc21a845d237e0cdc633422f866e29520afc09703da0adc574835d02be18cc69a415f8cca117432488d511ba247c44587b7005a057c21a9549090a1c2c1e38ccf262e572458b415f8cca33443d48c1e812f1b9c15b81ed012e057c167873d186632ac4668929029a222ca538669045d1cf6319846711a623748b1888b0e7a1ee420287c48f7330e46478431267d0b3e5558ac3059e2b2a0afc6e7056e07b404b87c10f72352c22e8479029a490c96a8f13032a040c0e7832b0fbe192c2f28c6b19a60f5c0af47df91aa237448f888b119a00b462047b98f72053491b47c188ba1f0455a8aef0fb30cdc98247c18c66119c46988dd22c6222c39e878f155e143c0a68aac8dcf0adc0f6835d012d08be0168c7b2152321204bc097045e1f043738c331956572c59f46e78c66119c46988d511ba458c414888b0e7a1b9c6df8c390f8b42a461747c195562a34ae58aca845f562411787b90f7f31bc6a595cb16e91ee622e863308ce46fc46988dd066e458c445873d054312141e88c4e845f1174ac482a10c6646fc19b8aba812f199404b87b919562cfc561822f194a0d4433489f90ee631fa3dccaed16ea15b422e866513f2183444488a90c96138c3b98cd68c1b1edc3064597878e0f7a04bc63308ce234c8b1873d11ba222c04b85968dcf2d148548b36812f18cc23388d322c61cf446e888b11aa20a4332845d012e00b43dc877308ba00b43dc87b70cca1ea437347b999c642a465b47b7867238da3d4c56d262d025e22e863308ce234c8b1873d11ba222c332856d15f22a6456c84350f0e542404b931715511e5e46e888b0f2731bc3c7c45d066e51c23c6c9f9086619248df88d5067220a487180d10c1b0bfc66b8237184107b60f6878d0fa247245f7879f0f321a8405f80130e82138c30642a1952a4e4455a41ed855e18cc0f687850fa22fbc5748b710f3e1e6435080bf00261d0469c82a1199d1e363ea900c8f0b11e43ea83c104461c8c3a2c7410b3d07b615782b70e8a1f445f787990f3e18cc126878515922d0c61b80bf01ae004c0f68cac8f0b473439c8bef0f321e7c31987850d4202fc3a08013254a1bbc45787f71052235c32285e519b6375c5bd478588ba472454c8abb066e1a8405f8d8d0e82067a3a2c63308ce235441482af049a1d145a18dbf186d1d1615b863308ce234c8b1873d1206237444584790faa0f048e682230e721c8c3a086ef033e0fe4244830f20c10e0e59b850f1669093633284790faa0f0412696270d6e088a15bcd191a260adc3a281e506ba349c3c685830c52186c3c287d1239a1d0c289853700320e0a3c2c6330f091e3669386332ad6191446a891f18ae36c40a6856e8f0b101462b42b79a32344c3a282b716c6349c8438c568f0323543b5c8292b250ade5708665049a08ac3b585e12ad60adc5b18ced0ee6025c4a28cc08ed72b84319864511aa20a43b58b631bae33023b5c6650ee61daa332c0e901be19923b9c44b0ada0934180824104860b1c16480928e7b1c6443487390e791dae3a28ae11a3e2d8c32288d51052360c693474588f21f541e091c917de088c3cf8723096255ac3068741889e1dfc3dd45b78e561d821d6c0e5042d0d76921819508f23c4c0e7845103f615b42db424d8ada0bfa0afc43506b905360a6815f01ce03741d580e50429057e0a6815f075a03941d5824c8e7b03ec377415f889a) (ReplayFast.packedGroup 6 0x313c2308b31173a31149a6827c8ae300342b88d690e722bb4334c6352c7115c600680a70cd2156c3b98375088618d43e8846d1ad21f2ca3586e70e721e441e383ed106a20e441b88290fee21c46df8b5702ea0ea4128857116311dce2ad86350fa211b41ba8d690f961ce43c886e7106a20e441487f71b7e2d5c14e857116951b9e31a82050dcd19a600680a70fa219a4a9b8aba8cd30034053947d0cd11b9e8e287728cd3156c31a87d108da1f2ca9b8791189e0a74622463d8bca25220cdd115238a34d2053c6e71942003437380a70336003437380a71a6a1f746b4839117b218f43918d3e814f1b9c650800d014e11aca5382171b4a06541d587dd1ad20e44b1a890309320fec17cc0ab047f08fc37c82ba814f029c21f800d0dce34d43ee8d6907222f648e2945b0c79029e00686e7014e19a45608c9b194630c431987e31afa0be4a398ba1167a32742f289672bc62354643882907c2375c63e4669814e003437386691afa533c6344669801a1b9c05386690fba35a43a383910f0e18f4a9b8b948c7b18f42bb87610dee34a23c3c6770e46049c63446699a6e5014631419b9afa34fa053c6e719420034373819b08d6085c6d281950756029c056811f01d2319a053c669014e533c559466988d619a20cdc00d0dce066c3c38b950fba35a41c8872709191e1e00686e71a6a471441a83750fba35a41c8891f0dee1d84385872714b22caa0cdc787033618f23c3d4cf172918f631a84650b66192407f88d315ce44543ee91c70c791b9e00687870dce15d433282d306ea1efa3c3c6e70f0e0032334c7dd0cd21f2a3c3d4cf0f0b15d4637477397ba2bb43ee91c7239233ea3a0cabb0bca31ca387c6331162119a377c6ef17d51b9e373900c8de31c9c79446ef919a2e72373c7dd00191b76055811e8d432f442f48aa08d3b1b7491046938de22b22347c63308cd1a2eac1929f15c519a6ac290148ccb258400641a7886210d46344031834e00c2053c5e91a51022e053808a8c7f14d468c460f8fa650f21c8c7dd072117ee39385fa8c1b1f54350430388960c0a209c3f108250a0623d82808b6f10bc34e450d88a614322d0c3ed0f110e8e1e483a2882310c420845998866258a288c45f147d0ece22095f28697116c3c3431d83461f82157c3d119ed0a4622e845f1751066e69480978aee34d2006c19b1a6a066c04b800d0aee34a20cdc00d0af2025c2ba8d2a812f0d2c04b82af06920d2c69a82af0696066c04b8bd915d2328422f8633238a445444188d3005a1e3c3db89671a720a4421a81ed19a21354634429188be00b44dd83c7199e319c60e86fb05210abe1a58d35012e0abc3e8834b03362f646508ae9239203fc67b83d1063a0ce419b8c1d18ce1bec2db40c98faa0f04064434b801a025c0cd857506961444289856d076610d46a543b383c6117c29a8d4b19521f6463780ed08a20ecc2c186291cbe186c66b87b927ca05821d9c63508be138c6a194992bc60d84895817319f60f1c1d98cd68adb15d429a856d1a962dd421a962b246226ec41a81af220515b622f86350a6a191ca4c88d511ba20a444585a116e9144e2ba8bdc86d310d41b0434b801a15d40cd8097055e1f4431f864117ba2bb465491c919f60f440ba8d5f23be20d4099882910ae0d2c5ba93fb288224f4637870b23b90d2e21981bb026e36fc2898d42855f1d141e087d50b3e1d1c064c44f019201d430787bb0e4602fc0fb91d885430af48b6852683370abc150809703360d263e98d3e83db10d42198b7283370a8469a82af0542025c0068ae903da053492192d50206066c2cc41ed83da117465041ed96e218cc0ef843313f234fc667868f1a720d441b48cf718ce0f4471095cf0e1e1c3406a80d319421e9c0f6888305860cdc42d887906960d24129921f0ad20c6a157c2af0542025c3c287d1049a47345f78ca116e22ba463387430e8e1e640fb845d066e02fc3a082f5199d1486219836085430a840068575012e14d4290847924864b547898195039e0eac056811e8a6b1f4c6a545218542003404b83dd0aea2dd42ba852108ba32a2290c57513f2352c3df962b0cca15b4442860d1951144e637929b19ad0a861578511001a15d404b87850fa209348e48b75195233ec63786690541144600683dd8aea2bb2199c3331a1e15dc68343338af20cca1d7c1372bc10da63328772825702b407240c9889e01d43de4097801a34642ba8d12801b04ac00680c90fa632cc09587d123920324006809715922ea46508c8d08be05d465483850bca32b4313801307ba4fb43858b431c3a30da064cc97001b04ac04b80c9001a1f4c57c8beb0fa247243e98d3f1a0a161c6a58635238e20dc43888390fee05d407f8695063a1bbc3c88534801b1f441b485830c4e004c1e08723001a1a8433f81c086d30da41d791c908ba14442f284e31a7233f48e280ff0d2a0f440ba8839106e0c743c887f710e214841d445118c6a0e14322817511a6470c67d43af95d20f0457691c50d2a20d43cf879903ee20a405f801328821d045798a992a1a2b3a1b4caa117b244241b495730c4e0f7400993ed161e1c2c04a8b9c86d347245e083d10c8a0da45f183dd23a62c3c4198bb486d3117446a88dd1052222c9fb8b0f27f62e742188e868193025c0958ae10fa22f346898465239203246768175070a)) (q (ReplayFast.packedGroup 6 0x410c401816720860fb4031929728ae10b430e85a102d6201c4008acf03be127c7a38141156e2b1456a82c308c20baa403ca8b151a2a3c5488a9b244e0b0c23083470f4e37c48f48db0900749f49ed480180c62be2036caf7290201b457447fda062220c1b647f78e4e1d821b6c45d06720db2036c06d15c1150e8c785431fc11f9e22091328aa71f6c23992350f9a06843cd87a10e861d84371805c85030f3c56c406d95ee1ff403682810aa51cfe3ed88008503443ca058af905020344406436d879e1202140cac915520ce43ed910f153210d422f899b0502112c378836d079e2b6491a8473069e1cfa1b6cac915520ce422f8481100e220a140c43505020ffc56784810fce3c1483c8885261e1504414891f206e55041b6910480db01b42a9c7db10022a82036c1e10aa610d43d387db221e2b2454c8aed238a14b431b88351052247c43d910500da2054571406daa3601b438593d715e5154e3ed940b1006502c8878a9b15961fdc102940b15962bbc29691c50c6e20d4414855315ca20562b991bb0d2a1ce42fd880f8eba1c7c0fb4553a816443c54d80b900da046457a950d15a244dc2a982c7162920365648a9921c6209c403d115100b4714576480390022a8a3fbc0d10fee438a3fecaf729021ff23ffd58f23561d823fecaf70ffe1f6c3fe880197de490c2e7941a8ffb2ba40b38ac910022ac43fe8a9c90032aec388809515311ffe57b922515f11ff65498dbf104e44548e28adc8fef209c88a91c515dd1fd622e83c9068e292c3d441f381ae07cc6c643c58f460f123f9c1b10f9d1fbe85f90ed0a023b623f5d183072655e23f4cecd216a50aa3f3d07520f214fc78243b782420eda3efc33708ba4be21a4c3491a2508463398210878b11cc3e78e3907891f163e28b4902762dba3e2c1370272332a108c74704211efe3c78c6680a7014c77047b7a22e1ea6218845d1d0d1d2635487608657118c64641998aea2092094c38f10d2040c094832b00e2106407381cf0332503a3a2c2511f111cfe95581b08e7b11dc89782c508960c9ca098105003a01a4a789058856f15d415b4585846e112c72182c708e60d3c0f292ab048609040d881991cc2161410a46ef8fba5492131c0ed07c608dc89b89a7058e06fc04f8263285116be212841b07190abe085947f26d106be2ba8b3e809b013408f400d801a16ba016c883010a51c2006c00d075200349e8873d005a06bc3db82af001a1f1463384310ddd1cf601681af0f6e0abc00690710f321e7c12c81a70ddf2f6467b86350683117c1b541af868200b46894031886618d422f81af0c8e0d840189498855f00341d4800d27a200342b88341001a00b416d82af17b218d43778646855f00b45ec88dd1116234c88a8341005a18d439e81ed055e26ea377cb71035e344a2d7c02d15d115b631394c1002500b601693d100190f7605c811e805b00b41ee8aa088cf46b4a0c832e87bb0034a3d87d50fa218d4016856d07ba119c55d456d801a41c43cf87990e960b6c2048477058a049c8d2813107f216ba233c40515f109863a48260805b00341d4802d08ce144e28987c10c91119e016856d001a235448f907128f61e643cf87d504b21bba17cc3d1178109ae08281090065054612f832e805b0d04006802d0e961d12016c7a908be18d42b68341001a0b6c01684671a961cfc67d402d8e96117c31a88d311aa237488a891f1116471c881820d005a05cc07d942f065e32dc0a88cfb0aea0be44668d0482a3397c0a881cf04be09ac1fe8f99271d1ea631a856d06820034a3d907105b61f543cc879f0f7e234c46a9115123e471c3d48259824e09623dfc6350f7d1f16076850c8f7f119c68c41b5964e23345ac41af886606d491889bb104e06bc901473f886a0daa0dad105086648c40da89ba8adb00341d4800d0e7e15b4a3d87d50fce23544148b9d1b7e2c3a2b6c00d0ada15c63ea947a8adb1cfc3db83410ae215b239fc7bf0f6e0d042d7c00d058a0b4c18384770e9641c4193832d0f3e459413c87c5033e3ed47eb833f10c623e439f85750b5d15b631a84670c9215b468c47bf801a0ea400687b706820ff41fc83c70f8a1efca3d87d50fbe1f9e34787e196122f7cae58b968fbf235446e882911162e4cac49509160236fc5c847bf8c6a51ec3ea87bf0ae2119a3e2c2c51c6204c43dec71f03ee41c22b8c63511a615c488a8b631abe2d5a3dbc2db00191e362188afa8f0f012c05e4773912a0f649154665971608b45ce463d8c6a18f22b8c8d311aa445441491c71b7e313a17cc74105f1124e46a88291b7e2e72003c441000d0ebe0ba8463075d0ea63e8947a86831024006431791522204a23427d84a208b481a40a7919a1c4406b8316801b09f46508665001a029c13e87d106ea54dc6598ca91686421c61b427d8cca09f217cc341189d09f62b880a70fa2003423683750ab61f2c17c8ae90f222dc469a8cf717b24714230817504fa20dc66788710886124c1e383ed0752094460e42eb887e1c443d38dbf01ae209c41692ed10f2216417546e7866a552a2b8c0a70fa200342b8855b0dce0be455046e7801a029c2b8855b0fa21b9c1ba82f917d61c445ee8e1d161d0be66b4839108da240c10b8da5092e12640ca927d05f20eaa15dc0ab05751b9e2b8800d014e51f423687d10f961e441ba855b2a6e) (q (ReplayFast.packedGroup 6 0x110c34985a90c4a089432e8cb2888700348ab8b43175218d422195e30c8e576c64688d51b0a32ca404c3b11011224642a8891001a325c0f98ac91126113407792fb0c5a52b42d48ba90c6a117c659834306d2526c46a83db01f6247c5fe81192a92027c38592c1037d224e5d48031168522463e8800d1102223e64b87d31965220622791b085df189425d8583291213742a3877b053f022414f42ed85de0bb42ae487f8cfe541a42ad0db10a921663ea91d290ab003423c8f13248606540e392d502060eb442c879f0f32022442a487d82ca4bba43bcd1f1a4e360c5b1487396ba15dc5ad401f81de4334026801e8c571f543154093898a130c049486faac22c4a315cbef0c5627fc03687290ece1e2c974876090d30cdc8de486781e21cb4ad982fa90a720a448f8852845f562422e8b7316ee2ccc2ba822e90c301a408f485997de39843a98855a99a047a382d24325aa040c0db80a9030211e478983bd838e047a0cec47910d21c641de87a3033a15341f187048b570cdc91e448b81e2112c39685aa846310cc118921b0a8246fa0acc48b02b2215242bd48d29612156245818b01520752429c96d2a91213e39580d109621eea425c7d319c5094e63985e318bd048e0918252908f1f4c5bf430bab1246f2155c1e102ea0aac103830f061621ba421c0f10e5a4a4241ec7a10f3620960448320841f1194107481f81de523216ec7a7005a44ec16e95ce861b189418643b58fba0ed23e4c2d90fe11ee63ee874b26aa11dc24c92970836504c939832c8efb02a40e580088eef20f481b86e526124ed47d54759a07e4edc98493b52132554c9ee471b8306549a190c55d2342130c19046d38d2e1b4a22bc45708551a5e38d86970fdd1c6e27c85050a0e3b0a369cec11dad1ade02d84ca8c2f006400b8d7a815b00645c240a1815a0284019460d81d2398a2b6c165003d004e06480128313108416482228027004ca028d230312337a22ac7b90c3506260c48617002506262b6845503460fe41eb801327f606222b6c56d002506260d1816b03123cdcaad8b4c8b8302742fc84a28b570bfc180824108420b1c0db821684cb0174538826488ab115400994cf1a4512c617f83010d6e108490b44558026114c53284548917528c99583aa88ab11ec3ea947b0c1a34ea0f9c44f14c9004e0648012817f074c05a94ca802731dc4b08d23002607cc05f806d8e521f541e08a650962105c3a3806d0f9102fe0d180be86ab189c22a42e9820a52ba108c3550296503a0f9c96119be084417481f31a4610dca908b7d0da653fc44287a883e7337c0f982118ae232ba05fc0bf1a7507ce18382e90026068c3ea83c108e6084489181f30e5227fc532806701c20bcc69183070916207c051928280cf157403387ca89171ea45be8883110a445441488252a1a47145f042e986ea004c0f582e9091632bc2d580128917122c00945aba8ee068c18381f39a7616ac691401392c231dc66f8d23002617041df8af71a024b3c0f944558e5220ba0f9c3d716fa0bc419b8cae802717041df920107f248a42b88012831305ac5bc8f3680270efc2e0951d24020fe46ec8af72316115409b81891e6e1ca40b587d5002506260f981890fea327a0f9cc8b19ea0b0c19b81f28b8331dc1df80550b82337c90083f91086348a2e0c571077e0fe42e087d51b3651043be87770e36017437a8759280e24ac3af45c180aa0efc1fc87d51b365294a2186fb2696180c2e040658faa0f041088064908b0cec19b8bfa9087587c61348418aba364477a482f838e20ba08ad22f2612045241fc0b70bfe077241ed07b276e40da178c45b08620bc2419c0b7022d20be2ae855f098a14cc019482b9052574a00ac1350029209666a950d1a81207e23d881b903e337a0c4c1df086204dc0c447b791061824abe475987f2015415f445596822d546ec87f480ab1154317944500a91c8e05182c70291183605f85ab0e561f541e0962719be01d43a3806d0f8d15b639587d5078215b4b1345ab817e16ac3ea881b2c4e1db49f686271a0250dc6a645ab817e018c40d87d522462f9c9f6862706b632bc3699105104e44548e28d468adb48d43a481b0817f15c405f448b8c5e1154245914d0496027423ac10902390f0e1168c0a817f02fc03142e996fa51e466f40bf995e02fc63b40c787821f541e140bf817e449c0638b7d066e032417443c38ada183411181f70eee16aa174d5211b19031e19b8431224e1f54a3c9441229a1c2c068952105d2215c4e340bf8faa11cc0638c77195e448c1e1406587821f5425880650e461d6405f43c397ce2df440c8d4686df1edc8e240c98faa0f0c06440c783c64534a1f947908aa51046cd80c723460b56391878a855f17cc0ea4187858a061a0c4c0d72ba620ac43587f907920d1c1b782d51b19061e9b4818908ea042c0c08187055e01a4a304821813a00ca40fd555184d0bae12882ea90374fec5be469d88e6467c9a9869d0f9d2066a7291c4829305240ac8032873f44541cf481782e64e722b6c5f30b0615b240ac3eb17e9203604e81d8851f090c1479462900f07dc20646cf846e0fc436748038be64942400c14900651d660d892ea8da7337c0a08d4c843f087c110887887db047cae880c5022101b6369875880c701b4a67806285d712bc7d2406380da2bdca408ae90ab6) (ReplayFast.packedGroup 6 0x1c440bf8d1e85d7348468682eb18250ede0648348872f00ac1a58d1301160adc68c438796ba572c628417f82fe342a1a5c8550696032414f434b90aa022c015831f069611741c38397068a2c3c289839f889610d446a88dd1cae0f7a1cbc02b10aa2f621c3c00d02aa0d2c21a845d2656100ca2f85e1039e02740c781d3078e44241b0434b81922faa18fc8551799089ea3c800c810b110435f402b8056022c04282270fa222041a5831f0fa656244238c790c7e0cdc16187d1110247243e98d0508ca03fc8e0839f0e72209c44187cd0f8e513488290e30f52107c20b8799011204cc06883c70642485218fc7d1110218fc232863501fe471441a8839222a20a448f885d11a60c7a1a5c44b27d203c43788188863f1f4444091c919da2d8c62b8c592ba644b4068813306320c7c2c18625293e349c6088d0b0aee19142f085e90b7a2b843b6932b07e202d43da81d90e16063c417431f8fa221dc5708c1107e202d408c831f0df655b422c8d0a863f1b643af431985860cd4a274227889a1f444408227239236b431f91c5222a220c18c87d318f20cdc3d491c1078e161c39c81550f9a166c3e343198c5a33b462b8319225255aa18cd1c5222a234c41c885d107603fc161844d0fa22204232863503c219142bb92ff25f604cc69387a7087e10546858ae102ea47541e9839718220c7c37d9450861718d4232836929360d8407f843118e1048e0ae85f313c9021642a808b00560214064812326560c64185844b0e5a4fa4078867b0c1a1bc46cc81f7031e134c92b88668617068c232830b0bc207bc2c1862502ba1a242de876d0696352ca1e833718dd0d2e07f91c52ae220d488a8577123e220c98e878f18c107beac484650c6a07bc10691c522062dd43c98885076e20a453583851a8907beac48635106a4454414891f1106234c3c78c79067a2cc40f78c728617119431a830b29360cdc07f8c6e86334bfc091c0c909360c642c186251b5a048c2f0834b238a2dd463780310f1e2bbc3f388848697178441a911511061e3c59880310fce2af218cc1230e82053c27141238c6a526c32380ff0f2d0216015808b019202146d681230e5a03c433d83030de207dc3e7874706421dec40341238c4a160c09185f30d12349c68c846501fe47142d988350fce21ca091c5830246178468c91c5106a349c3f38b628247119431a94d50c8e526407f88d311aa05cc56e8b5d1a36314442d8829123e578c52c82c319ce25b41a5408581921194042844b0e5a4fa4078867b0c1a1bc443381f702464cac2698d98824755ac4ea408588ca18d468c80ff238a535441a8839222a55ac414891f10ba234c15692ff16c6316489681f11a4e4b1c0f78ce918a6247c9638a590d361e9c01f846503c20b0c06980850fe21c3418c8765024500ae42a802b0fa2220414f43038842105c9f4429f979a1f4c5f5402b8116215401540f581e20a4c433402b8606160c5e680c901ea05742f9868925461db46aa802b08ba56245ee85970c66183c8df857717a503d63128583179a36b407a85e10d42151ca4484bb0ef6137414f40f5870e1cb4078931701ea47ec209c11f023601dc05e4387973a0cdc22e910908250c0e181932b070e03245e685a908961cb49f482fb01e21bc4433932f058e0b248cc81f709a516a65ce833722122facab38be307662c3a2cbc33717390c0e0648bcd0606126e22593e901e2126a1c3d2ff179a03241138303aae611745ce910917d610fc4344227889a4bec07781e30cf61cb49f482fb265e1bc418181f708420e1c113902d0e8e1f3a24dc2c70887046c9f7811e882746f491e878c87c339048814125824a21e21e2c91d124e44543fc820b102e36021dbc3b31a950d2e1a783c4868b2e74587939117b10a863c78b9c8117022c6414293816e047a05fc34f089a0554a2f818d017d001622f863511a6235488a88292206083488290e3027e04d4002417f8af2126a045c17f2492022a112c5f92185022e11287ab111e21545d48c9702fe08940458c37054232b41db8b43068a178421a89eb0c6a068c1498c99005632840038579222a55c432488dd10620e14881402b8b064cac0ae844b27d20bec396862522de4a8c1638241046e20bc01584b310190a4e0ae843508be18d434480b7194227dc00383c7222a420c14942a1876e2d0c1a286350bc60ecc64c85c317fa0d2c1568c8c811705fc11283b716860d142f0843508be27ac31a81a3005a572c88a8ca1220608340458cad070a09d44148c9911aa19242bb8ca8811718d422f83b7168600b488a820d01f6440c0b995cb19420d142f084350bc60ecc1f08c99090e0384075932b016e0a8419d803301162ff21dbc3450bc2100a1a2c43508be18d40f087a7245a191c1b488d5115220a448f833d2a921db41a28b43076e25b461b4345878e11340aa8de7284e0d146468415079e0b645fe8413186d0f862f1883319310ede225845f0c6a191c290859711a90e1603583b722590a86a388e6906760f1c5fe86fb054108960648cb2802b10f4ae980d3225a00fc00a417f99062154448822515921f441f08443001a576c5d48635168632cc6548c8d088205d475584632bc220d409981391052247c6568dbd01a205fc3498c990aee0e120bfc4bb23f605fc9344443a2ae0032112c85511222b2400691571686)))) (q (q (ReplayFast.packedGroup 6 0x2409293d107022f8c3a595cb087a2f64884864707662354414891f2ba61ecc068870b05c61d342ae875b090e41c4355845b03622f0212fc00927a22faa004c12502a200245bf945d16c618d432388d5123e10fc3d987a711a644540f0845f245a526c1b4910306760b6407d8173163e21e41c3839916ad002609281510012517421e86350c8e2354414891f0f6625b491695d301a236fc31a864711aa247c3d981b58e161d2c689874d0eb6157483886ab03ed002609283950c6a191c46a88292b7e04cc469911508be526c290910301f60f1c0b984770e960edc19382e9065e109420d85af134e06d412f92150ed208f400443b782a20f941a7949929aa05cc07d9335064e106cab2439582a20afea2e8d26824b4f440928b0f024a4f445f5812527a22f8cae581510bc617845ec8bd1016e0afa092c1250c6a17840a88661016e2dd45bf817116e20afe15690710f3219b40448221a0e251ec3a58394824b10f40a8812528ba1d2c23b8d2705d2353c22f85e10bc634c499582ad016e34144fb83c7079e30ac37d85270a520afc26f9198824b0494ae587a706b6054421e863503c2068c1db845f005a4454105820d02e603ec19382c110f208841c28829110a51c4242833b0732309440a8cfc876f51743a58d11076e55b2092d5cb06b605440d1844f002b18d41d980850f4e10f40f0845f005a440ca388485041a01ac09280fb124e0c9c3fc82c110f208841cc8014889f0544a2e874b2ada344c1dbc2ad28f641c43cc879f01120e5672a875b0dee0e52092c7a7087a4b1c52c876f05b204921c6d3d117390e060a8945d17990dfe3b691f686d7015ca0b434ba51a49e436b852686174a341db9278852f469419686e120e106d6a4881b507190a1ead786fc836b55dc00b927880c30dfc0304165836a2d4a0a8c15106b61cf40154151801a05940a885e106b600ac2c185470e9646b43cc879f03ee248498d416582a20d6c015868b0e9646b43cc879f01121d343ad86f703ed05460a881650fa22204a3e826795c21f4c57c42558e9618948d687990f3e02243a681f70f06130c8b4416582a207cc185835b0056102416d8aa103c218d40b286472932235446e891f11162b8457c8abb15b21e9c21a8027052e55241cc87c8838f0a1c7de415182a21f440dfc35b28f600aa0cdc35b28b200aa0a8c30b038e36b40df815106b600ac0cd87410c6a117c218836b05b61ba20e3c1bf02a256a4185835b0056066c31a803108be0dac22c41bf82a251f4351947d02a217942f48b631a3e342c42c865d1a4d05461ad802b038e18d4227803108be09541b495e3293652641e383db01f605cc22c92fd297e06fca0f8c0d0e96054212ac1c7089e00c41ad802b09364bf4018849b089a578ca4d80fb297e06fc31a845f293205cca4d80fb06960d3c13383c707020d8412a843118f1126e0f98b7e88b30b6c5ab434b86963412227c1c728fa0d6c01595e305b633b21efc42d14ca5622134c2690a99071e0e3947d06160d6c0158bcd2212191c46e888b21520bae16d8bc0859718cc16d8bba838f0c2c0e38beb089a29920e3c30b038e21645f541c7861607cc1758bdf105218cc8f2416588be118c56940cf8596041429980e1019d017e0e38033098a0594055805e876f1b842ee42879f520a1c383827b1b2a3e521cfc1c70ab90e5623b87c30f320e521cbcecd0fd242d453e8ece872b24848d2438787c62fd2049c58303ca189430d853101250d2e227872904aa1dfc3bc81010e420cbc3ad86d700e90c2e1ad93d1005507ee0df81fa85df201455042eb96222f944ec8b9e850703c41ca4231823a046c04e81c682ab4cac0aa945f01ba039c0e784b3013a074a117c7250ec1089e2f094d4844b178c5f141ef815220820f6c5f9044a02dc149811d034f086c0ed402ba8fa00aa0cdc00d0bc255cc17786a082ff445c1b64049870e346a015c02b001a022c1a5804902fe1f443e983b70336032442382ad086634141758c790c7e03fc2ba86690d2a1ce43c8879f0f321f343fe8127084204c4615419b876e1f4c0068d7728f231e419b8d550806517c2fc938309b23eda0bfc34b0092022c015800d033605fc06481a7056e119431a8d4b16ea08c41cf83390c9230842bc85c31a55069e15b8c6f0fbe4e44117417f801a35dc113800d02aa4cac201945f0bc2073c0bf830a83370d2c024808b0056069c06481ef072e003423281ed033605744418487090a0ce41e38c1d046e19bc05a899d05164c6438f86f505050e5e00681ef0b1a022c232863503460e5c88a820d220647140f68d3716da2944631838522721e3a1cbc8830f7d07be045800d055a07bc1cb83df1a72178c69443df83da119405b85c316e2307467b83cf13ed0e5e22581ed08ca18d4a6a864706c203fc46a83c71a6e0f7c5b641ef801a022c0d181ee834f00346bb800d02aa119431a932b044e069c201945f0bc2073c1b0817f813a063c1e381d280930d2c015800d01160e5c3e883b7009235543468b6302fe20d44148dbf0936315a0bfc68d02fd01261db87d100921164064849b8c7e15d433486950e721e7c3cc81270eb911661db80c916c6315c175cdbf104e44540bfd1c50c7d01261db87d10c6a003499581551aee100ca3c945f0bf2315c06881cf27060ab404e818f19da074c1f8804905d6) (ReplayFast.packedGroup 6 0xe1219ecc4704ea30f218dc0b70976527c29184df01b50a8605a9308843b1e3c5d441d98bfe5442004c8551739001600280091a3d005623280ff0aee16ca004c005063e00540044135a38a1a3c6484015800e0054660950d0243209c88a859c802b3304a9685711a4d00265b18005800a0484150800905c631cca86952d105222142878c4f077e31e2004c2a1002a04d40ec8009195907663a5857103b21c6467e41d988be07846a7813f88660d1c19e413588be54340a0952d1052293444283370a1e04d464683bf196504d62b880fd85b6341200ac2a1000e03f400a8ccb2b964e441d88cdc802b001c00a808b029e4e4466440158346001c00a40fd8542001c66d853908be18d400381d90bc6126c3c783370586053c4418937149a15ec88a885b026a04fc45b88b52206083447c806b01fa0e9c10e866b0cce1cec18d449b800e068c00a808a889f02dc5ff4015802a15c467141d98866117c31a923d0a425264323830506760f1c0b988d5011620a448f912d12da04cc3d981d9016a15c460343958d1e2dd2150cb3116f62dd415f82a1106a445448f888328661e3c25542a1857e47145a1857116fe1dc4203845884ff20a446a851317b109763478b08824321541e28b0f17c65434a968829110a126c1508ba8800b215400385e1072a00140908bcd0c6a191c46a882902cb0594629950d187505966df95bf1a22050465d412196c600161ca85e104fe18d422f86472932234c46a88dd02e64454414891f11160014217850f06c20f540b2950d084e048463983051b7e3272090c74b0ae20cbc63a812104ba33fa0b2c16516861e3c8e28b2c82cb15c40b28815163d00162f086350c8e237444588d5123e526c22f88550346001c227923d098a2e6400383070ae2001462344c58866191c46a891f10520c146df896d01161ecc2b88cd0889f001c5a48b25119a1e3c5a883b18ae2022a13fc3950bc221541d8827f089e191c3198bdb10aa54b424d83451745126ea3d87d517d5113e46a849b105219e213fc39510aa17840038b0704fe192c2bc844e84ff2bec46a80af123e2bf42b8827e8763001c5c78baf15fe4e44ae5808b0ae22eda1cac5e110aa001c1d882cf0c8e234c46a91151052247c32984c5072a2d7c5ae9433238a2d9459c87290faa1d2c3ae44c5968e30ec23ac9ad2ba50f3e0038cc0876317841e784750c6a0ec426988d311aa131488a891f165e2cb48e294330955134e31a85e10c8d131646a88dd123e222c3c784ab28662dea255cb430ae22dfa23ac475079d126e46a88dd1052222ca86850f094e1e3c5de8b8909562e9223ac8550bc20ecc32f87c10c8d113e2fc8b04879f17841e28635076217841e28007164a0f7c916833b10dd0f1642a83b7800e2ed21d9c855161d0ec632388d510520e321cac9ad081d0e364d690e2870f15945f743858c4a186c299830c814f33dc5ab8c4f19f6029c682437f80ae047a182c45d0b55062ea5181070206036c0c585f3052a0c1219ec3c905b90c162c1830485c7001c62242d987922d5a15fc007169d06be0d78b3c855b2d0c19b8b30828b15e42bb8bd4824714dc90c40af91aa2374414888b0f1e2f1202fc2b718dd001e1ad80070055009e92481508013053c6a14007800e054400493d11aaa2c3c01382ad000e0544004815d27a22facae5825517b1009e1c6800782a200246aa815d0246117c003814500be0f9405782bf163e0cec013943d0bc20dfa15fc151206635545bf405f80be0ab40a28007024605440048d5502ba17cc2c18b7f16ae2c7c1e7833b04ae4cec3b692a316e1017e1568123028a001c00481511aaa17cc99582bf02e6063c8818835123e2dfc4668b71019e017a0a2c00702a200246aa8b308243235446e8829111636fca38833b183d0356414948521c5001e091843306b605440048d550b1a068c2f9932b0d1a001c16c833d08be18d40d182e31106221488a88292206083488290e31b7e03ec035812101a2035406981450232204c054809d076200cc0678a6285c751c419d8c2a85b30544346932b0be6117c05a82bf02e6063c8818835222a20a401690e31b7e034408c810500be34fa003c35b02a2002434685830be6048c219845f1aaa18d42c681a3000e440c1068173057e0b64171838085b30544004868d18f10afe05a94c8800f20d488a8c790fce001c3128c6682470544004812302a200246aa945d16c60d6c0a8945d0c6a00240ae858d034617cc2c1868d18b2315c15f95cb070a0b643d8876d2546344a16cc91d124e44543fc82d8857f054434682be843f20a410f438588c60954672433d85c60cf21c0c9c907090cf622f8635005a087c90142e382a205744148831110a24a4ad0833d078e0dfa16cc20b043f44543d381e1041a087c1c240af87e20d3c12e91e7278a02bc01981051c750ab642c800982a20024a2f932b080605540e781d108e902fe1f280be801315c400441258aee350a004c009071a04940048b3106b60544a2e83070346315c00285e102a2517462b845f08821d2c23b863504a602dc4fb83c7078a1ecc385875b055a5004110425f888220a448f936b2259001622f84410f4e18d40f086472936526446a8829123e530c89681f1070a1ec43d98005027e030434d859300024eb4478852f0a5a1c52092cc7900134f440048b0f04be)) (q (ReplayFast.packedGroup 6 0x181c30282f68177228c45e860a815f000c00080a7000e2154001806717b2117c6678d39015e34fc3078407066e33dc16d8ca0815f1dc469f40a782ae17cc6fe928700ae03742ab84b30529019e00380010c5e000c0f1943f229a03741e087d50a6e51046cd91db05a9019622f88cd00ca249c2f088a9068501964668711123a388488a83c707c1012666b94331a8500fe39c95f4800b0f2c1b840038002278c20d90cd028e07f40778d650c5a2154001826b0526047c04e94250221000e9198821022d000601f80030176031c01f800310aa0b3c002800101f6001c18f8165104e20a4418911511aa24a4106864908ca01942b880490aea135a032c135192500fe0328003000a00fc03680a7000e0004001800510aa0b3c01f806d0e6e14e4082810901b6019c05786470bc2160c83885bb243a4a8a057c8d51052247c39887b301a206d2033c003007e01b4693403f800600fc001800500ce349ca968d1e807f001c01f8c5680cf000c1e7406580060c7a01fc06d00cd00165b18003815e000407d8007000618d422f9571041a20d488a88291106001401f80d5012e109ca86850f18f231cc0328c4e81ab20a46df878f194100fe31a80fb08be083488a8883106a55c401f878518cd030e634857518e1025e61f8575188100fe22f8433090e20a44298dbf0ae234fa002c63501f6117c106883510524414099949b0bc244544418e69078e55d441d8005007e0b8c213950d0a1e31e46398c4f03060d5201fc82921c6034422f8433090e39a488281df000e214c3c782d712da0b7c045835f082a025c3948cb2800b14e431a80fb08be083441a8829220a44544418e6921c600fc0688433090e20ec0ef8007060e0014171842707aa0d9c1af833f10ca23cc405865b01b2030c20a80970e5231e2002c45f086618d407d820d222a220c2438e69078e20d4414910521c6034441d81df000e214c19d82d712da0b7c002850f06be105404b87290e4a1c746828c2b03621d2c96240978aba36447044005800e338c3948840800702bc001800910aa09fc06b8bd8800702bc42a8003173a0f140ef8855000e0014244821d110a222441488a9220a438c324813301a206ba002c00500cf1ca43ea83c114ca27fc20b94a500ce0bcc7d89020800b0014442821c800b10cc0ef882901aa4414a868ba517ca117419b80050c1d000e057800110aa04140848b9d0e96025c0ef8855078a000c44288292a1a2f8c108845b027e2faa001c74b012e0f1442a80070596143c0ec80db0422235432385e11782060c0018032842320a487180d1178220f483841d98a1e2fac16d952d177906be0ec83b08307060c10840d59052543ca868be4815f02bc00083b30c6a03ec22f820d222a234c1ca8b70815f000407d8007076618d422f820d222a220c1ef8487055a220c5a7850f08b1025e39487d50eb9017e22d813e800b0d9416e400180be000404b800501aa315c68c80af11a6235488a8829238a36fc648414f99760adc04540d5800a00042b880bb80921e04057c68f1a25029e68c80bb1a16005464b40058002315c002831b012e017c31a8001015e029a069c5771a3101260248d0e8177100469340af9a3215dc68540a78c9223544148474812f00045b1405f90aa2f34000c0050176029c05781af0002025c9c8805e812f022c04b80d30d1e30ca069c8dd0bd6222c61c850f00ca30ba04bcdbf105223543478ca8800332840008c63002a471462d8835016e0352000cca108be18d400383370f1e053c49b8a4d110622146648a51027a44544159103041a034c00088b5012e15ea0d7c0af014e02ec002824f0c6a06bc15b8b74835f001c0d78b230c92101446e8b45111601941c1424f96562cf43c78883222a47145b640af814e02ec42a80af049e21541a28b8d074e2e8a127c0bb014e21541a28ba0815f2bec5838afd015e0972053c0bb000a001c2b887370e960cbc23b94af014e02dc2ff81192ba203e48cd86fb23720d2a053c1a30b1a15c4193824f10aa0edc1c08425071a20a444289bb0a1e0f1c6ff80a6870318d40038ccf07021924347857919890e0622f8635000e234c46a91151052440c1068dbf0702311a1dbcbd90fc2124c347427f961e09fc8714305975e1a3c5d840bb800a001c036873709560c6c05d806d076e0c1426c84d318be053c69544d388be078400a8d4b18de04fc26944d988be078461b8cb3237204fc646449b8c6a191c46985eb067b445465991c51a950c160368855000e022c18285e1067a0efe00a8cd6867b33140a7833c860b022c31a800729360c145cc43b7876e2d0c00a8b74876f2cec5948b6716d6026e19b809a817701b442a80bb0bfe2c3c13a8bea8177215405d81df076e0efc24483b10c91122630486332372126a1dfc8d511ba20a444590e301a251845c09567077e122205dcafb15fa2c24582845d066e18cc05d44ab800e0014036873710aa12ac31a831b049e0e34414888511aa26ec32484c50a1e134c2bb91b92239134e8dc8cfa898b335c2bb8cc6863717fc18d424f8e960cbc127800722fa2d3c22c88030f22221a255cb0f071a20a444288d50596191c32485e106360ec2165c6330596143c5d8449b972e2e8c3fa8bba877f543c5d543b197ba15dc5e843a78e1e36fa18dc0b70976148c2c1949f0636137c0a5838583d2) (q (ReplayFast.packedGroup 6 0x4b40a2814f90aa2ed20a2c001012e05142f085e3027e436c5f58bc117c6101c706850f0b061db444288290fce575c31281332b7104fe891813e828b025c0a2814708ba436c5e083c9221214820a3d0db1751051604b912317d654b409fd1b917c504b600084530e560f0412687d50dd60704112800f8002025c229872b0faa003cb1391b10c4e12c4068812d0c6a191c46a882921c6103c0a78cbc825b07ac0a2864b11aa20a48718652812f000404b80f19bba03b408f407588a61cac1e087d50f761d743b086a90e8e1bec03a805d29da1d9c21087ca812f000404b80b7023e03c45b88001012e02dc08f80df01d2156407d94cf07362dd4587856116c503d62ac8109003a02dc08f80e904d60b1422284690856079c09685f903a9025e5b4800101ea025c05a941d16e1025e07a8001012e2dc2083d2d52486041c0c08069291903d62bc8001299e2d8c5ba8855161e55c415b80fb09522d0a04bc72d05f6025c07a80f1027e4684245811b023e14cc9fa413f8e5a0bec04b80f1266104d61c2830c80c3090403041258c4a20ba087c45f090103e64238b62818718dc8dd40bf88c20c6205dc725091902be0f9862a814b178434b40998cee201a04bc84328a50216345934a80cf35dc05f402b81163202001c2d3000500261ad802a800f068c0064005886627da000c0af000600040028da3010a001c03380b70bfe002431a8559023e03ecae880c501b603e40ea84c102e616fc10487fb0eda20d404b84f301850216002831b00cf000c62f8001000631bc3ee868080130024001c0850006001403385ff0c6a00046d180b70636156408f80fb018a0344ae895d301b6209ca6381d480cf021431a80010006019c1f980b5291a0294ab040678006000400380670132572c05d87b9027d02eea298d288133019c0008007198e3064698822d0175019e0428003000218d400280070132043c09288d50c9215dc03387dd0f7230844978ca8824b10f4414891f2ba628e43d9406780060214ae587ab000218d40028da3000e019c66785e10c4a160c3f384c52b89043e0008007021e00044b08c2b045a1f747cf410f980a338c3f194dd1f920cd404540038002111c00140bb88921f8caa74003800200146d180bb08da1f743dc82e726f2000c003922f2612047a05dc001000a368c15f40a581a203ecae988271052445446a82090c8e05cc08740998be60292042c00110aa001c3ee93cb0f722ed45c58665026a2ea2002c00518e6000400280af06ea001c6228c792a5a2cc202ac18503220d62002c00106ea000400285e1000e021402a80b70ab2047c0a383e907e603549178cdb02a6309202ac001000a02142f0800700aa0fcc05a948d2ac2069c0ee40559a5a336c2f08055184a08b40928f92810b02ec00080050bc2215400385e3013202dc2ac811f01f6051c1e383e907e60354917808502a62c7c60694f51855054e1168e851f120a147c54147816e069c8614085969e2ed46718635010a07b410683e908c632da04cc099198d02ee000800510aa001c22495db29ba1f8c9e5954d028e054c66d80bb1849054e2f1813e828f02dc1f68558827f326460c86e7198d02662f68b68801718d4aef950c800b000400584090fba0dd42ad93cb01320014a968fc9184a0cd4656409980020dd40578855000e02645da400b815e001c000885519c60dd40054135866a1d62005c00b17d5036605b85f90ab2047c06280e70966075412585c109be133c37b852681ab02041a54099800e2d3c04c8066800b10dc9138b57163e00148a587b0817708b47cf40af92c2000204cc63501ae1242033c635000e333c6718b4f087e191c46a8829123e07c43d980d10e16215c51c400b8c6a2dfc6a786f32a19000e5ab8b1f04fa2d0a000c00b18ae000c00080a701320004005800310aa55b45e6806701aa18d469381711a3102660008003014e00040058855000e019c05787890ade40442fc80990c6a02ea04ccbcf01322f0a05dc64711aa247c4668d26815f019c0058003000251d48a6813301a2035468f80bb1a1502664668925114e249c454871101b215e49f583170c6a0344a438bc880cf002c0018d1280ab36441229309048e4edc17e8396800b10dc11680048017002c001800100aa319c17180a7000e1e2463c8c730ee21e1480440558002019c22f86350016000c0038055287e51d48a6824b013a026421780d504a60d841e383d507922fcc6848c4e8133002c171406780160022032c1571bfa06bc94384c101ba12ca005c0af0002001c033800b0c6a117c04c813f119a019448e9115041a03ec09a811c827f10c422f8635027e051c0a989bb1106445410680fb2ac1054e05a8431078e0f240ed8d050bc2526c91680fb066e2054659414782e6064428883c91a0904fe6158431067657f42ba8d4a813318d404c8ce2826b046c04e824a81334cec03287d9080a0cec0a38153011615e41359561089e0472005c067000202bc00188550346001c09a8beb119a249c49488a911161a3c253850f036a06bc3c48b87016a2f6c25b813f1ef23a6404c881d001506d60c88bba835f055c2f9858303fe4a1c0eb81d50832037404e877c827f15e42a54135976e233449388a9060903662bc84af096a181c2a240d5a8ea4534125943f05a2170205dc579095e178c05d88d50c86) (ReplayFast.packedGroup 6 0x6f404b403f807e51b4005403f86b61f4401f806ba3920fea01fc00b12c2002c6c787d105ce0d6c1ba8409236609c4a679297020e0e443a384190cee01d404487610d56157406880e101d612cc035840f104e445404b80fb007e2e2c6108635041a4714195403f86b6042401f86350656083204bc2310dfe0472035c35b16862dd45ab8b0f08ca47141a3806b03c220d43d39543166101d63e8800b08da1f2c94b841d23661ce42048d8f06b6533c08382e704e20dd401d8b8b184230743348bfc807718e403a81c7007619047c9827b1f7501d62f981d10b8e18c408e8049819a186a01fc35b0dce04248e28c6e80773e9c3208fa880171f44090800b01ea00ec4408a65015e1cd45da841719ae3114a3d87cd007e022a01dc3c128f60324006885501162ed4667804919ae031c8848199169e336c2f18819198e01d4622400b82421f4407c83c1028e0f04217800728f64724006804921b6031c148910902a607840a78ca9168632846568c8d2a1a14b42ba8097027e0504a1b800b068e0f244168829106216442ca8c99027a05e445388851486151405b84810076358a0a7c14f1a8633ec5ba9437079254343b688292c4e22143d48c6e829f10bc8e2883510520594a868d3919fa0d1c1e4814e82cb10bc16c8b7116ae0d1c0a74153a2122c3c5d48bc117ba2f8c1e4813f2a1a2f444148075110a1ea45ce40f9824210bc1ad87d30fa251ec8e4888f1a0a0d1c1e4815302ca31e407c829f06de14d207cc1210fa21f4ca3d888f06b610bc8e48d05068e0f240a9816518f20cdc382801f04ce0bc407c41658cf60c0c42182fb0476088a0a9c1210fa61f448e48d0528f6223c1a4800d21b60a7c29a814f88ba471429685750cd203fc41b9115137221c4441879109020c441d24121824203d40648cc082431f440a783c1028e51ec00690db018e0f041ad8049179a2d8c21c812102ca07c4229884e829f0d6c3e8947b2392223c676834708c2053c0a985b701f2077c0b8819f04ce537c6eb822b0ff20bec62b82c3082a1e9c693417182a603e40a787d128f6223c382829f06b61f4431f91c5106a20a4a8695d71a3e04cc2c185f3063616ec951921d0c761f1a0a9c14f0fa24724676947b111e078c00f829f0c6a054c133863d053a347c3c891970f8e1f2c31f852b0e72105c06192fb0c8204cc43a4153a39251ec1ad881f07ee1c4c9388c10829f1f44a3d888f06b600341a490db053e053c2db80f90c7e15d43348695238a1ce43cf8799106a1f34414876b082e10840f881272225053e00690db053e0d243e8947b111e18fc2ba86690e721f3420b81ff0ade1e2480440f58fa206fc07a414794ca27fc39484170e92088a024cd9b0092510209fc5770d0d04f6a7c95d680d72c840358744822b4f2c3dc4109973a2ed43738ba8820f0914056811481eb212c66040d581121d7204bc5750332191465681f9011501ae5998b51045a2c82024d43f28f21abc31781e30f16476c29b8021005208d2004c3d708ba0da2002c00d00070014001800101ea000c0048001000a02dc3a5822900d60b1419380fb020e089c024406b85b60012004c001000a000c07a8001000a1cf40008005030e01ac5f58bdd012e2f341628003029e54b45f185ff04ea2f643478145064e116c0048bc080d7000403a800280930b14193874b01aa39542fd87bc80132f8c0848105016e17fc06d818304d613042df8529032252cc4c98562800b0004a678009012e04f40018001000a022c6608cd701fe471415b949b106a333c03a828319c6097c66d4005828e025c09e8003000201d40028d191a4e0adca968d130506347a002c097000602dc09e84650c6a00040358075000a0f2409f8d4b19f646e4024413f812e04f40018001027e471415b88351a7e20a4141950d1a9d051e6548c97012e04f4001800100ea32cc2f5952d0d1e32b41418ca0827b0004a678009028e00040a78003016e054c09e8bcc82a7117404b8003016e000403a813d17ba2fac0a2952d0d1e2f8c1418bd8828b10e446a952911b904f696a9243023e040c07481b680d7247449391150ff208344bf840e8007025c001813d1a621104000806b030e44245e882c5299e1cf41938d0b198e03ec22f95692a76083209ec57100d701ac0018c99027a0024663413d8006000404b813d1a62533c6858d2b027f10cc2328635238a03fc41a950f2ad104f622987d5236234ac15b8d28825b087c442406b800621545e840038002533c04b806b0002000c0c39109058a1cf4193857101f60b6c083820d0b6620d488a8577110634646a584270989041e231845f19d901ae00094cf0006025c0008187179a44245ee85770c92235441490e301a22374445873d0a1a2ed45f5952d0a1e04fc5e040038002533c0048003192e01ac5e680151a3101ae00092d52486448c08387051206040c0db83f718220ccc0548288800704b400183bf0115003e1458264800704b4007845f0c6a025c21980010006054c2f1814502e2005467d850f0792221444485112b9e55a40028829115201ac0bb80c1016a575c3248843027a15e452d880882e3117c31a80970002323465983c90bd638340028649016a217c27c850507ee4c3c8504145a37205120a9c49b012d003e102800108a61cac1e087d5001e1bac0e085e3028b32b400a8d42825b))))) (q (q (q (ReplayFast.packedGroup 6 0x10649d1429d886a120a14ac011238a051a003c153238a001a149c51d00a21332134c46f0f4a09a2000c00123c50a460008b788517000442240138002004a031c00100c50926000824885130004a7942838002548213fc001240109f6000871684eb00048c542718002497a133c001224d0996000857e84bf000454f425d80022ae212dc0011869095e0008ba684a70004563424f800232c2126c0011a79092e0008d32848f000469d42458002160211dc001191508e60008cb4846b000467a4231800233aa117c0011a0508ae0008af0844f000468e422580022c3210fc00117ad08760008bbe842b00045d9421180022f2a104c00115bd08160008d2483fb000462141f9800233320f9c001159907c60008cd883db000465f41e7800233820eec00115ad076e0008a9683b3000457b41d7800231320e3c001173507060008c6c837f000463241bd800231520dbc001154d06d60008c02835f00045fd41a780022fc20cdc001181506660008c0e832f0004614418f80022d820c3c001169906060008c2282fb000458e41798002306a0bbc0010af905c60008d4882cb000467c41618002327a0afc001194d054e0008c9482a30004575414f800233520a3c0011a8d05160008be882870ffc44a831d1e6d04fe3c48516827b1c9ca9c412d8fb64722093c79f0e9d040608089210661048631b839c822b08dc22591370e464bba086c4172619042e22583f104720de453d86f506a6049a084c00116f903f607f841081f34154946907681eb338ca40944b19060a9466740f388be10cc7348511025a220a071c001244a004a02cc7c300b207da069c0010771024e38c87a30e8e024a063c1572472521c2f98dfd06d607f40ea8f9101c612ca057c62902ae160ca4385f30d92155c25081d7031e03ca052c47720e20cb416681f6812f1b4c05280970fde13f486440978a1256d2049c4e10bb9022e0008c552ab232fa03cc001103501d60008d2e80db0004680405f8002309a018c00118ed009e0008be6802b000466f400d80020032008c001195d00361e18c4c801700046a640098002348a003c0011a2d00160008d50800746243ad4001801600040018150800321540008bb50016000c0088015000a001c0008635001210d402f834105b632da004c635000200340058ad10012125416d8cc3068232e200ac00101162ed431a8007001600140008027086a017c0188341169e32dc077862d0e3247243d18cd70ea603fc00a95fb0abe526c66384bf0c2a14cc2f081970bb5017e005800300022b3a013c0110002338a008c00b000600342cf400980162b445db803116a1001e0068cc100030004008800700da00440038001015e002c00080110012017c1ad81a302d60f5c217910900ea009c5f140758016117c018815f06c1017e0048011000e068c000800d16c6375c41488d500be01b4ab5405f801a002c32386331a31009e09d810c802300040058003000a00440368af28023002c001800100122a640088abb001a2b84a868829110a143c3c78ad905b62b22008c00b02fa0012004c00b000a51dc000c001000e002400f800b0002009c12d843b0012004402f845f08b60bac148405f8016001c07783d704b610ec31681a3090a0584442870b123e1ec4884876d06d217842af861500be2f8ca4486a080bf0d0428881730bb61e7c3d18799064233f2008c1e30016001c0068d1f179a465c2998011192e0b6c6768eab2bc620d42f085e9123e0a9c68540118016346400a80111a15009e0008009004e2fac00f8006804f00040068d2707ae10bc0058635068226ec682888305b60cf2008d49f0be212ec00880a1094601c2004c00b0002001c013825b00be0f5c03c800920e2033c16d810b042a173c2e9807516f6196467e407583ca465c04995e900ea45ba004c05f0016096c0048b7b06f632b2004c1e500be0f5c005800706a2465c29980930cc627e45a18b7516ae18cc12b80090eda1784af440798002009c02f83d7000e068c1ad800d012e0b6c1fc874b20e23f3c7eb879f0f3202241108fd50e9a1d6c3f581f70d561ab47e68fcb1f1a139403c409780020034013805f07ae002c2db829113f22c3c5a186352ad203fc5ba407582661db40a1405f8016096c003800d16c6347c32e8d0b0bd2034c4de40278002002c02f8b7f13f2117422d80fd1965000600080270016442c002402780ea025c0058005004e2a64a968af30cba2bb457186330aee19242f581451542116c1a88ad8812f2be403ac00b0005017e0068d26804f0034570400180160004006805f004e00140778ae1157601d416d907115b21e643cf840701120c8424f407595c22b243c78883222a007c177405f8016000454c800b000200340ef8097004e54b45708abb00ea017c56c4097801600040068005004e54b45708aa115e62bb488485eb0cba19242bb8ae280eb0d4457940278016000457c400d804e002c00187dd23920034035403b879200ea035c3fb093100ee21794ba80171f44005803b001b4f2c8d9800d007f0e4437c822e8077002c2368bf70fa2002c0cd803f180a002c3e8849900161f4401d819b00d500ee005837508da00fc3e882e7210a0454a678b4f092e21540459379083210b420e8bb5020e119431a8f9723660e443a887cb0d5600ec2ae80d101c203ac0f884b3104e) (ReplayFast.packedGroup 6 0x1a61fb809d019e02a4995806881531cf41374069815202740678069055a0022067c05f06d60fdc00481c506d200c419d81d1078e4cac20181ef0212033c6c6824686d7002402f808d002201b41458e6c822b017c08a8f8a86d3490c13a40758a0201d21b3c50300e90d9627f807486c315cc03a435f89fa01d21acc4fb00e90d5e283807486ab13dc03a435389ea01d21a8c4f100e90d2e2778074869313b403a434589d601d21a1c4e900e90cfe2738074867b139403a43338a1601d2198c50900e90cbe28280748443049c11041358be604d2107c637041d028e1f580a2814b1d2c052432d88be578218ec5190639091627d824483f711340fd42bd81720af2155c1a30ee503a607486dc80c308f403040998d0a0262149c6ab0525036623082aa80cb019406c422185b60882195c2790eed0c7e3ed87c6861f13e403a4225842a097c4fc8224844f089c104428b8516096c19c81a682d302b4014816884af095c12941858bce01d209ac583010e49540c2813485c30b8434f830f067e219443188f311be300218ec0630bfa46aa18cc6191c7d0c0e1248fd8800f47fc00340338156027c019401b8036008c05e406980d209ac08d42d7a94a460a0d6c6b5035a06a40d98e80846308c403a40298052008c08841ad9eca3cbc0d68e7c812f025c294807485a716bc82c429f8a824af214dc6b123d90a468e28010832f069c0bc89b7032d000e8988002839307241fe428187f605ac3c482490606061c7ab41379bae04dc4114085810a180c3c4816b0492061c7b5426184c20b5c1408ae084c30b4c554423184623adc75a84f12135023e047807484570b54783853d1e1107c629285d900e90786257807480770d1c22f83d7085e00ea061c71f0e861d7204acf8f0ec101d604a873f00e902560618d0b04c2025469840c38186317c0f88d2917a201d49e48b691b7e209c88a94811932471469540958186317c0f88d290e2201d4a408167193202545b440c380ea0a445b480c30fa21f5c1158d3081870a445b4807527ce342c21981f11a522f440f082611a6252043d38c991a5614b431b91c5106a20a448f887b220a438c14d8739018615043da8593289234b214dc29116d201d49f38d0b17a2520464c8d2b238a20d441490e301a2445444184330aa633c41b68c19027a203c3e34291a21e01d2130d22500e908ae03a826104561cfc5e8426198be07c4ae58d28845701d49f38d0b08821f6c1158ae304c254cc0f8891f14b220a4694962b0a86438a130cd0b08be221424291c92c1108ae03a93cf223640343ff90ef1a5107c6a25807483b7076c1ed83d903d9076e0cc83d70369061e0c381db03e605041154187852207c40c342438a5a030a10cc4cb2c021322080c261020105968e28164842f1c9c121878327bd03d614d80f50fa2336c124821704320a7a14dc1670491085e18e8216843317dc32b4217959e0a6c0b5829b169e338c07a87ad0fa2092432b8cdb02723d0c32a85f50c3e46546638f39199d03d612480f50fca0c741518b4f049203d43f28cdb063e2b3a07ac2490ade085c10c90db01ea0c6210bc249097a085c18c431f82d6554218ec2490bee0c9214dd3c9049103d666d80f50add086622e94811905085e2b7845f19b609248fc80f5959e372c0cf80f5049252042b78c8308ba336c12482cd042e0a6c25e4217a24611c410b8219159e0e3c0c98dcb075621840558772853707ac8fc829a81eb092407a831982ce2d3a07ac56f188a03d4124429f8ade0924a40829f0e7e12f214fc29b0ee20a7c57c429b969e2b3c641829b19ad0a7e5bf8cb30536352a0c8c01d053d04fe0c8879d06ae495c09f4317886a10fc0de418fa48601fc96a40c7818e07b42198186818f10bc21c818e801b003411c40af815e031a188c06507ba03bc06c417f82fe471203dc07b1dea319a186c0ab06fd0c269138b7e860f05ac2d293cc860b23340184303802a07641ec805e85fb21fc92542f7a0123fec132901685e7547c247929682fb065c0d3817d2b9605e20f3c1e703fa061cae581f8848b14fc8bf92530489016e02d830885e31a94119413b826e04ec5bd405b8b72016c88c42ef8dea1bb2118d09d214e13ac75c422783da0814113849d04610bae3018085216107c609c81f085cf094401542e39f0e3b9c0d28f6e84af054c0af824f04ae08ec21a863706810a6e14d91c485a70b4c60842df88e61fca0a1c16b02850b767bb8e97034a3d0a16cc44b048221f216bc3db07a633b216ad0a3215614fc78542d387b60f44606420f81fe460410742d188521152167c6110ca900e601c945480770aac01d427f82064b5211bc013000901aeb19806a807705d401d87b707450456018822d0029042e0a7821501fe00aa051c115046e042ca1680df0146200213ec1d904c7068c13e827f078e00241eb8015059e0b3413142cf834609fc16d83c7034609fc00483d7002a00c41a782cf2516009a167c0090022068c13f8013000a026c166c7d12391026e04d814684c7004c002834f1b9e112c11b82630eda4bbcb108108857b1bec15e422fab96035c102822f08b6573a165c089073d0afe35586b10ec10aa6004806d00220aa402f429f889610ac82c804301d20a7a048c091103a4a0215bc27505061212156c05f00220ce4892806c854f054c1288230853f)) (q (ReplayFast.packedGroup 6 0x9243c482630346000ca3d82db0fa20fe411382eb086a088438587af1252222c15b40038f5609243c48263034604ac8e487190ea61d5400f87ab04921e2413181a31fb20ffc00180ad005205b47a390cd009202e41ee8e9901ba06942118f7880934e5c0a483688007047479080b9013e000c17b401f803e436c0ec401fa5aa040c00f8bef2486174c0c791cd0e861d1c00981e50092028409140498346007c0248025239a1d0c9e88479294e088c0a686f907f20252050c19501ca1e641de8051059500ae015833703f9007e02490db04fa004c921818f0142007c0a681cf04921e240c9812b87f23f6200fc01f25aa028408981032486004c0f2863101ca015c09589951cc2025c0f880cd26d904ae05092d50206490c0728057003e086c08990db03b217542e781f10a4605cc067c20903a20d7c749401f8142034402490db04fa1f449e8801f0212003c00482672b9d028608f80a1019e1574392871d03ee0e1a067d2d5020611e402883ac8143047c96a81032486004c0f281f5132a0e1c73087430256033c58d80a107ba04bc012812282574b540819243025608ea067c1f51cc21d0c4ca811f25aa040c0c7924321b6004c0f280cf024604bc050813e83eb047c96a8103031e490c86d801303ca17542e987c303ea033c09186310cea19f430d81950e0600cc05086fd0eb5033e009802503f602e412487890c06033a0facd932b321c22024c4790fba58cc02495db0e0a0e12024c2130fba079400986310091009600f8024809b06dc0f9822d04b90096012814d0099076e217843b04090136026806304260ffc12d8fb4809b0134076816727a20a2c127404d80c6084c9e8804d06ba076c127828b2285013681d86230402040c9d98417009a07d212dc2130555093e109800884774e5c3ad4207840e3f82115c38d218d01d61b8807506a63f7a108c6cd0ec60c2a104c209217a3afc1a990b28413082403a834521b10826765833f1dad081e74883451fe1074674683511fbd06b61af8e96835303bc1c04173a35605cc0d481ad1d7e4d7419f8eca83530d241878ebd1cf64d740d48e7e83431adc2da8673034200848c1419d833a074474683591d29074619881d083db3aec852835f215d07467f2835f06dd072e8ff93e2837b06f419e83511d9106f676a835f217506e60dc90df1dba0d1486241b9837242e41a88ec683730d7c1b541b387b60bf20d8c2d5053e08aa0d0c675098614da0cec36f1d2104e666e813916a1066687e833121e505ce0d9807506660d5c7ad91ab1ecd05c60b890d121e60d7c771417182e2431c1ab8ec882e30c3c03a8ede82bf3fbc806833d1ffd054e134811082934e0c58d811e828b07440e5413f872a04fc7f2833d1fe904fe1ac834b1fbd031e7e98fcb0b5a3be2051c24b037e087cafa8160803b0a2c0a981bd066a0662007c109000e002489182db001e0b3400e8147000210cc2438883222a0a4200ec0072246002416d80c70026028c166801d0289028e08482470022009c01882a5103205c2007c00905b6003c01c4079849e572c12d4039830e0042007c2db0012003c008833900bd007600780072246002416d80010026042400e8079237209242cc401d88e60d3c1f280a3003a467c3d08038803b0f94239813f0f4209b438d801c827f11cc910803926a5028e225828e807306843cd834f08e606c481687430631007622583e5069e09ec139801d007219fc1638d9902920b6490a400f800e028c00383eb016a004c38c813f0e86003a063c2db000e004c063867b13620bec35c82df03621d1c02e813f07ca028c34e40c7859a001c89180090026026e0088005004e026c018400785b609f411b81d902e604240af80070002031c8e487d113f200441128a53029d001e104821103da001c6eb417380120e3c0ec815f248605cc0c980150212375c0dc88290022023444287a910c200c20afc19d059a057a0c3c3370061057e08480090002573c01380d10212004c0c38c59001200042428883222a057c07d811a82bf0d3c00984731ca6081c31b917502e605c40af921f0f4639420c3c009002208dc22e8109030e0b3401384330b0a38d20c3c2cd021211742198a53028d03a6a4680e901be12ca0b2c165047505ae3c4818702d609247ab43959fe23f841a19002871b3b7c1a290e0870b084c3ee8d69010a02ec1c843839b5a0fe21c0d2c108850dee15f95c286f30d4474543719d1e0cfc746436fa0060d9c7f0436b9da60cf476e43699fd63fec1a1901686071e241814365867a3c5a0f0c00b03c2091a185c02f07421e520e5cfe50396403a08bd5d1022d0bf60c2808f0b1d0ab61b7814685271c44018427b88e60d3c1dd4271a22a0a52137c2710011012692191cd17de4b542e9804883a307441ac8365200107467f1832f1fc1072e1879002816702cc0e886570fb602ca0e2c7db0c01033e06781c5218a0cfc87841c586920cf486740cfa1ca42e418790de816702dc049c069038a074404940a9839e4a1a034c06907de533c9848013013a02dc02f81c503a2072c18580cf016602a443f918327f902ce3c4824901663eb478840cfa612004c17e827b04920a4c13780ce84f716fc2c192a31b2509be98480130f120924137830f067e4c0c86f426fa09a41b413d9090819f411c844827b20cd02a62c186c70b79) (q (ReplayFast.packedGroup 6 0x46c08f8077004244ec4b6870b000e220c88a8003002600e401d87390e96095c2218029019604941808063048e112c4fc962b0a76089411c80b7029d00ee086811f001a1d743ad8a61012a1b8c22180590f9d00e602681c0804311ec13e8015086a00340058485110621b488a80030b1a008401c825f00c607740a8863714a6394c12980fb0e96119c1a381f301e652b4084402188f600547e4827d086a00340058485110a247c441885b0006160c3d3800f08e61c6416d87a303c618a439c87430e8e1d4c30d808b1cbe004402e8321007614dc06683ff00423cac711840b04e621e418a905480bb1b143b6943c80770054001800d0642017409e8305014500e623d801504fa10d4006800b090a221448f8829002600e43a5803b02123ed49638d811b7a0fe41fe876d026603448a3809a80770034009847b00721d2c00a82571f921d543a3827d086a002c2428885123e000c2c187a703c618a430d808b1cbe0fe483c8f0520f64d1c1229075007612ec198834b1d5e138483b403b801a08d410f803b03f1022e07791ae80730054006800b007211ec13e8435090a221441481091f6a486c6de83fd0e1603443ad82b5023d00e623d827d1f6a0e0c0014015886a11ec13e800d004e0ea400a810f04e2220a00ac3a90022076400680270fa210d43d3800300720ce402f91c900da051c14a80bb02ea18dc41a801510521354084832d1b7a04cc0688217031244da015c013246e0034008802b066e07040e380b304b901d636a87ea80c30d847e74051aac204146fd80db016a03a4157404d801a09740e3920703ad010e15f959a8067075c4668234804b0704388824a803f01441bf400d8126010c13f803308f24f44481801f001a58d40c783ad004a0ff403080ab05760c340b7918900ea033a012c4790126010c13f83ad003e00342b681d92c6a09f401993d10d8200947da872f0039010e0198159001900ce13f8093001a58d423c804d039209bc019801f27a207942b6818f1f6a007422581910482010c16995cd05920bb429b85a2809b00cc0068479047a09fc1d64033812600cc9e8890325aa490c08180e50b9e265415d4033801a11e404993d1120658d40e482a8801b003404993d1009a240c96a81030fba473492181950722070c019823e809b024c141800d21b60fe4012d3d112060af496a92431f9e0c4c08181951f9a00cc1bc400da7a2003401290db009a004402f83390011009600980250316034a012c05f001a210c031804d01260fd4144802502124f44008890320aa0a9c128826705ea08e2026c09308d60fec8a2400da1b64f4407e801d01260a241fa907901160cac026800d01f222cc132927e811703dc0da400da7a2007404980250212022c006826705ea0b9c0da40fd812611ac3ee90db00d503de0498237004a042422081df0f4e4f440d3819b035e06dc161832281cf1cb41be80f7249903662fb85f30005035e0de822a817f118c72240bb868e0f3406c40b9838e035c10f40b782ea083a059c45d07ae294a056c24b021205843ee8013049a06fc10f80ad210a4f2c0fc8107125e05e2056c0ff0c6e018c1d791c503ce20e4888885d017e05f202ac0db0be60754a1c805508ad02760e9940f03dd021623b874b05d2036c0a5815b013a0212050c26f0212004c3e88031045e091a04ac74b0451024e1da80030252003a042c26b0239019e033800e80d34b7c226800e809302dc05a80928007000c11b400b80020b6c13a4003803e000c024800b021201a404280a1012a009c00882ad006102860008435012a03b437880a10e161c7c0fb80ad2a921ed43e8876d0f8e026423f40ad923a445414a8026814303b43788435089a0c040868425059206240fb87d10f9e12143a3888500ba247c28b876d26390216024800880d30124004947b0fa20124001873d05b6002c084801f04ea0c5c04a8069010902561e3815504f9021624281d90062221497f891f119a091a034c317004e01b41a08637028d002e024801f03d6003c005802700d2098c00482751b960ea46c18271104d01a60248003003e009c0ec800903d6003c13a802da65607ac007844100da051c01680310e7a00448e28835222a20a44418dbd1b020db406881330d9e017a016c6370882077c3d38069238a0834105801101f651ec3a58477064e0ba43e882c103de00b443c8399290a573a034c1df0f4e445441d802d0fa251ec07e8010809351f4001c7ab00060dd4084846d0fba1f2c6b483910ab6012404282810df602e415f81f10b96025a024c4091ad21d1c1c880490ab61f7423687890492007ca6793cb09325404034810713f606040da8141032d01263ee8789049202ec1ba80852796126415f80b30fd606e2001c7ab0f12092400f80030092003c16d91c90e321b143a387430eaa1d4c02e80950c5a06a204ac06300ca05243f586bb037237741504049802a000c0ec804907ee523404a87ab049203bc07680a12a820a4c12340a1812a03b400487ab0492248c43580ad014200c2056c37300d9028600f800303b201241fb809501ce037425980ef06224e0c00482750f56076c05a827905061e2412487a703c2248c435891d1c8e3b1c8448f7f1c2a0d8c048409582120054004800b0ba201b2024c2830f560c0a001c7ab0346098c001800f07f205aa001c01f0f56) (ReplayFast.packedGroup 6 0x1445ba406b85fe4c0403540ab81562a82044c029011102ae5768ae1157657d4564407981b201e404c40418082081a054d0e121d60d6485d40378f5a00da053c29b027d0296764833121a501fe7aa8f51067a3d4a02bc0a524f600b408f8057099a17249c1811d00fe24642aa40a58b9a04fa050d4a707f9022e050808a809b029c02680a506a23b9a053d0f721c20d5476f40a586960132051c11d023601f43c3407b8826013c02d404180820742035c1b118cd016e2ae807a80830d7c19e8e8e806f04ec09c4017802e3a5c1a89004802f005c7fb402b802e00ac7688edb06963b92015c02b06620d44874402ba1ea0d5486e4017802e06b4802401780b60104051917d1fce005c837802b050a4252015d17d20de37b404c80d90b9a172c7c2901f074200bc4268851231a48fc2e2802b250215549b88f6d1e1a413c6d580370d2219cc119918306b60d3200bcfe72312005c01695ac80b737b47f380a500d6006400b91830eea19cc26385a700b5028e0208ec51dca1aac36a80a3112e132a051c00d0daa1aac6f6918922fa0e4c00b8ea91cea133401591970aa23b6c00a8e730eaa49dc0608ee904f22fe2020c0a71d8a02642e6804126ce0b74051404180564dc475086990b9a3a0c2e5901f0b8a1b946f685551ce645f40208ea9016200bc426918d04660d6c1088eeb24ca0b5a053c331200902960d087ec8147036403140a181420d2c1ac8f5881433d8c19e8f5c809b43ac1988ed4803b162c68c400b801600740268d9281330074005802d009a2c6a00ec00b023e0074013800d2705002e0a28075001501b604c82ef0e8601b43e6841f082e56341589564813b3fa47ef856b1e2d026e15f84ca812f0234380833105c5024e0498fea812b3f3c7e983591f95024e8048359202d022e7b38f6106863d6a03dc2ff00f502260128020810f00340f4913c810b1abc8b04081a0d20a14764400b80163f8c7f9833d20010006096800080f307140004071863a0002036c31f000101ae10c800080b7016c0004069860e0002033c4b900010196167800080bf0c94000405d8e7e000202cc27700010156151800080a3059c000404da8620002024d449000101169088000807f446c000403ba8ae000201cd26b000100cea258000806340ec000402da5920002015c5ef000100a62fa8000804f187400040258fb60002010c6570001007e32a8000803b194400040158c9e0002009c64d000100463118000801f1884000400d8c3e0002005c00b1fe20cfc7f0400b86920c3c7ef400980024b2430f804522be157c00f9422800f0c2407a4005a902000600094cf0009000e37c87f6800300040048003001600443a5801d001e1f44003800d08da0dd49e5810900c6004c0138dd7104e445443687cb06520052009c109001a07e411c8215021607f4a7280be8017004400787d10002000c01f8008800700443a58003001e1f440038001001a0024236806b0932012408e811f018a108c00540118002002415c800f800a1f748d980050e9600443a38739000e1f740078109000608dc0068027028e471441a891f14b21c2c3b08391046e042448f8a590e1620a46de80d10cee1b8c1908012803b51f40024015801a059410e4013846e042448f8a59105236f400680130066009405680b92c56090c03c400f86ea0012003c55b000b0024000c47b000a0004078800f000a00040038003001a03a4a46956100a2037c005c11101061aca003c0070fa200340138147000211ec137800501e204240068275046e44ec38595cf01a2043421a8a5300220b143a58296800f08dc00092d100be10d400680270022051c0bf806c8003001411b847b0002001c0058003002a00841d4801c8043002c13c800108f6001400a874b000e1c2c3ae80a108f6001400080150006002c13c80071aaa0fdc03280ae803b11ec13c826f086a003400e833b037e071c0e0852d0f66249449488a7111639a40848d55290e055c1fb80d1107e0d842a4401d801a09d414e400b8002002ca3d40158006003c0c181ff02ae02a420d94128017000c00380050016029c084400b800211dc3a587cf0f32049c00180050be6160c3e882e9000e11ec00981eb02fa02d40058015014a0404490808101b61b0c3098054802b1be43ad86b1012d002e2f9815d2871001e0028001000e0014001862500021d2c23b80130b0617cc3e780850d85001e001815d04a90006003800b0212001411b800d000211ec0168026800f002c0028003000e00442f98015026a0c6c3cc879f01120c8407080eb09661fac9fe4015830e11ec1418109001a00041238d8d0061002e0088187000a000c003948702ae35946aa800b016a558406e801503aa17fc123814706c23eea00ac00d0845002e23d83f72aae0aa2003c47b001e019ca4381ff02ae03740c68419013a0fac917801d022900160098005002a10d423d800304fa00340058583090a220c4429115123e008400381e30c5200a401d8247119a552498e870b0eda013400e803900560f8c03481630b5d0136076845105a20c0201dc1e30006160c314861b0a6603bca5685310056080c07389b10e6601c42d881f7010d00a600182db024e41c43cc8259005203bc41240298072233400680630066087c903824a800f11ec006827d002a10d40058485110a20a40848dbd01a2)))) (q (q (ReplayFast.packedGroup 5 0x23f4380803300e1005603c8015002f00cc0314015801a035c2e590fb009245f48359189218e00f403c8f7d011e06ac380802f03da0d34426936106b646341788f92802300347be8015009e035c03c86d506be392c000836122fa46242e5839320d2008c02485c521ae3cb41d0856921aa1d4400b908b010202441708f5f2092454c1a69361109200442268377081a0a1ca5e82ee809f00fc01540478ad20002015c049235500561af800d00f2029400a806326ce025a00ac35f014a00347be8e6f009a01242e585c50aaa4dc487f854f1e1e414c8be8047005500360b8800d002a013c87b83571dcd013e199832f1dbd00560b8800d03323b8a006c049002a00348d54047a0e61a7c172828c80531f4402487d1004200a402387d10f8e1ce45f789df23920f1c24c819f00aa0324000804f08fa014c03188670155014e17c83d1191a2d5c67e81cb2389013e5b18ced15c2347c5e681211a4d011e3e891c9078e12640cf826100aa1e7c3cc85cf2486001406480470df20bbc96e804f0e86030c03680530f9a05a408c8d952b79011e00291c9008e1d847c781f6809f1e640fb874301a9011678d83651e3100ee268813f0eaa000404e833d02f500d603e804f001500762e285cd04f201e48be84a507fa0ffca53808701460e4c0418152801701e405e400380061f44044846d06ea01146b4807900c6017ca8f80490076172c3ff8065252e58cc30983910ab601a43e2927d0df2022a001c7d100f20224001800b00aa01243ff801d006a019c3e385cb0081019e37c808900921ffc02a87510e860bbc11181f7083e108428b8789026201049cb8117226100d604480490ffe47241fe826104621b542e586fd0f8e1f2c35386ad22623574ae8806a803b02243e880490ffe472402a807900c60174001801d0eba1d1c3a19303004e0ff4130801b0dfa19c4a5c87c500fd009e8e486f9056a0acc177822303ee162420f84170bbe145c34183890f1100768e480630e161d4435380350f8e1f342eb944d0dfa021420f84170e060ad4159838b033e01a43e28f3680071f443af8747011201243ff87eb027d00060008d1900060dd45ba4003804a012400e80031a8500760008d19088210f46a5940518dd000e0008d192a3e0f1c01280210bc2000c5ee807915da06ec0ba8cfb00ce0f9c17e8c208007000468c802508d635f401d80590dde58cc6a580271a8634d463793d319ad0006000802d1a8500060008025015a2f7402a8b7500f22bb49fb8829110a022421981b3184247343a18479000a32a423d801d0f5231bc0018222815b022423d807915da00b46a18185000233ec00e817512a6) (ReplayFast.packedGroup 4 0x1bf433890ad00fe42aca5c8036802301e400b400f8ec202240108011005a0a6c09f80790112003c3af4011802202240248021014e1d82008c09f0ebe02248984007811200842f08079001200a4046849900920dd402c80e300c62c6c008911f056a16840498007026e03d2008c08900b20dd4008811b0096533cae8800a8023022403b800b0032001402e8110801f4e5c051400d801e007a004c0210012146c28f800d02264034781901b048a3fba006c00d1e4a40342b38000801b002428a8ffe801300342e68009095a403419e801501510026008800d0b9a4034011800921763cb4037856702ee22d47df85cf09b61b2c86b4023a01a0d8400040098092044c03280091636057a00ac4ad0042147c0af400d801a005403e913126061d7a00ac15f001a0046024803f163500360068f7d00221b94026801500463b7c1ac8ec90dca013402493710b963bc48be918300e63ab493282111ddd008e7be83670662431c2e590fb0046223487c402386620d9c863804926e23e4c14c917d042241aa00ac0110dca013436d86df0f8d00460088edf1dce008c36a80330029008e0088ee7007e3b7c0118ed507260044773802b0ea23bb476f80471ced00ae0088ee7007e3b7c0118ed50eba4e5c08e402389a2005601581bc8023003400890f7002a)) (q (ReplayFast.packedGroup 3 0x40bd804500762042007c007001a000c3ab8079000a01ea006c00900170014020400980ea001e002809900f200240318007001e0bcc09f8035003a2aa2004c099000e003c0028079027e028c03e80350226002c0e6803122fa00647cb82f3000a04fc8c186bd00f2028c04c8057005a0024088814304d209841fe80948013001403c94a7014209840638fce800f0674002c033004a0014001837b0136017430b4003801a003c00386a701121d443e392cd056a0024019800300f200a40308000800f01e402e80510022003c0038089001200a43ae86d10e864c0c00080330086000c1b080492392009c00d83fd2496) (q (ReplayFast.packedGroup 1 0x674000935102390006002813f00121d5c003800500160acc02d800b00121d5400280008013000c0054007800e0014004800d00061d5400780018226) (ReplayFast.packedGroup 0 0x22404c80010006004c01c4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33461 : (runProg 6 (evenMask 217) (s33461,get4 s33461 0) p33461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h46 h60 h72 h80 h88 h103 h104 h107 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z3 1)⟩,⟨(R Z721 u80 80),Z4435,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1468 29),Z5345,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,Z6362,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z126 65),Z3613,(R Z7642 u88 88),(R u65 Z126 65)⟩,⟨Z993,(R (R Z4699 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1627 u16 16),Z5516,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),(R Z6771 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1145 u88 88),Z5061,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1833,(R (R Z5699 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z539,Z4227,Z539,Z539⟩,⟨Z1349,Z5193,Z1349,Z1349⟩,⟨(R (R Z2056 u8 8) u56 56),Z6086,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2991,(R Z7370 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3430,(R (R Z7482 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4507,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6442,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3651,Z7691,(R u72 Z174 72)⟩,⟨Z1009,(R (R Z4934 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5556 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1186,Z5086,Z1186,Z1186⟩,⟨(R Z1865 u104 104),Z5736,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2768,(R (R Z7079 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z559,(R (R Z4302 u60 60) u124 124),Z559,Z559⟩,⟨Z1380,Z5226,Z1380,Z1380⟩,⟨(R Z2161 u46 46),Z6178,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 Z3043 127),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7516,(R u1 Z41 1)⟩,⟨Z926,(R Z4558 u103 103),Z926,Z926⟩,⟨(R u29 Z1510 29),(R Z5435 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2452,Z6546,Z2452,Z2452⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R Z7743 u104 104),(R u1 Z195 1)⟩,⟨Z1042,Z4970,Z1042,Z1042⟩,⟨Z1753,(R (R Z5605 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z6841,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,⟨(R (R Z1226 u8 8) u56 56),Z5110,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1940,(R Z5818 u103 103),Z1940,Z1940⟩,⟨(R (R Z2812 u56 56) u63 63),(R (R Z7196 u16 16) u80 80),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z594,Z4342,Z594,Z594⟩,⟨Z1410,(R (R Z5255 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2187,Z6258,Z2187,Z2187⟩,⟨(R Z3209 u125 125),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z7587,Z88⟩,⟨Z969,(R (R Z4612 u60 60) u124 124),Z969,Z969⟩,⟨(R u29 Z1564 29),Z5471,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),(R Z6626 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3767,(R Z7775 u104 104),(R u72 Z277 72)⟩,⟨Z1108,(R (R Z5009 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1814 u103 103),Z5645,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z503,Z4136,Z503,Z503⟩,⟨Z1311,Z5143,Z1311,Z1311⟩,⟨Z1975,(R Z5998 u104 104),Z1975,Z1975⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7257 u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4386,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,Z5293,Z1440,Z1440⟩,⟨Z2242,(R (R Z6314 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u120 Z3304 120),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),(R (R Z4459 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1472 29),Z5353,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),Z6383,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3618,(R Z7649 u88 88),(R u65 Z130 65)⟩,⟨Z997,(R (R Z4724 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1631 u16 16),(R Z5524 u103 103),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2517 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3845,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1149,(R Z5065 u103 103),Z1149,Z1149⟩,⟨Z1837,(R Z5709 u103 103),Z1837,Z1837⟩,⟨(R Z2731 u125 125),(R Z6984 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z544,(R (R Z4244 u60 60) u124 124),Z544,Z544⟩,⟨Z1354,Z5201,Z1354,Z1354⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6114,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R Z2995 u124 124),(R (R Z7398 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R Z7489 u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4519,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5410,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R Z6458 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3677,(R Z7705 u104 104),(R u72 Z178 72)⟩,⟨Z1023,(R (R Z4949 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6813,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨(R Z1870 u104 104),(R (R Z5758 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2774 120),Z7091,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z569,Z4314,Z569,Z569⟩,⟨Z1384,(R (R Z5232 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2171,Z6194,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7416 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7530,(R u1 Z45 1)⟩,⟨Z932,(R (R Z4579 u60 60) u124 124),Z932,Z932⟩,⟨(R u93 Z1530 93),Z5443,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6565,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z7748,(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z4976 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,(R Z5617 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2588 49),Z6847,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,(R Z4092 u103 103),Z488,Z488⟩,⟨(R u29 Z1266 29),Z5118,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1948 u46 46),(R Z5830 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2820 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z601,(R (R Z4357 u60 60) u124 124),Z601,Z601⟩,⟨Z1414,Z5261,Z1414,Z1414⟩,⟨(R u107 Z2219 107),Z6282,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,Z7596,(R u1 Z92 1)⟩,⟨Z980,Z4616,Z980,Z980⟩,⟨(R u93 Z1581 93),Z5479,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2500 49),Z6654,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3795,Z7782,(R u72 Z285 72)⟩,⟨Z1119,(R (R Z5026 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1821,Z5656,Z1821,Z1821⟩,⟨(R (R Z2650 u56 56) u60 60),Z6874,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z507,(R (R Z4178 u60 60) u124 124),Z507,Z507⟩,⟨Z1322,(R (R Z5154 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1987,Z6034,Z1987,Z1987⟩,⟨(R u113 Z2927 113),(R Z7271 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4395,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z5305,Z1445,Z1445⟩,⟨Z2260,(R (R Z6323 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3318,(R (R Z7449 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,(R (R Z7471 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z767,Z4470,Z767,Z767⟩,⟨(R u29 Z1477 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3633,(R Z7670 u88 88),(R Z162 u8 8)⟩,⟨Z1001,Z4909,Z1001,Z1001⟩,⟨(R (R Z1653 u80 80) u88 88),Z5533,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2522,Z2522⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1155,Z5071,Z1155,Z1155⟩,⟨Z1848,Z5718,Z1848,Z1848⟩,⟨Z2754,(R (R Z7038 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z548 107),Z4258,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1358,Z5210,Z1358,Z1358⟩,⟨Z2139,Z6134,Z2139,Z2139⟩,⟨Z2999,(R (R Z7402 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z7497,(R u65 Z32 65)⟩,⟨Z906,Z4536,Z906,Z906⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,Z6494,Z2381,Z2381⟩⟩,⟨⟨Z182,Z3684,Z7715,Z182⟩,⟨Z1030,Z4955,Z1030,Z1030⟩,⟨Z1733,Z5579,Z1733,Z1733⟩,⟨(R u113 Z2554 113),(R Z6826 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,⟨(R Z1198 u88 88),(R (R Z5099 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5786 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R (R Z7188 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z579,Z4328,Z579,Z579⟩,⟨Z1394,(R Z5239 u103 103),Z1394,Z1394⟩,⟨Z2177,Z6210,Z2177,Z2177⟩,⟨(R Z3181 u46 46),(R (R Z7420 u16 16) u80 80),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,Z7554,(R u65 Z65 65)⟩,⟨Z941,(R Z4589 u103 103),Z941,Z941⟩,⟨(R u93 Z1534 93),(R Z5456 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6578,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z247,Z3756,Z7753,Z247⟩,⟨Z1091,Z4989,Z1091,Z1091⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6851,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,(R (R Z4111 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1286 93),Z5125,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,(R (R Z5866 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u120 Z2867 120),Z7238,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z611,Z4362,Z611,Z611⟩,⟨Z1419,(R (R Z5274 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u107 Z2230 107),(R (R Z6299 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3264,(R (R Z7437 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7620,(R u1 Z102 1)⟩,⟨Z984,(R (R (R Z4640 u60 60) u103 103) u124 124),Z984,Z984⟩,⟨(R u93 Z1591 93),(R Z5486 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6694,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3810,(R Z7800 u104 104),(R u72 Z289 72)⟩,⟨Z1131,Z5037,Z1131,Z1131⟩,⟨Z1825,(R (R Z5669 u60 60) u124 124),Z1825,Z1825⟩,⟨(R (R Z2654 u56 56) u60 60),Z6883,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z511,Z4198,Z511,Z511⟩,⟨Z1329,(R (R Z5162 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2001,(R Z6054 u88 88),Z2001,Z2001⟩,⟨Z2965,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4412 u60 60) u124 124),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1453,Z5322,Z1453,Z1453⟩,⟨(R u107 Z2270 107),(R (R Z6337 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3323,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7477 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4502 u60 60) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1485 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3642,(R Z7677 u88 88),(R Z166 u8 8)⟩,⟨Z1005,(R (R Z4918 u60 60) u124 124),Z1005,Z1005⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5548 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3866,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1169,(R Z5080 u103 103),Z1169,Z1169⟩,⟨Z1858,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1858,Z1858⟩,⟨(R Z2760 u56 56),(R (R Z7073 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z555,Z4280,Z555,Z555⟩,⟨Z1363,Z5215,Z1363,Z1363⟩,⟨Z2152,Z6154,Z2152,Z2152⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7406 u16 16) u80 80),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R Z7503 u88 88),(R u1 Z37 1)⟩,⟨Z921,Z4546,Z921,Z921⟩,⟨(R u29 Z1506 29),Z5429,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z186 72),Z3691,Z7738,(R u72 Z186 72)⟩,⟨(R Z1037 u88 88),Z4961,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1737,Z5596,Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z6831 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z472,Z4070,Z472,Z472⟩,⟨Z1206,Z5104,Z1206,Z1206⟩,⟨Z1924,(R (R Z5799 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2787,(R (R Z7192 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z586 u16 16),Z4334,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1403,Z5247,Z1403,Z1403⟩,⟨Z2183,Z6238,Z2183,Z2183⟩,⟨(R Z3205 u125 125),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R Z7572 u88 88),(R u65 Z69 65)⟩,⟨Z959,Z4596,Z959,Z959⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6599,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3762,(R Z7769 u104 104),(R Z270 u8 8)⟩,⟨Z1099,(R (R Z4999 u60 60) u124 124),Z1099,Z1099⟩,⟨(R Z1789 u43 43),Z5633,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2612 113),(R Z6857 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,⟨Z1304,Z5136,Z1304,Z1304⟩,⟨(R Z1971 u104 104),Z5974,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7248,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z615,Z4372,Z615,Z615⟩,⟨Z1427,(R (R Z5282 u60 60) u124 124),Z1427,Z1427⟩,⟨(R (R u107 Z2237 107) u111 111),(R (R Z6307 u16 16) u80 80),(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R u127 Z3294 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z7635 u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z989,(R (R Z4664 u60 60) u124 124),Z989,Z989⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5506 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2509 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z298,Z3818,(R Z7816 u104 104),Z298⟩,⟨Z1141,(R (R Z5054 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1829,(R Z5682 u103 103),Z1829,Z1829⟩,⟨(R u120 Z2667 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z529,Z4219,Z529,Z529⟩,⟨Z1342,Z5173,Z1342,Z1342⟩,⟨Z2041,(R Z6070 u104 104),Z2041,Z2041⟩,⟨Z2979,(R (R Z7304 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z717,Z4426,Z717,Z717⟩,⟨(R Z1462 u124 124),(R Z5332 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2277 107),(R (R Z6347 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3337,(R (R Z7457 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z4 1)⟩,⟨Z722,(R Z4440 u103 103),Z722,Z722⟩,⟨(R u29 Z1469 29),Z5347,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2294 u124 124),Z6366,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z3614,(R Z7643 u88 88),(R u65 Z127 65)⟩,⟨Z994,(R (R Z4700 u60 60) u124 124),Z994,Z994⟩,⟨Z1628,(R (R Z5518 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2514 113),Z6774,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3830,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z541,Z4235,Z541,Z541⟩,⟨Z1350,Z5194,Z1350,Z1350⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6106,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2992,(R Z7376 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3433,(R (R Z7484 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4514,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),Z5398,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z6449 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z175,Z3672,Z7692,Z175⟩,⟨Z1017,Z4935,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5557,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6803,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1187,Z5088,Z1187,Z1187⟩,⟨(R Z1866 u104 104),(R (R Z5744 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2771 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z565,(R (R Z4304 u60 60) u124 124),Z565,Z565⟩,⟨Z1381,(R Z5227 u103 103),Z1381,Z1381⟩,⟨Z2165,Z6182,Z2165,Z2165⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7412 u16 16) u80 80),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7522,(R u1 Z42 1)⟩,⟨Z927,(R Z4560 u103 103),Z927,Z927⟩,⟨(R u93 Z1527 93),Z5438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u46 46),Z6550,(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨(R u1 Z200 1),Z3725,(R Z7744 u104 104),(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),(R Z4971 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z6842,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z480,Z4087,Z480,Z480⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5112 u60 60) u124 124),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1943,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1943,Z1943⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7197 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z595,Z4343,Z595,Z595⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨Z2188,(R Z6262 u104 104),Z2188,Z2188⟩,⟨(R u127 Z3242 127),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R Z7589 u104 104),(R u1 Z89 1)⟩,⟨Z970,Z4613,Z970,Z970⟩,⟨(R u29 Z1565 29),(R Z5473 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z6630,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3773,Z7776,Z282⟩,⟨Z1111,(R (R Z5018 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1818,(R (R Z5650 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6868,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z504,Z4138,Z504,Z504⟩,⟨Z1316,(R (R Z5145 u60 60) u124 124),Z1316,Z1316⟩,⟨(R Z1976 u104 104),(R Z5999 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2895 49),Z7259,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4388,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1441,(R (R Z5295 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2253,(R (R Z6315 u16 16) u80 80),Z2253,Z2253⟩,⟨(R u120 Z3305 120),(R (R Z7446 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),(R (R Z4460 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1473 29),Z5358,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z139,Z3619,(R Z7651 u88 88),Z139⟩,⟨Z998,Z4906,Z998,Z998⟩,⟨(R Z1632 u16 16),Z5527,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2518 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3847,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1151,Z5066,Z1151,Z1151⟩,⟨Z1838,(R (R Z5714 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2734,Z6987,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z545 107),Z4246,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1355,(R (R Z5205 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6118,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R Z2996 u124 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,Z7490,(R u65 Z29 65)⟩,⟨Z883,Z4526,Z883,Z883⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5415 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2363 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3679,(R Z7707 u104 104),(R u72 Z179 72)⟩,⟨Z1024,Z4952,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6815,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u88 88),Z5093,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1871,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1871,Z1871⟩,⟨(R u120 Z2775 120),(R Z7107 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z573,Z4318,Z573,Z573⟩,⟨Z1385,Z5233,Z1385,Z1385⟩,⟨Z2174,Z6198,Z2174,Z2174⟩,⟨Z3158,(R (R Z7417 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7532,(R u65 Z62 65)⟩,⟨Z933,(R (R Z4580 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1531 93),(R Z5446 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6566,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,Z7749,(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z4977,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,Z5618,Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z6848 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z489,Z4094,Z489,Z489⟩,⟨(R u29 Z1267 29),(R Z5119 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1949 u46 46),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7201 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z605,(R (R Z4358 u60 60) u124 124),Z605,Z605⟩,⟨Z1415,Z5263,Z1415,Z1415⟩,⟨(R u107 Z2223 107),(R (R Z6294 u16 16) u80 80),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R Z7611 u104 104),(R u1 Z99 1)⟩,⟨Z981,(R Z4621 u103 103),Z981,Z981⟩,⟨(R u93 Z1582 93),(R Z5481 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2501 49),Z6658,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3797,Z7786,(R u72 Z286 72)⟩,⟨Z1120,(R Z5031 u103 103),Z1120,Z1120⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R Z2651 u56 56),Z6875,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z508,(R (R Z4179 u60 60) u124 124),Z508,Z508⟩,⟨Z1323,Z5155,Z1323,Z1323⟩,⟨Z1996,(R (R Z6042 u16 16) u80 80),Z1996,Z1996⟩,⟨(R Z2942 u125 125),Z7275,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z671,(R (R Z4409 u60 60) u124 124),Z671,Z671⟩,⟨Z1447,(R (R Z5310 u60 60) u124 124),Z1447,Z1447⟩,⟨(R (R Z2266 u43 43) u60 60),(R (R Z6326 u16 16) u80 80),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨Z3319,(R (R Z7450 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R (R Z7472 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z771 u80 80),(R Z4484 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1479 29),Z5371,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3635,(R Z7672 u88 88),(R Z163 u8 8)⟩,⟨Z1002,Z4910,Z1002,Z1002⟩,⟨(R Z1654 u88 88),(R Z5534 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3856,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1158,Z5075,Z1158,Z1158⟩,⟨Z1852,(R (R Z5722 u60 60) u124 124),Z1852,Z1852⟩,⟨(R Z2755 u56 56),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z550,Z4260,Z550,Z550⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨Z2146,(R Z6138 u104 104),Z2146,Z2146⟩,⟨(R (R (R Z3020 u43 43) u60 60) u63 63),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R (R Z3020 u43 43) u60 60) u63 63),(R (R (R Z3020 u43 43) u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7498,(R u65 Z34 65)⟩,⟨Z907,(R (R Z4542 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1503 29),(R Z5423 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),Z6498,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z183,Z3688,(R Z7733 u104 104),Z183⟩,⟨Z1031,Z4957,Z1031,Z1031⟩,⟨Z1734,(R (R Z5584 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2555 113),(R Z6828 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,⟨(R Z1199 u88 88),Z5100,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5791 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R (R Z7189 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z580,Z4330,Z580,Z580⟩,⟨Z1395,Z5242,Z1395,Z1395⟩,⟨Z2179,Z6218,Z2179,Z2179⟩,⟨(R Z3182 u46 46),(R (R Z7421 u16 16) u80 80),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7556,(R u65 Z66 65)⟩,⟨Z953,(R Z4590 u103 103),Z953,Z953⟩,⟨(R u93 Z1535 93),Z5457,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6582,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z255,Z3758,Z7758,Z255⟩,⟨Z1095,Z4991,Z1095,Z1095⟩,⟨(R Z1786 u43 43),(R Z5625 u103 103),(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u113 Z2603 113),Z6853,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z496,(R (R Z4112 u60 60) u124 124),Z496,Z496⟩,⟨(R u93 Z1287 93),Z5129,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨(R u120 Z2868 120),Z7239,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4363,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1421,Z5275,Z1421,Z1421⟩,⟨(R u107 Z2231 107),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z3280,(R (R Z7438 u16 16) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,Z7622,(R u1 Z103 1)⟩,⟨Z985,(R Z4643 u103 103),Z985,Z985⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5491 u60 60) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),Z6726,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3811,(R Z7802 u104 104),Z291⟩,⟨Z1138,(R (R Z5039 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1826,(R Z5672 u103 103),Z1826,Z1826⟩,⟨(R u120 Z2660 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨Z1330,Z5163,Z1330,Z1330⟩,⟨Z2031,Z6058,Z2031,Z2031⟩,⟨(R Z2968 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z696 u46 46),Z4414,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1456,(R (R Z5324 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u107 Z2272 107),(R (R Z6339 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R (R Z7454 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R Z7478 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4503 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z5385,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6430,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R Z167 u8 8),Z3644,Z7688,(R Z167 u8 8)⟩,⟨Z1006,Z4919,Z1006,Z1006⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5551 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3868,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1170,Z5081,Z1170,Z1170⟩,⟨Z1859,(R Z5730 u103 103),Z1859,Z1859⟩,⟨(R u120 Z2762 120),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4282 u103 103),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨Z2156,Z6170,Z2156,Z2156⟩,⟨(R u127 Z3038 127),(R (R Z7408 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z7506 u88 88),(R u1 Z38 1)⟩,⟨Z922,Z4547,Z922,Z922⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2440,Z6534,Z2440,Z2440⟩⟩,⟨⟨Z187,Z3707,Z7740,Z187⟩,⟨(R Z1038 u88 88),(R (R Z4963 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1749,Z5599,Z1749,Z1749⟩,⟨Z2574,Z6838,Z2574,Z2574⟩⟩,⟨⟨Z475,Z4074,Z475,Z475⟩,⟨Z1212,Z5105,Z1212,Z1212⟩,⟨Z1934,(R (R Z5808 u60 60) u124 124),Z1934,Z1934⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7193 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z588 u16 16),Z4336,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,(R Z5250 u103 103),Z1407,Z1407⟩,⟨Z2184,Z6242,Z2184,Z2184⟩,⟨(R Z3206 u125 125),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R Z7575 u88 88),(R u65 Z70 65)⟩,⟨Z960,(R (R Z4609 u60 60) u124 124),Z960,Z960⟩,⟨(R u29 Z1554 29),Z5464,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R Z6606 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3763,(R Z7770 u104 104),(R Z273 u8 8)⟩,⟨Z1101,Z5003,Z1101,Z1101⟩,⟨(R Z1791 u43 43),(R (R Z5635 u60 60) u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2613 113),(R Z6858 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z500,Z4128,Z500,Z500⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R Z1972 u104 104),Z5978,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7249 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4374,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1430,(R Z5285 u103 103),Z1430,Z1430⟩,⟨(R (R u107 Z2238 107) u111 111),(R (R Z6309 u16 16) u80 80),(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7442 u16 16) u80 80),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z7637 u88 88),(R u65 Z117 65)⟩,⟨Z990,Z4666,Z990,Z990⟩,⟨Z1606,Z5509,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6754,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3821,(R Z7817 u104 104),Z300⟩,⟨(R Z1142 u88 88),Z5058,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1830,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1830,Z1830⟩,⟨(R u120 Z2673 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z535 u43 43),Z4220,(R Z535 u43 43),(R Z535 u43 43)⟩,⟨Z1344,(R (R Z5175 u60 60) u124 124),Z1344,Z1344⟩,⟨(R (R Z2053 u8 8) u56 56),Z6074,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2982,(R (R Z7305 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z718 u80 80),Z4430,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1463 u124 124),Z5335,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2279,Z6350,Z2279,Z2279⟩,⟨Z3339,(R (R Z7458 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z6 1)⟩,⟨Z724,Z4442,Z724,Z724⟩,⟨(R u29 Z1470 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6378,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3615,(R (R Z7644 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z995,(R (R Z4722 u60 60) u124 124),Z995,Z995⟩,⟨(R Z1629 u16 16),Z5519,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3842,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1147 u88 88),Z5063,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1835,(R (R Z5705 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2714 113),(R Z6971 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4242 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1351,Z5198,Z1351,Z1351⟩,⟨(R u109 Z2115 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),Z7383,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3434,(R (R Z7486 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4515,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z6450 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z176,Z3674,Z7696,Z176⟩,⟨Z1018,Z4939,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5559 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6805,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3877,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1191,Z5089,Z1191,Z1191⟩,⟨(R Z1867 u104 104),Z5745,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2772 120),(R (R Z7081 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z567,Z4306,Z567,Z567⟩,⟨Z1382,Z5228,Z1382,Z1382⟩,⟨Z2166,(R Z6186 u88 88),Z2166,Z2166⟩,⟨(R u107 Z3045 107),(R (R Z7413 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7524,(R u1 Z43 1)⟩,⟨Z930,Z4562,Z930,Z930⟩,⟨(R u93 Z1528 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6554,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R Z7745 u104 104),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z4972,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,(R Z5609 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6843,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z483,Z4088,Z483,Z483⟩,⟨Z1254,Z5113,Z1254,Z1254⟩,⟨(R Z1945 u46 46),(R Z5821 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2817 120),(R (R Z7198 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨(R u107 Z2217 107),Z6270,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u127 Z3246 127),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,Z7590,(R u1 Z90 1)⟩,⟨Z971,Z4614,Z971,Z971⟩,⟨(R u29 Z1567 29),Z5476,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6638,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z283,Z3793,Z7779,Z283⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z1819,Z5654,Z1819,Z1819⟩,⟨Z2628,Z6869,Z2628,Z2628⟩⟩,⟨⟨Z505,Z4154,Z505,Z505⟩,⟨Z1317,Z5146,Z1317,Z1317⟩,⟨Z1983,Z6010,Z1983,Z1983⟩,⟨(R u49 Z2902 49),(R Z7265 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4390 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1442,Z5296,Z1442,Z1442⟩,⟨Z2255,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2255,Z2255⟩,⟨(R u120 Z3310 120),(R (R Z7447 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R (R (R Z7467 u16 16) u80 80) u104 104),(R u1 Z11 1)⟩,⟨(R Z748 u16 16),Z4462,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6390,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨Z141,Z3620,(R Z7659 u88 88),Z141⟩,⟨Z999,Z4907,Z999,Z999⟩,⟨Z1639,(R (R Z5529 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3850,Z340,Z340⟩,⟨Z1152,Z5068,Z1152,Z1152⟩,⟨Z1846,Z5715,Z1846,Z1846⟩,⟨Z2743,Z7022,Z2743,Z2743⟩⟩,⟨⟨Z546,Z4254,Z546,Z546⟩,⟨Z1356,Z5208,Z1356,Z1356⟩,⟨Z2136,(R Z6122 u88 88),Z2136,Z2136⟩,⟨Z2997,(R (R Z7400 u16 16) u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,Z7495,(R u65 Z30 65)⟩,⟨Z894,Z4527,Z894,Z894⟩,⟨Z1500,Z5418,Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R Z6470 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3680,(R Z7709 u104 104),(R u72 Z180 72)⟩,⟨Z1025,Z4953,Z1025,Z1025⟩,⟨Z1712,(R (R Z5569 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6817,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1196 u88 88),(R Z5094 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5771 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2776 120),Z7136,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z574,Z4320,Z574,Z574⟩,⟨Z1388,Z5236,Z1388,Z1388⟩,⟨Z2175,(R Z6202 u104 104),Z2175,Z2175⟩,⟨Z3169,(R (R Z7418 u16 16) u80 80),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7549,(R u65 Z63 65)⟩,⟨Z934,Z4582,Z934,Z934⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z6567,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z233 65),Z3739,Z7750,(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4986,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,Z5620,Z1762,Z1762⟩,⟨(R u49 Z2590 49),Z6849,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,Z4095,Z491,Z491⟩,⟨Z1278,Z5122,Z1278,Z1278⟩,⟨(R Z1950 u46 46),(R (R Z5844 u60 60) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u127 Z2828 127),(R Z7227 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z606,(R (R Z4359 u60 60) u124 124),Z606,Z606⟩,⟨Z1416,(R (R Z5265 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u107 Z2224 107),(R (R Z6295 u16 16) u80 80),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7615,(R u1 Z100 1)⟩,⟨Z982,(R Z4623 u103 103),Z982,Z982⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5483 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2502 49),Z6662,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3799,(R Z7797 u104 104),(R u72 Z287 72)⟩,⟨Z1127,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1127,Z1127⟩,⟨Z1823,(R (R Z5660 u60 60) u124 124),Z1823,Z1823⟩,⟨(R Z2652 u60 60),Z6880,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z509,(R (R Z4180 u60 60) u124 124),Z509,Z509⟩,⟨Z1327,(R Z5157 u103 103),Z1327,Z1327⟩,⟨Z1998,Z6046,Z1998,Z1998⟩,⟨Z2946,Z7278,Z2946,Z2946⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4410 u60 60) u124 124),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1450,Z5313,Z1450,Z1450⟩,⟨(R (R Z2267 u43 43) u60 60),(R (R Z6330 u16 16) u80 80),(R (R Z2267 u43 43) u60 60),(R (R Z2267 u43 43) u60 60)⟩,⟨Z3320,(R (R Z7451 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R (R Z7473 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4486,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1483 29),Z5373,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z6418 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3639,(R Z7673 u88 88),(R Z164 u8 8)⟩,⟨Z1003,(R Z4913 u103 103),Z1003,Z1003⟩,⟨(R Z1655 u80 80),Z5537,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3857,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1160,Z5078,Z1160,Z1160⟩,⟨Z1853,Z5723,Z1853,Z1853⟩,⟨(R Z2757 u56 56),(R (R Z7071 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4262,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,Z5213,Z1360,Z1360⟩,⟨Z2150,Z6146,Z2150,Z2150⟩,⟨(R (R Z3023 u43 43) u60 60),(R (R Z7404 u16 16) u80 80),(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7500,Z35⟩,⟨Z908,(R (R Z4543 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),(R Z6502 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3689,Z7734,(R u72 Z184 72)⟩,⟨Z1035,(R Z4958 u103 103),Z1035,Z1035⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6829,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z466,Z4066,Z466,Z466⟩,⟨Z1202,Z5102,Z1202,Z1202⟩,⟨(R u109 Z1917 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z581,Z4331,Z581,Z581⟩,⟨Z1396,(R (R Z5244 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2180,(R (R Z6234 u16 16) u80 80),Z2180,Z2180⟩,⟨(R Z3183 u46 46),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R Z7567 u88 88),(R u65 Z67 65)⟩,⟨Z954,Z4594,Z954,Z954⟩,⟨(R u93 Z1536 93),Z5459,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6590,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z264,Z3759,Z7765,Z264⟩,⟨Z1096,Z4995,Z1096,Z1096⟩,⟨(R Z1787 u43 43),(R Z5627 u103 103),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u113 Z2604 113),Z6855,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,⟨(R u93 Z1292 93),Z5133,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,(R (R Z5970 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 Z2871 120),(R Z7240 u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4364,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,(R Z5277 u103 103),Z1424,Z1424⟩,⟨(R u107 Z2235 107),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,(R Z7633 u88 88),(R u1 Z104 1)⟩,⟨Z986,(R (R Z4662 u60 60) u124 124),Z986,Z986⟩,⟨(R u93 Z1593 93),Z5492,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6743,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3813,(R Z7803 u104 104),Z292⟩,⟨Z1139,Z5040,Z1139,Z1139⟩,⟨Z1827,Z5675,Z1827,Z1827⟩,⟨(R u120 Z2661 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z518,Z4210,Z518,Z518⟩,⟨Z1335,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1335,Z1335⟩,⟨Z2032,Z6062,Z2032,Z2032⟩,⟨(R Z2970 u60 60),(R (R Z7298 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z714,Z4416,Z714,Z714⟩,⟨Z1460,Z5330,Z1460,Z1460⟩,⟨(R u107 Z2273 107),(R (R Z6342 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,(R (R Z7455 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R Z7480 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4504 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6434,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3645,(R Z7689 u104 104),(R u72 Z172 72)⟩,⟨Z1007,Z4926,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5552,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3873,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1172,Z5083,Z1172,Z1172⟩,⟨Z1860,Z5733,Z1860,Z1860⟩,⟨(R u120 Z2763 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4284 u103 103),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1370,(R (R Z5219 u60 60) u124 124),Z1370,Z1370⟩,⟨(R Z2158 u46 46),(R (R Z6173 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u107 Z3041 107),(R (R Z7409 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R Z7509 u88 88),(R u1 Z39 1)⟩,⟨Z923,Z4555,Z923,Z923⟩,⟨(R u29 Z1508 29),Z5433,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2441,(R Z6538 u104 104),Z2441,Z2441⟩⟩,⟨⟨Z191,Z3708,(R Z7741 u104 104),Z191⟩,⟨(R Z1040 u88 88),Z4964,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1750,(R Z5600 u103 103),Z1750,Z1750⟩,⟨Z2575,Z6839,Z2575,Z2575⟩⟩,⟨⟨Z476,Z4078,Z476,Z476⟩,⟨(R Z1223 u56 56),Z5106,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1936,Z5809,Z1936,Z1936⟩,⟨(R Z2810 u56 56),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4338 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,Z5251,Z1408,Z1408⟩,⟨Z2185,(R Z6246 u88 88),Z2185,Z2185⟩,⟨(R Z3207 u125 125),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R Z7577 u88 88),(R u65 Z71 65)⟩,⟨Z967,(R (R Z4610 u60 60) u124 124),Z967,Z967⟩,⟨(R u29 Z1555 29),(R Z5465 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),(R Z6610 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3764,(R Z7771 u104 104),(R u72 Z275 72)⟩,⟨Z1105,(R Z5004 u103 103),Z1105,Z1105⟩,⟨(R u107 Z1799 107),Z5636,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2614 113),(R Z6860 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z501,Z4130,Z501,Z501⟩,⟨Z1309,(R Z5140 u103 103),Z1309,Z1309⟩,⟨(R Z1973 u104 104),(R Z5982 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z7251,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4378,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1437 u60 60),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u107 Z2240 107) u111 111),(R (R Z6310 u16 16) u80 80),(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z7443 u16 16) u80 80),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R Z7638 u88 88),(R u65 Z118 65)⟩,⟨Z991,Z4668,Z991,Z991⟩,⟨Z1619,Z5512,Z1619,Z1619⟩,⟨(R u113 Z2511 113),(R Z6756 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3823,Z7822,Z314⟩,⟨(R Z1143 u88 88),Z5059,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1831,(R (R Z5690 u60 60) u124 124),Z1831,Z1831⟩,⟨(R Z2678 u124 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z536 u43 43),(R Z4223 u103 103),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1347,(R (R Z5184 u60 60) u124 124),Z1347,Z1347⟩,⟨(R (R Z2054 u8 8) u56 56),Z6078,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2989,(R (R Z7306 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z719 u80 80),Z4432,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5337 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2281,(R Z6354 u88 88),Z2281,Z2281⟩,⟨Z3351,(R (R Z7459 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z7 1)⟩,⟨(R Z745 u16 16),(R (R Z4458 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1471 29),Z5350,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z6382,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3616,(R Z7645 u88 88),(R u65 Z129 65)⟩,⟨Z996,(R (R Z4723 u60 60) u124 124),Z996,Z996⟩,⟨(R Z1630 u16 16),Z5523,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2516 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3843,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1148,Z5064,Z1148,Z1148⟩,⟨Z1836,Z5708,Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z6982,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z543,(R (R Z4243 u60 60) u124 124),Z543,Z543⟩,⟨Z1353,(R Z5200 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R (R Z6111 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),Z7387,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R (R Z7488 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),(R Z6454 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z177,Z3675,(R Z7697 u104 104),Z177⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6807,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,Z5090,Z1192,Z1192⟩,⟨(R Z1869 u104 104),(R (R Z5750 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2773 120),Z7082,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z568,Z4308,Z568,Z568⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨Z2170,Z6190,Z2170,Z2170⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7528,(R u1 Z44 1)⟩,⟨Z931,(R (R Z4578 u60 60) u124 124),Z931,Z931⟩,⟨(R u93 Z1529 93),Z5441,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u46 46),Z6557,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R Z7747 u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z4974,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,(R (R Z5614 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2587 49),Z6845,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z486,(R Z4091 u103 103),Z486,Z486⟩,⟨(R u29 Z1255 29),Z5116,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1946 u46 46),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7199 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z600,Z4352,Z600,Z600⟩,⟨Z1413,(R Z5260 u103 103),Z1413,Z1413⟩,⟨(R u107 Z2218 107),Z6278,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z7594,(R u1 Z91 1)⟩,⟨Z979,Z4615,Z979,Z979⟩,⟨(R u93 Z1580 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z6651,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3794,Z7781,(R u72 Z284 72)⟩,⟨Z1116,(R Z5021 u103 103),Z1116,Z1116⟩,⟨Z1820,(R Z5655 u103 103),Z1820,Z1820⟩,⟨(R (R Z2649 u56 56) u60 60),Z6873,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z506,Z4162,Z506,Z506⟩,⟨Z1321,(R Z5149 u103 103),Z1321,Z1321⟩,⟨Z1984,Z6030,Z1984,Z1984⟩,⟨(R u113 Z2921 113),(R Z7266 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4392 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,(R (R Z5304 u60 60) u124 124),Z1444,Z1444⟩,⟨Z2257,(R (R Z6322 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3317,(R (R Z7448 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R (R Z7468 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z750,Z4463,Z750,Z750⟩,⟨(R u29 Z1476 29),Z5368,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R Z6402 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z161,Z3632,(R (R Z7660 u88 88) u104 104),Z161⟩,⟨Z1000,Z4908,Z1000,Z1000⟩,⟨Z1645,Z5530,Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3852,Z343,Z343⟩,⟨Z1154,(R (R Z5070 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1847,(R Z5717 u103 103),Z1847,Z1847⟩,⟨Z2752,Z7026,Z2752,Z2752⟩⟩,⟨⟨(R u107 Z547 107),Z4256,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1357,Z5209,Z1357,Z1357⟩,⟨Z2138,Z6130,Z2138,Z2138⟩,⟨(R Z2998 u124 124),(R (R Z7401 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z7496,(R u65 Z31 65)⟩,⟨Z905,Z4534,Z905,Z905⟩,⟨(R u29 Z1501 29),Z5419,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),(R Z6474 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z181,Z3682,(R Z7711 u104 104),Z181⟩,⟨Z1029,Z4954,Z1029,Z1029⟩,⟨Z1723,(R (R Z5578 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R Z6818 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1197 u88 88),Z5095,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1885 45),(R (R Z5780 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2777,(R Z7180 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z575,Z4326,Z575,Z575⟩,⟨Z1391,Z5238,Z1391,Z1391⟩,⟨Z2176,Z6206,Z2176,Z2176⟩,⟨Z3180,(R (R Z7419 u16 16) u80 80),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,Z7552,(R u65 Z64 65)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨(R u93 Z1533 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6570 u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z244,Z3741,Z7751,Z244⟩,⟨(R u93 Z1088 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1763,(R (R Z5622 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2591 49),Z6850,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,(R (R Z4110 u60 60) u124 124),Z492,Z492⟩,⟨(R u93 Z1281 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,(R (R Z5850 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u127 Z2831 127),(R Z7237 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z607,(R (R Z4360 u60 60) u124 124),Z607,Z607⟩,⟨Z1418,Z5266,Z1418,Z1418⟩,⟨(R u107 Z2225 107),(R (R Z6298 u16 16) u80 80),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7618,(R u1 Z101 1)⟩,⟨Z983,(R (R (R Z4639 u60 60) u103 103) u124 124),Z983,Z983⟩,⟨(R u93 Z1590 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2504 49),Z6670,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3800,(R Z7799 u104 104),(R u72 Z288 72)⟩,⟨Z1128,(R Z5034 u103 103),Z1128,Z1128⟩,⟨Z1824,Z5661,Z1824,Z1824⟩,⟨(R (R Z2653 u56 56) u60 60),Z6882,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z510,Z4195,Z510,Z510⟩,⟨Z1328,Z5158,Z1328,Z1328⟩,⟨Z1999,Z6050,Z1999,Z1999⟩,⟨Z2952,Z7282,Z2952,Z2952⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4411 u60 60) u124 124),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1451,(R Z5319 u103 103),Z1451,Z1451⟩,⟨(R u107 Z2269 107),(R (R Z6334 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R (R Z7452 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R Z7476 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4487,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1484 93),(R Z5374 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6422,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z165,Z3641,(R Z7675 u88 88),Z165⟩,⟨Z1004,Z4916,Z1004,Z1004⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5539 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3861,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1167,Z5079,Z1167,Z1167⟩,⟨Z1854,(R Z5727 u103 103),Z1854,Z1854⟩,⟨(R Z2758 u56 56),(R (R Z7072 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4276,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1362,(R Z5214 u103 103),Z1362,Z1362⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨(R (R Z3025 u43 43) u63 63),(R (R Z7405 u16 16) u80 80),(R (R Z3025 u43 43) u63 63),(R (R Z3025 u43 43) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R Z7501 u88 88),(R u1 Z36 1)⟩,⟨Z920,(R (R Z4544 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1505 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),Z6510,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3690,Z7735,(R u72 Z185 72)⟩,⟨(R Z1036 u88 88),Z4959,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1736,(R (R Z5595 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6830,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,⟨Z1203,Z5103,Z1203,Z1203⟩,⟨(R Z1920 u103 103),(R Z5794 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,(R (R Z7191 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z585,Z4332,Z585,Z585⟩,⟨Z1400,Z5245,Z1400,Z1400⟩,⟨Z2182,(R (R Z6235 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3195,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,(R Z7569 u88 88),(R u65 Z68 65)⟩,⟨Z957,Z4595,Z957,Z957⟩,⟨Z1552,(R (R Z5461 u60 60) u124 124),Z1552,Z1552⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6594,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z267,Z3761,Z7768,Z267⟩,⟨Z1098,Z4997,Z1098,Z1098⟩,⟨Z1788,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2605 113),(R Z6856 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z498,Z4115,Z498,Z498⟩,⟨(R u93 Z1293 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,(R (R Z5971 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2877 120),Z7245,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4370,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z5280,Z1425,Z1425⟩,⟨(R (R u107 Z2236 107) u111 111),(R (R Z6306 u16 16) u80 80),(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨(R u127 Z3293 127),(R (R Z7440 u16 16) u80 80),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R Z7634 u88 88),(R u65 Z115 65)⟩,⟨Z988,(R (R Z4663 u60 60) u124 124),Z988,Z988⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5500 u60 60) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2508 113),Z6747,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3816,(R Z7807 u104 104),Z293⟩,⟨Z1140,(R (R Z5048 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1828,(R (R Z5677 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u120 Z2666 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z524,Z4211,Z524,Z524⟩,⟨Z1341,(R Z5170 u103 103),Z1341,Z1341⟩,⟨Z2035,Z6066,Z2035,Z2035⟩,⟨Z2978,(R (R Z7302 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z715,Z4422,Z715,Z715⟩,⟨(R Z1461 u124 124),Z5331,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u107 Z2275 107),(R (R Z6343 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3335,(R (R Z7456 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,(R (R Z7481 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4506,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),Z5388,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6438,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3649,Z7690,(R u72 Z173 72)⟩,⟨Z1008,Z4932,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6795,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3874,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1174,(R (R Z5085 u60 60) u124 124),Z1174,Z1174⟩,⟨Z1864,(R (R Z5735 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u120 Z2764 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4288,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R Z2159 u46 46),(R (R Z6174 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7410 u16 16) u80 80),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R Z7511 u88 88),(R u1 Z40 1)⟩,⟨Z925,Z4556,Z925,Z925⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2443,Z6542,Z2443,Z2443⟩⟩,⟨⟨Z194,Z3710,(R Z7742 u104 104),Z194⟩,⟨(R Z1041 u88 88),Z4967,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1751,Z5603,Z1751,Z1751⟩,⟨(R u49 Z2576 49),(R Z6840 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5107 u103 103),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1937,(R (R Z5814 u60 60) u124 124),Z1937,Z1937⟩,⟨(R (R Z2811 u56 56) u63 63),(R (R Z7195 u16 16) u80 80),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z593,(R Z4340 u103 103),Z593,Z593⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨Z2186,Z6254,Z2186,Z2186⟩,⟨(R Z3208 u125 125),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨Z87,Z3542,Z7582,Z87⟩,⟨Z968,(R (R Z4611 u60 60) u124 124),Z968,Z968⟩,⟨(R u29 Z1556 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R Z6614 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3765,(R Z7773 u104 104),(R u72 Z276 72)⟩,⟨Z1107,Z5007,Z1107,Z1107⟩,⟨(R u107 Z1800 107),(R (R Z5644 u60 60) u124 124),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2615 113),(R Z6862 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,⟨Z1310,Z5141,Z1310,Z1310⟩,⟨(R Z1974 u104 104),Z5990,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z7256,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4382,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1439 u60 60),(R Z5290 u103 103),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6311 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 Z3300 127),(R (R Z7444 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R Z7639 u88 88),(R u65 Z125 65)⟩,⟨Z992,(R (R Z4698 u60 60) u124 124),Z992,Z992⟩,⟨Z1624,(R Z5513 u103 103),Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z6769,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3824,Z7842,Z320⟩,⟨(R Z1144 u88 88),Z5060,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1832,Z5691,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z537 u43 43),(R Z4224 u103 103),(R Z537 u43 43),(R Z537 u43 43)⟩,⟨Z1348,(R (R Z5190 u60 60) u124 124),Z1348,Z1348⟩,⟨(R (R Z2055 u8 8) u56 56),Z6082,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2990,Z7359,Z2990,Z2990⟩⟩,⟨⟨(R Z720 u80 80),Z4434,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1465 u124 124),Z5342,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2283,Z6358,Z2283,Z2283⟩,⟨Z3352,(R (R Z7460 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33461 ok33461)
