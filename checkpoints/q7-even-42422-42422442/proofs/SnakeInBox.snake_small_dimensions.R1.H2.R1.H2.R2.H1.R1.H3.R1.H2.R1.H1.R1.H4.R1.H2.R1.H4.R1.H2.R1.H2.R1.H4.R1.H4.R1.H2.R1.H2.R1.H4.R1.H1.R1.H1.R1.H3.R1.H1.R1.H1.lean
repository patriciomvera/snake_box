import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700960) (lf 57349) (lf 57349)) (node (lf 1044936279962452104) (lf 131954281152576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758931085) (lf 1130538756333289492) (lf 13758931085) (lf 13758931085)) (node (lf 136904835899561) (lf 129754720993336) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9740205152083120300036) (lf 3375425) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1098979476296319140) (lf 123157382692916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307415701) (lf 1130522266074546232) (lf 119311307415701) (lf 119311307415701)) (lf 16175194287)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 1564827) (lf 9298059825442386935848) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 7969741112153366380552) (lf 1810643) (lf 1810643)) (lf 9298276040563618513108)) (node (node (lf 10773132750418941878276) (lf 109961766567966) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 954875284611965060) (lf 9298239987019668127816) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 133056612319460) (lf 7305658333195195957270) (lf 133056612319460) (lf 133056612319460)) (lf 141303956283625))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 131955623329876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 11007123492) (lf 14966907023) (lf 14966907023)) (node (lf 16040943819) (lf 134154915053656) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 131955623329876) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1130538759554515012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303419363565)) (node (node (lf 98966046916740) (lf 92368640737296) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592311) (lf 7822284272944942678060) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 1153022668803866632) (lf 6510321741) (lf 6510321741)) (lf 113038991888536552793096246)) (node (node (lf 1026915284316102788) (lf 131952670539816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15503777927) (lf 1130494775062216712) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 101166076067876) (lf 16443613413) (lf 16443613413)) (lf 1040507))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 92369580261406) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101173905) (lf 891803996086911014) (lf 15101173905) (lf 15101173905)) (node (lf 139104127639725) (lf 7969885260326791331908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204107) (lf 3473761) (lf 17043571204107) (lf 17043571204107)) (node (lf 66524279136309) (lf 6641602578033813061672) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 1130538760896692312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577880243)) (node (node (lf 819742003734659206) (lf 138548129792016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 7896107282434980642868) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 118756651761676) (lf 8523603999) (lf 8523603999)) (lf 135805189939383)) (node (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 738675560435449868) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 7969885242734605287460) (lf 7986798631) (lf 7986798631)) (lf 1139548161054703836))) (node (node (node (lf 10134610055) (lf 3309863) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 117659019165736) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 14496784472) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 1153055658313941062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745353871) (lf 3211631) (lf 11745353871) (lf 11745353871)) (node (lf 136901614297257) (lf 7379508369780556333096) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311441764553) (lf 140753998405750) (lf 119311441764553) (lf 119311441764553)) (lf 139104933028083)) (node (node (lf 10671546511) (lf 1572928) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 9298122883533751631926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 1153012773601722382) (lf 1843421) (lf 1843421)) (lf 66528305946681)) (node (node (lf 57728185999369) (lf 139650057355316) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 1130537656418992142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 17181229094) (lf 66528037642313) (lf 66528037642313)) (lf 141304359002337)))) (node (node (node (node (lf 1106053) (lf 9482770504547611443392) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 112163608428616) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 10403102742) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 127556503011396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 756683911430455428) (lf 3506497) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130537659237564472) (lf 134704470204565) (lf 134704470204565)) (lf 17114718439)) (node (node (lf 5570224147) (lf 3391869) (lf 5570224147) (lf 5570224147)) (node (lf 2056371) (lf 8855401018067335692328) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 101164197019656) (lf 1827027) (lf 1827027)) (lf 9298262528114529304756)) (node (node (lf 10773348927599370608644) (lf 131951999451166) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1630279) (lf 9298113888429124780108) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 17181098006) (lf 7047258181) (lf 7047258181)) (lf 136905641238713))) (node (node (node (lf 4630683653) (lf 3178761) (lf 4630683653) (lf 4630683653)) (node (lf 95119165653132) (lf 131955757547606) (lf 95119165653132) (lf 95119165653132)) (node (lf 1843405) (lf 1130511269615927332) (lf 1843405) (lf 1843405)) (node (lf 68727060930667) (lf 17181802604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1044943975603830854) (lf 122610110881943) (lf 122610110881943)) (lf 17248952559)) (node (node (lf 116560313360516) (lf 105562780467216) (lf 116560313360516) (lf 116560313360516)) (node (lf 4228309039) (lf 8855355984270085161004) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1153029265873731592) (lf 8389369933) (lf 8389369933)) (lf 140204444672231)) (node (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 1130511267736879112) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 17181212708) (lf 16443547813) (lf 16443547813)) (lf 2056427))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 116558836432926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174882961) (lf 1130531060959739942) (lf 16174882961) (lf 16174882961)) (node (lf 139104396091597) (lf 8560262135479863541828) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448981879698046982) (lf 3162467) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737953542185) (lf 7895981175048344272936) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 140754334449752) (lf 48934106603593) (lf 48934106603593)) (lf 68727597867123)) (node (node (lf 963870386419851398) (lf 9371702673355143708688) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 9298059832039456702516) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1153022669072302092) (lf 17114587351) (lf 17114587351)) (lf 9150697582724241866934)) (node (node (lf 1035927981128999046) (lf 123156980039726) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906183) (lf 972862741059141644) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 8707836070477622345764) (lf 15638257863) (lf 15638257863)) (lf 14093884496544902398014))) (node (node (node (lf 13355901063) (lf 3457325) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 15838961772) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 1153056759033544792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 149534722342924) (lf 3457393) (lf 149534722342924) (lf 149534722342924)) (node (lf 136902151184553) (lf 8855247895680004816936) (lf 136902151184553) (lf 136902151184553)) (node (lf 136903762026697) (lf 6125057697579801018376) (lf 136903762026697) (lf 136903762026697)) (lf 139104664576181)) (node (node (lf 12953313425) (lf 1753174) (lf 12953313425) (lf 12953313425)) (node (lf 11953940565910847266820) (lf 8265060184905422045248) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17248821465) (lf 118756785979406) (lf 17248821465) (lf 17248821465)) (lf 13872496543863466033208)) (node (node (lf 101716168335497) (lf 116560447045686) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 747682760227078164) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 9002839861568947552294) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 141304358969537)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 136352864600136) (lf 15771984011) (lf 15771984011)) (node (lf 1663119) (lf 1130512368188047382) (lf 1663119) (lf 1663119)) (node (lf 8855486620552901755048) (lf 118760544075846) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812294115631238) (lf 3195205) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 65424633159703) (lf 131954818023496) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 1130512371275055172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9372026984762366017710)) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372394033306) (lf 7084360466799689891884) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1728715) (lf 127552476479496) (lf 1728715) (lf 1728715)) (lf 69827109511271)) (node (node (lf 99517145063557) (lf 95668786282536) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504451858438) (lf 9150666041026793046100) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315693605) (lf 1153056754604359702) (lf 7315693605) (lf 7315693605)) (lf 141303956054201))) (node (node (node (lf 11074084997) (lf 3162383) (lf 11074084997) (lf 11074084997)) (node (lf 129753983254668) (lf 131956428636256) (lf 129753983254668) (lf 129753983254668)) (node (lf 1974473) (lf 1130522264732368932) (lf 1974473) (lf 1974473)) (node (lf 68727060930637) (lf 7305793459875714990136) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 3211609) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 6641584558137745408030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1130537660177088582) (lf 135804116164807) (lf 135804116164807)) (lf 17248952553)) (node (node (lf 84023517546408279781031942) (lf 131951059927056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523341871) (lf 7379517383576880857140) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 8560262102494514708488) (lf 16980353237) (lf 16980353237)) (lf 136905775440055)) (node (node (lf 10847144912193109417990) (lf 116559775957036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 1130533257969762312) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 8560118002699601379364) (lf 7449944167) (lf 7449944167)) (lf 14020088513050675216444))) (node (node (node (lf 4764852231) (lf 3195173) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 1130538757541249062) (lf 5704933395) (lf 5704933395)) (node (lf 139104127590573) (lf 1153040265016705092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938927759) (lf 3178857) (lf 96217938927759) (lf 96217938927759)) (node (lf 94300641436780481776877608) (lf 6715398561528040243240) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 53332287332425) (lf 1130538761970434152) (lf 53332287332425) (lf 53332287332425)) (lf 68727597867061)) (node (node (lf 1269899) (lf 9150485859658302554128) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 9150548929844295155764) (lf 175926223028280) (lf 175926223028280)) (node (lf 17114587295) (lf 81373390077966) (lf 17114587295) (lf 17114587295)) (lf 66528440393833)) (node (node (lf 22542605918217) (lf 100067638165556) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012101) (lf 140747891376140) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1153052357497307172) (lf 16040911015) (lf 16040911015)) (lf 141304358953183))) (node (node (node (lf 22541129293831) (lf 3424567) (lf 22541129293831) (lf 22541129293831)) (node (lf 99517816152213) (lf 117659287601196) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771155) (lf 16375832692) (lf 134704738771155) (lf 134704738771155)) (lf 140203907735787)) (node (node (lf 9731956877) (lf 3277173) (lf 9731956877) (lf 9731956877)) (node (lf 516157) (lf 9150404808059149271080) (lf 516157) (lf 516157)) (node (lf 1117015867454570696) (lf 7969732104954111623176) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104933028021)) (node (node (lf 12886196368) (lf 2064508) (lf 12886196368) (lf 12886196368)) (node (lf 125908377215173) (lf 9150539933640156676168) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 17181032462) (lf 942183) (lf 942183)) (lf 136905775554777)) (node (node (lf 128105521160357) (lf 136351656640566) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1130504671472320532) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1153040263003439142) (lf 136905372803303) (lf 136905372803303)) (lf 141304224751841)))) (node (node (node (node (lf 872488965) (lf 3293443) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059428) (lf 123158993305676) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1826959) (lf 1130534358420930582) (lf 1826959) (lf 1826959)) (node (lf 7449976939) (lf 17181491270) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3162439) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730988573316399126) (lf 116561923440716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 1130531062973005892) (lf 65426915254343) (lf 65426915254343)) (lf 202317723713644)) (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094074925) (lf 8264952087519248678956) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 7231952413996934955016) (lf 1663131) (lf 1663131)) (lf 69826975260759)) (node (node (lf 125905692565637) (lf 109962437656616) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 1130481580922486792) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 7969741127546529169444) (lf 15906709733) (lf 15906709733)) (lf 9445854497302812229816))) (node (node (node (lf 13221601413) (lf 3457297) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 139654083887216) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974417) (lf 16845684774) (lf 1974417) (lf 1974417)) (node (lf 110016382146554406048989228) (lf 1153040264211398712) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401546) (lf 3318163) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653868811560468630) (lf 9371702681051725103134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1130531064315183192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577896691)) (node (node (lf 100615985488007) (lf 94567664025616) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 7527136372163099492404) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 1153055654153191432) (lf 8523620447) (lf 8523620447)) (lf 135805995245751)) (node (node (lf 100616656707719) (lf 136350985551916) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745161) (lf 140754333794312) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 7969876235535350530084) (lf 7986864231) (lf 7986864231)) (lf 9445872513900345131228))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 8560262136579375169606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671480971) (lf 3309929) (lf 10671480971) (lf 10671480971)) (node (lf 101717107974313) (lf 9297942731852075089960) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691900407449987498068) (lf 1130538762373087342) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 112434676557187077582389300)) (node (node (lf 10551816850382935736334) (lf 1409068) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17248559295) (lf 9150485880549023481910) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 7305649321597894688782) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 66528440295481)) (node (node (lf 57727112241161) (lf 116560312827956) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143177) (lf 16845488142) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266164902) (lf 108862791794726) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9445881521099197104318))) (node (node (node (lf 9740205138888510980100) (lf 3359035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702591025317) (lf 116559910174766) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237829) (lf 2097307) (lf 121510599237829) (lf 121510599237829)) (lf 16175194343)) (node (node (lf 1187983) (lf 3252619) (lf 1187983) (lf 1187983)) (node (lf 417835) (lf 7896107275837910876200) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 91268592222216) (lf 1007711) (lf 1007711)) (lf 139104664461525)) (node (node (lf 15033958544) (lf 95668115193886) (lf 15033958544) (lf 15033958544)) (node (lf 117111747289221) (lf 9298122893429356281928) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1153012774004375572) (lf 1990885) (lf 1990885)) (lf 141303956299961)) (node (node (lf 1044936279962468516) (lf 112163071557696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285601153036) (lf 1044920335634071572) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 128108608430249) (lf 107764488110136) (lf 128108608430249) (lf 128108608430249)) (lf 141303956250849))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700928) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 136352327729216) (lf 3154485291) (lf 3154485291)) (node (lf 15906611405) (lf 140754333892628) (lf 15906611405) (lf 15906611405)) (node (lf 128108474212521) (lf 17181376568) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92918464454791) (lf 3408193) (lf 92918464454791) (lf 92918464454791)) (node (lf 1098979476296319124) (lf 138550545711156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704738771093) (lf 1130531062167699512) (lf 134704738771093) (lf 134704738771093)) (lf 17114718443)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 9371846801737359360040) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 8560036922513145774088) (lf 1810635) (lf 1810635)) (lf 9298276040563618513076)) (node (node (lf 10773348927599370633253) (lf 112160789856286) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1026932878649892996) (lf 9372026963314640552008) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 1153012774138593302) (lf 1876069) (lf 1876069)) (lf 141303956283609))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 136353669906516) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 16845668388) (lf 16040648847) (lf 16040648847)) (node (lf 16040943787) (lf 17181638744) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 3342663) (lf 42332338626571) (lf 42332338626571)) (node (lf 100617327796375) (lf 138552693194836) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 140754334285892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16175194349)) (node (node (lf 116558232961156) (lf 94567664025616) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 7305793433487435923464) (lf 8389402717) (lf 8389402717)) (lf 140204444672243)) (node (node (lf 1026919682362613892) (lf 136350717116456) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575462789254) (lf 10402988040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676933) (lf 118758262374436) (lf 15906676933) (lf 15906676933)) (lf 2072827))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 98966650126366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174915729) (lf 1130512369261789222) (lf 16174915729) (lf 16174915729)) (node (lf 130307900154029) (lf 8560181070686570725444) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25839664226315) (lf 3490145) (lf 25839664226315) (lf 25839664226315)) (node (lf 35737953558569) (lf 6715389554328785485864) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 140751984590875) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16309182643)) (node (node (lf 963857191810515078) (lf 139647641436176) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 8265042163909842763828) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 129751768203276) (lf 17114603743) (lf 17114603743)) (lf 9372063017957968363734)) (node (node (lf 819750800968704134) (lf 109962840309806) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14564270279) (lf 10403020812) (lf 14564270279) (lf 14564270279)) (node (lf 6912794663) (lf 8560181053094384680996) (lf 6912794663) (lf 6912794663)) (lf 69826975227999))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 136350717116456) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 16846094424) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 1153049062452035672) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106115288703145) (lf 7527082322370501181480) (lf 106115288703145) (lf 106115288703145)) (node (lf 136903762043093) (lf 140754334695542) (lf 136903762043093) (lf 136903762043093)) (lf 136905641320661)) (node (node (lf 14966579351) (lf 1638472) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692805) (lf 9371909859828724056118) (lf 46734143692805) (lf 46734143692805)) (node (lf 17248821469) (lf 101164599672846) (lf 17248821469) (lf 17248821469)) (lf 66527500640313)) (node (node (lf 101716168335525) (lf 105565330604086) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 1130485979774369812) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7231952430489609371686) (lf 66528037642281) (lf 66528037642281)) (lf 141304359002305)))) (node (node (node (node (lf 1138821) (lf 9482761497348356702400) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 116561655005256) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 16845553686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835670185) (lf 129755526299716) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900799099506311300) (lf 3522881) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339772698647) (lf 116561118134336) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 1130538758749208632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140203773452463)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 1400987) (lf 8855446054063609479208) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 107761266884616) (lf 1827019) (lf 1827019)) (lf 9298276040562678857908)) (node (node (lf 99517413531813) (lf 136350046027806) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387750471) (lf 9150548947436481200212) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7047258149) (lf 1153022669743390742) (lf 7047258149) (lf 7047258149)) (lf 136905641107641))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303844) (lf 136353804124246) (lf 129753983303844) (lf 129753983303844)) (node (lf 1974477) (lf 891802896575283236) (lf 1974477) (lf 1974477)) (node (lf 68726792478797) (lf 17181818990) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 3391829) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802505322663) (lf 138555109113976) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1130531063107223622) (lf 135804250415303) (lf 135804250415303)) (lf 141303419347177)) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 7969885227341442498568) (lf 15101305045) (lf 15101305045)) (lf 140204444672215)) (node (node (lf 10847144912193109426215) (lf 100067101294636) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 7231952429390097743908) (lf 15369543845) (lf 15369543845)) (lf 68727329366109))) (node (node (node (lf 4764803079) (lf 3473695) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 117658348077086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069563076752) (lf 1130533259983028262) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 139104396091565) (lf 8707836088069808390212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96216999387275) (lf 3195235) (lf 96216999387275) (lf 96216999387275)) (node (lf 66524816023605) (lf 9150359772062875484200) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 1130533264412213352) (lf 66526426882133) (lf 66526426882133)) (lf 68727329415253)) (node (node (lf 253979) (lf 7379517363785671557136) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 9371846808334429126708) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 1153040261258608652) (lf 14967038111) (lf 14967038111)) (lf 9372063017957162926262)) (node (node (lf 1035927981531652230) (lf 136351119769646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 1130522263121756172) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 1153040262869221412) (lf 15638257831) (lf 15638257831)) (lf 14093884496544365527102))) (node (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 100067101294636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 16846258284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324271) (lf 1153055660864077932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 149534722342920) (lf 3482023) (lf 149534722342920) (lf 149534722342920)) (node (lf 1116998273120780468) (lf 9297969753449839362088) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1008925627905638600) (lf 90169080578056) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 134706483601589)) (node (node (lf 15100797073) (lf 1835104) (lf 15100797073) (lf 15100797073)) (node (lf 11953940565911115702276) (lf 9150548936441364922432) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 2105569) (lf 127552879132686) (lf 2105569) (lf 2105569)) (lf 13872496542763149099064)) (node (node (lf 128105521160359) (lf 117659958689846) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 1130494775867523092) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1153022670817132582) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 141304358904001)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1053937981860438154) (lf 138551887888456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1827015) (lf 1130522263792844822) (lf 1827015) (lf 1827015)) (node (lf 9150634525732254580904) (lf 127556637229126) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812294115631236) (lf 3260741) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 93694038668630720082395158) (lf 136352864600136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 972885282054144068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1974385)) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 7379508371979579588652) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 129751499767816) (lf 2056403) (lf 2056403)) (lf 69827109511255)) (node (node (lf 125906229469349) (lf 98967321215016) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468229559387742214) (lf 9298276023513268551766) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852564549) (lf 91270471270436) (lf 7852564549) (lf 7852564549)) (lf 136904835801273))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 1130537657895387172) (lf 1646737) (lf 1646737)) (node (lf 68727060930605) (lf 7969876246530466807864) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774698310208405636) (lf 3277145) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651925142) (lf 7379454321087469649950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130538759688732742) (lf 118211661586583) (lf 118211661586583)) (lf 1153054011731837160)) (node (node (lf 100615985488019) (lf 136349106503696) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 7896026217641687826484) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1153040260990173192) (lf 16980353229) (lf 16980353229)) (lf 136905775308983)) (node (node (lf 100617059377319) (lf 117659287601196) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 1130534357481406472) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 9002839860469435924516) (lf 7986815079) (lf 7986815079)) (lf 14020088513050138345532))) (node (node (node (lf 2617434119) (lf 3260709) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 139648580960286) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 140754334040102) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 1153049061109858372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671497359) (lf 3211625) (lf 10671497359) (lf 10671497359)) (node (lf 11511308765289750364200) (lf 7379481348182792060968) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526963769429) (lf 140754334580840) (lf 66526963769429) (lf 66526963769429)) (lf 66528305913909)) (node (node (lf 1302559) (lf 9371846788543219826704) (lf 1302559) (lf 1302559)) (node (lf 175926223011896) (lf 9298122882434240004148) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843297) (lf 6124994650483552600078) (lf 1843297) (lf 1843297)) (lf 66528440393817)) (node (node (lf 57727112241189) (lf 105565196386356) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 1130485979371716622) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1153055656032239652) (lf 16577781959) (lf 16577781959)) (lf 9445881521099734106334))) (node (node (node (lf 40133315338247) (lf 3178809) (lf 40133315338247) (lf 40133315338247)) (node (lf 134702322573477) (lf 136350985551916) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 16846323828) (lf 119311307530389) (lf 119311307530389)) (lf 16175194347)) (node (node (lf 9731956877) (lf 3309941) (lf 9731956877) (lf 9731956877)) (node (lf 499755) (lf 7379562412976084877352) (lf 499755) (lf 499755)) (node (lf 1117015867454554312) (lf 8560027915313891016712) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905641205973)) (node (node (lf 15033680016) (lf 2080894) (lf 15033680016) (lf 15033680016)) (node (lf 117111478853765) (lf 9298113886230101524552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1594336947366314084) (lf 1153022669206519822) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 136905775554745)) (node (node (lf 128104447385737) (lf 138550679928886) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 1130511268542185492) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404841) (lf 1153049059096592422) (lf 132506789404841) (lf 132506789404841)) (lf 141304224751809)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 11068532857727317475340) (lf 136353133035596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1958031) (lf 1130537656955863062) (lf 1958031) (lf 1958031)) (node (lf 16040960235) (lf 127557845188696) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 136353133035596) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1130533261996294212) (lf 48934106488855) (lf 48934106488855)) (lf 202317723713640)) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107765) (lf 9371756731943835041836) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 7969822176946659196936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 69826975260727)) (node (node (lf 125906229436549) (lf 112161460944936) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1130484879457419272) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 8560036937906308562980) (lf 16443580645) (lf 16443580645)) (lf 9187586568371679461560))) (node (node (node (lf 11074183301) (lf 3522833) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 138555109113976) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101173961) (lf 1130504672680280102) (lf 15101173961) (lf 15101173961)) (node (lf 139104396091627) (lf 1153051259327840312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891447050372) (lf 3375457) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 7379472335485979164702) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1130533263338471512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443662547)) (node (node (lf 118208171532423) (lf 95667175669776) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114341567) (lf 8265006135112823734324) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 90169349013516) (lf 6510338079) (lf 6510338079)) (lf 140204310323415)) (node (node (lf 127005875314855) (lf 138550008840236) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 698136016963354636) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 8560172045895129923620) (lf 7449927751) (lf 7449927751)) (lf 1153060609606975724))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 109962437656616) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 16845930564) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 1153040265150922822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745222795) (lf 3195245) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 9371729708147047514152) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900403601495457864) (lf 140754334629998) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 112434676557187077582258228)) (node (node (lf 10551960965571011592206) (lf 1425454) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17248559289) (lf 9371846809433940754486) (lf 17248559289) (lf 17248559289)) (node (lf 193520556818524) (lf 8560027918612425900046) (lf 193520556818524) (lf 193520556818524)) (lf 66528440164409)) (node (node (lf 31338833158153) (lf 131953475846196) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270217) (lf 1130522263255973902) (lf 14564270217) (lf 14564270217)) (node (lf 1908841) (lf 118758396592166) (lf 1908841) (lf 1908841)) (lf 9408965512754617893054))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702591025301) (lf 136351119769646) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 2097403) (lf 134705007239381) (lf 134705007239381)) (lf 132507192058031)) (node (node (lf 9731940489) (lf 3277175) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558540946620442) (lf 8265042157312772997160) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 6789149491433807593480) (lf 778267) (lf 778267)) (lf 139104664461493)) (node (node (lf 29140078370853) (lf 98966650126366) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 8855446071655795523656) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 17181081620) (lf 1925351) (lf 1925351)) (lf 136905775456473)) (node (node (lf 1044928033423917192) (lf 116561118134336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980293) (lf 1130531059751780372) (lf 13758980293) (lf 13758980293)) (node (lf 136905372803301) (lf 108863999754296) (lf 136905372803301) (lf 136905372803301)) (lf 141303956250817))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 155655) (lf 155655)) (node (lf 10994736874783114616842) (lf 138551351017536) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14832738445) (lf 1130493676490096662) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803273) (lf 108864805060676) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110512261111943) (lf 3440961) (lf 110512261111943) (lf 110512261111943)) (node (lf 1098977826827436180) (lf 112162400469046) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134705007206597) (lf 1130533261190987832) (lf 134705007206597) (lf 134705007206597)) (lf 140203773485231)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 7896161319033439420456) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 9002758780282980319240) (lf 2056413) (lf 2056413)) (lf 9298276040563618382004)) (node (node (lf 10773348923201055662084) (lf 116558836432926) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1026937276696404100) (lf 9298276015816687157320) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315726437) (lf 108861718052886) (lf 7315726437) (lf 7315726437)) (lf 141303956283577))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 138552693194836) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770662473870) (lf 1130504672546062372) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023324234301610) (lf 129757942218856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740152582149) (lf 3162443) (lf 24740152582149) (lf 24740152582149)) (node (lf 135801968418983) (lf 139652204838996) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 972886381565771846) (lf 135804250415315) (lf 135804250415315)) (lf 141303419363561)) (node (node (lf 116560313360530) (lf 98965710602256) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362592287) (lf 9150485875051465343020) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 7969876220142187741192) (lf 6241820749) (lf 6241820749)) (lf 136905775538391)) (node (node (lf 1026919682631049348) (lf 138549740404776) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 16845438984) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901)) (lf 2089211))) (node (node (node (lf 1006706695) (lf 3326231) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 100066161770526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079625) (lf 972868789379727398) (lf 16175079625) (lf 16175079625)) (node (lf 139104396091621) (lf 9002902928456405270596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524816023607) (lf 7379472340983537303592) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 140751985139800) (lf 1777753) (lf 1777753)) (lf 9224480056519836713138)) (node (node (lf 963870386419851410) (lf 6715371526736136437776) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 8855337974269622157364) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 134149814779916) (lf 15101321375) (lf 15101321375)) (lf 9372063017957968363702)) (node (node (lf 1035927981531660455) (lf 116559910174766) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15638012103) (lf 16845471756) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 9002902910864219226148) (lf 16040927463) (lf 16040927463)) (lf 14093884496544902529118))) (node (node (node (lf 13355835527) (lf 3162411) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 138549740404776) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 15570526312) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826572574827) (lf 1153051261475323992) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 136902151184565) (lf 7896017203845363302440) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930391) (lf 6124994647185017716744) (lf 136904298930391) (lf 136904298930391)) (lf 136905641320629)) (node (node (lf 12819095695) (lf 1671244) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565911115726917) (lf 9298059838636526469184) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 17248821465) (lf 107761669537806) (lf 17248821465) (lf 17248821465)) (lf 13872496543863466164312)) (node (node (lf 92919941079177) (lf 109963377180726) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246156249423882) (lf 738675560972320788) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 108807751488355205487820872) (lf 7969822193439333613606) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 141304358969585)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 117661166649416) (lf 11745452171) (lf 11745452171)) (node (lf 1663175) (lf 1130504671606538262) (lf 1663175) (lf 1663175)) (node (lf 9150666052579048063176) (lf 130855037943876) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 65424767508519) (lf 136352327729216) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 140754334187576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16040911023)) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 9372026945722454507560) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 108860778528776) (lf 2056415) (lf 2056415)) (lf 2023543)) (node (node (lf 95119098552453) (lf 138549069316126) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468220762355195910) (lf 9298122900026426048596) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7852630117) (lf 1153029266813255702) (lf 7852630117) (lf 7852630117)) (lf 141303956185305))) (node (node (node (lf 9463472261) (lf 3293449) (lf 9463472261) (lf 9463472261)) (node (lf 129753983303820) (lf 138552827412566) (lf 129753983303820) (lf 129753983303820)) (node (lf 1679505) (lf 1130512369127571492) (lf 1679505) (lf 1679505)) (node (lf 68726792478765) (lf 17181868148) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95117487743109) (lf 3359063) (lf 95117487743109) (lf 95117487743109)) (node (lf 135801968320663) (lf 139654620758136) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1130533262130511942) (lf 119311441649815) (lf 119311441649815)) (lf 16175177961)) (node (node (lf 47832447049751) (lf 112159850332176) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 9150404811357684154414) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 8560181037701221892104) (lf 16980386013) (lf 16980386013)) (lf 140204444672183)) (node (node (lf 10847144907794660253702) (lf 109962706092076) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57730333745223) (lf 1130522262853320712) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 7305739405685070168100) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 68727329366077))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 131951999451166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 9002983993249698086980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956875) (lf 3309923) (lf 9731956875) (lf 9731956875)) (node (lf 66524279119913) (lf 9371720700947792756776) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348809) (lf 1130534363923857512) (lf 53332287348809) (lf 53332287348809)) (lf 68727329415221)) (node (node (lf 1302683) (lf 7527172381168909221904) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 7822338320538517733428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 1153051256375050252) (lf 2089183) (lf 2089183)) (lf 9372058511608756486326)) (node (node (lf 1384489) (lf 138550143057966) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 1130531059214909452) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1153049058962374692) (lf 16577847527) (lf 16577847527)) (lf 115457101795695841518534718))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 109962706092076) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 15973179502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 110621361578709332567834670)) (node (node (lf 149534722326536) (lf 3506545) (lf 149534722326536) (lf 149534722326536)) (node (lf 1116994424628740264) (lf 9371756729744811786280) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1117015867454570708) (lf 6789140484234552836104) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 139104933028069)) (node (node (lf 15101075615) (lf 1966192) (lf 15101075615) (lf 15101075615)) (node (lf 117111747322053) (lf 7896161336625625464904) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 134149948997646) (lf 843877) (lf 843877)) (lf 141303956300021)) (node (node (lf 128104447402121) (lf 123157516910646) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 10403086356) (lf 1925323) (lf 1925323)) (node (lf 108807751488355205487591464) (lf 1153029267886997542) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 141304358772929)))) (node (node (node (node (lf 80273610948740) (lf 3260675) (lf 80273610948740) (lf 80273610948740)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (node (lf 1958087) (lf 1130531059885998102) (lf 1958087) (lf 1958087)) (node (lf 9150666052579047833768) (lf 129755660517446) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 138551887888456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 1130522266879852612) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 62129856946281)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 134149546344456) (lf 1728667) (lf 1728667)) (lf 69827109511223)) (node (node (lf 99517413499013) (lf 100066832859176) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 9298276037806919712880) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 6789149506826970382372) (lf 7852564517) (lf 7852564517)) (lf 9445854497302812360920))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 136355548954736) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974497) (lf 1130538757407031332) (lf 1974497) (lf 1974497)) (node (lf 62129722466349) (lf 1153029269094957112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918813498284261508) (lf 3391835) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076626847213796245654) (lf 9150341752166807830558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 140754334302278) (lf 135804116164759) (lf 135804116164759)) (lf 1990771)) (node (node (lf 118208171532435) (lf 138548129792016) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 9297978767246163886132) (lf 12953575607) (lf 12953575607)) (node (lf 1135030266232471756) (lf 1153049057083326472) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 140204310421719)) (node (node (lf 96218610196615) (lf 123156845821996) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 1130537656016338952) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1153022670682914852) (lf 7047274567) (lf 7047274567)) (lf 114852565098911132447113276))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 94569274638376) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 12349300792) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 1153051260133146692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745239183) (lf 3228009) (lf 11745239183) (lf 11745239183)) (node (lf 11511308769138242388008) (lf 8264925063722461151272) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66526963769417) (lf 1130537662727225452) (lf 66526963769417) (lf 66526963769417)) (lf 68727329169461)) (node (node (lf 34636696838159) (lf 1294366) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575609) (lf 7896107283534492270646) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 82472901722126) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 66528440393785)) (node (node (lf 31338833174537) (lf 109963242962996) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 1130493675953225742) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927)) (lf 9445881521099734106302))) (node (node (node (lf 40134926016521) (lf 3211577) (lf 40134926016521) (lf 40134926016521)) (node (lf 134702322573461) (lf 139649520484396) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 16510050422) (lf 134704470319301) (lf 134704470319301)) (lf 132507192090799)) (node (node (lf 9731956873) (lf 3342709) (lf 9731956873) (lf 9731956873)) (node (lf 516139) (lf 7527172394363048755240) (lf 516139) (lf 516139)) (node (lf 778333) (lf 9002749773083725561864) (lf 778333) (lf 778333)) (lf 136905641205941)) (node (node (lf 15033958558) (lf 92369580261406) (lf 15033958558) (lf 15033958558)) (node (lf 125907571875973) (lf 8855401035659521736776) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 8560172033800502018062) (lf 1892581) (lf 1892581)) (lf 141303956300009)) (node (node (lf 128105521160329) (lf 139650191573046) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 1153051258119880742) (lf 136904835915977) (lf 136904835915977)) (lf 141304224686273)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 139651667968076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040681671) (lf 1130538756467507222) (lf 16040681671) (lf 16040681671)) (node (lf 15906726091) (lf 129756868477016) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 138552156323916) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 1130534361507938372) (lf 65426915254295) (lf 65426915254295)) (lf 202317723697256)) (node (node (lf 117110136283283) (lf 1179664) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 7379517379178834346028) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 8560117987306438590472) (lf 1810525) (lf 1810525)) (lf 69826975162423)) (node (node (lf 810742502202318980) (lf 116559507521576) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15503909063) (lf 1130485978969063432) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 9002758795676143108132) (lf 15638241477) (lf 15638241477)) (lf 9445854496202495295672))) (node (node (node (lf 13221666949) (lf 3195157) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 139654620758136) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174915785) (lf 882796796832153638) (lf 16174915785) (lf 16174915785)) (node (lf 132507057873069) (lf 1153052358839484472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891648401540) (lf 3408225) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737953558581) (lf 7379508364282998194206) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1130534362850115672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443662515)) (node (node (lf 118209782210711) (lf 109960827043856) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 7527172400960118521908) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1153011673955860492) (lf 8523604055) (lf 8523604055)) (lf 140204310323383)) (node (node (lf 127004935774343) (lf 139649520484396) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502125765) (lf 698139315498287116) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927719) (lf 8707745998485074772004) (lf 7449927719) (lf 7449927719)) (lf 1153060609606975708))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177462849682) (lf 112161460944936) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309182611) (lf 13288824902) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368015970476) (lf 1153049061244076102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719529) (lf 6715425583125804515368) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691900407449987481672) (lf 1130538762775740532) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 112434528969722038816768052)) (node (node (lf 10551960982613777399830) (lf 1474612) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 8855401025763917086774) (lf 140750441922744) (lf 140750441922744)) (node (lf 193520556818520) (lf 1153011674090078222) (lf 193520556818520) (lf 193520556818520)) (lf 66528306077785)) (node (node (lf 57728185999397) (lf 136351522422836) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012041) (lf 1130531059349127182) (lf 15638012041) (lf 15638012041)) (node (lf 66527500738633) (lf 127554489745446) (lf 66527500738633) (lf 66527500738633)) (lf 141304359002361))) (node (node (node (lf 9740205152082650513412) (lf 3506491) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322458773) (lf 139649654702126) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 1130511270958104632) (lf 121510599237781) (lf 121510599237781)) (lf 17114734831)) (node (node (lf 9731940489) (lf 3342711) (lf 9731940489) (lf 9731940489)) (node (lf 1564851) (lf 8855337967672552390696) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 7231871349203642138632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664330421)) (node (node (lf 24741763391493) (lf 100066161770526) (lf 24741763391493) (lf 24741763391493)) (node (lf 125908377182341) (lf 9150593976835685220424) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 1153022669609173012) (lf 1990887) (lf 1990887)) (lf 136905775456441)) (node (node (lf 8560118005452542083208) (lf 117660629778496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738501) (lf 1130533258775068692) (lf 14832738501) (lf 14832738501)) (node (lf 132506789388457) (lf 118759604551736) (lf 132506789388457) (lf 132506789388457)) (lf 141303956119745))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9482770506746634698944) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 15906480269) (lf 1130494776001740822) (lf 15906480269) (lf 15906480269)) (node (lf 136905372803241) (lf 118760409858116) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 110512261111941) (lf 3473729) (lf 110512261111941) (lf 110512261111941)) (node (lf 1098979476296204436) (lf 138550679928886) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330671253) (lf 1130534360702631992) (lf 121510330671253) (lf 121510330671253)) (lf 16040943791)) (node (node (lf 3422740499) (lf 3375485) (lf 3422740499) (lf 3422740499)) (node (lf 1466523) (lf 8855392010868080934952) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1153012773199069192) (lf 1810587) (lf 1810587)) (lf 9150688575524852891828)) (node (node (lf 10773348927599102173188) (lf 117658348077086) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026937276964839556) (lf 9372062992111659581512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7852597349) (lf 118757322850326) (lf 7852597349) (lf 7852597349)) (lf 136905641238745))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679561) (lf 882795697320525860) (lf 1679561) (lf 1679561)) (node (lf 1941613) (lf 17181769832) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 3391821) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968418967) (lf 136353804124246) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 1130522267014070342) (lf 119311441748119) (lf 119311441748119)) (lf 16175194345)) (node (node (lf 954862087049461892) (lf 100065222246416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 8265060173910305767468) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 8560172030501967134728) (lf 8389369941) (lf 8389369941)) (lf 136905775538359)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1130504670667014152) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845)) (lf 2056435))) (node (node (node (lf 1543577607) (lf 3359007) (lf 1543577607) (lf 1543577607)) (node (lf 1071952929991475342) (lf 109961766567966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101141137) (lf 1130522264866586662) (lf 15101141137) (lf 15101141137)) (node (lf 132507057823917) (lf 1153030369411907652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448974183116652550) (lf 3539297) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524279136297) (lf 7822194198753371848744) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 140751984877656) (lf 53332287348821) (lf 53332287348821)) (lf 2007157)) (node (node (lf 963870385950048390) (lf 9150341744470226436112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 9150485879449511854132) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 17181016076) (lf 1827031) (lf 1827031)) (lf 9372063017957968232630)) (node (node (lf 1035923583082487942) (lf 117659421818926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512009) (lf 828747552983023628) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 1153030367264423972) (lf 16577798375) (lf 16577798375)) (lf 14093884496544902529086))) (node (node (node (lf 11208417415) (lf 3391789) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 139649252048936) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 16846225512) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574823) (lf 1153055659521900632) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9346855575561) (lf 3408241) (lf 9346855575561) (lf 9346855575561)) (node (lf 136901614280873) (lf 8264952085320225423400) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043081) (lf 7305586267904576503816) (lf 136903762043081) (lf 136903762043081)) (lf 139104664576213)) (node (node (lf 8191210140077751713934) (lf 1736788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512800755716) (lf 9371846814931498893376) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1843417) (lf 108861181181966) (lf 1843417) (lf 1843417)) (lf 13872496543863466164280)) (node (node (lf 128104447402149) (lf 112162400469046) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679563) (lf 1130493676355878932) (lf 1679563) (lf 1679563)) (node (lf 108807751488355205487820840) (lf 8560118003799113007142) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 141304358969569)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 131954818023496) (lf 15772016811) (lf 15772016811)) (node (lf 1958091) (lf 1130511268676403222) (lf 1958091) (lf 1958091)) (node (lf 9150666052579048063144) (lf 17181474884) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 900812293645844612) (lf 3178821) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424767508503) (lf 112163608428616) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 891820488761327684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114718383)) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 6715425585324827770924) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 118756383326216) (lf 1826971) (lf 1826971)) (lf 69827109511283)) (node (node (lf 125905692598437) (lf 139648580960286) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468229558448218118) (lf 9371909876321398472788) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7315693637) (lf 1153040261929697302) (lf 7315693637) (lf 7315693637)) (lf 141303956185273))) (node (node (node (lf 10000343173) (lf 3326217) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 139652339056726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843401) (lf 972867689868099620) (lf 1843401) (lf 1843401)) (node (lf 62129722662957) (lf 17181884534) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010591510958326464662) (lf 139654889193596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1130534361642156102) (lf 135804250415255) (lf 135804250415255)) (lf 17248952557)) (node (node (lf 10256777044238822162438) (lf 117657408552976) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243487) (lf 9371765740242601426990) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1153030365385375752) (lf 14832804045) (lf 14832804045)) (lf 136905775440087)) (node (node (lf 10847144912192706764806) (lf 112161729380396) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 48933166964745) (lf 1130531058946473992) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 7969822192339821985828) (lf 1892455) (lf 1892455)) (lf 14020088513050675347516))) (node (node (node (lf 2617368583) (lf 3178789) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 136350046027806) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130537658029604902) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 9076770969544670511172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 3342691) (lf 96216999387271) (lf 96216999387271)) (node (lf 66524816023593) (lf 6641611585233067819048) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769431) (lf 1130537662458789992) (lf 66526963769431) (lf 66526963769431)) (lf 68727597867093)) (node (node (lf 1269907) (lf 7822320286348798918672) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 8265060178308352278580) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826975) (lf 1153056753933271052) (lf 1826975) (lf 1826975)) (lf 2039929)) (node (node (lf 31338833174565) (lf 139649654702126) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270277) (lf 1130537656284774412) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 1153051257985663012) (lf 16040911047) (lf 16040911047)) (lf 141304358953199))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 116559775957036) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 16846274670) (lf 119311307530437) (lf 119311307530437)) (lf 13503521126143666995246)) (node (node (lf 79724190736521) (lf 3195253) (lf 79724190736521) (lf 79724190736521)) (node (lf 1116998273120780456) (lf 7379517376979811090472) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1117012018962530504) (lf 7231862342004387381256) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 139104933028053)) (node (node (lf 15101075601) (lf 2031736) (lf 15101075601) (lf 15101075601)) (node (lf 125907840344261) (lf 8855392028460266979400) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 135249460641806) (lf 942181) (lf 942181)) (lf 136905775554793)) (node (node (lf 101716168319113) (lf 131953610063926) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663115) (lf 16845537300) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205353373736) (lf 1153030367398641702) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 141304224751857)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 117661435084876) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630351) (lf 1130533258909286422) (lf 1630351) (lf 1630351)) (node (lf 9150666052578913616040) (lf 134153707094086) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 139651399532616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1044942876092203076) (lf 1761367) (lf 1761367)) (lf 1657386792662171752)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 7822230229749414133804) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 17180983304) (lf 2056395) (lf 2056395)) (lf 66528440148023)) (node (node (lf 125906229502117) (lf 105564391079976) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 1130480481410842632) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7231871364596804927524) (lf 6778560549) (lf 6778560549)) (lf 9445854497302812360888))) (node (node (node (lf 11074117765) (lf 3293455) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 138554572243056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843345) (lf 11141341222) (lf 1843345) (lf 1843345)) (node (lf 68726792233005) (lf 1153030368606601272) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 9297915704756752678942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1044953871208480856) (lf 135804116066455) (lf 135804116066455)) (lf 7986913395)) (node (node (lf 118209782145171) (lf 139647641436176) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1153051256106614792) (lf 6510338135) (lf 6510338135)) (lf 140204310421687)) (node (node (lf 127005338443943) (lf 131952938975276) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 1130538755527983112) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 7305793448880598712356) (lf 7047274535) (lf 7047274535)) (lf 141304224719085))) (node (node (node (lf 4765048839) (lf 3326245) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 95668786282536) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 16845832248) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 1153055658179723332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 3260777) (lf 96217938911371) (lf 96217938911371)) (node (lf 106115288719541) (lf 9150368779262130241576) (lf 106115288719541) (lf 106115288719541)) (node (lf 103972048137830297584173128) (lf 1130537662861443182) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 112434676557187077582389332)) (node (node (lf 52228882882575) (lf 1376296) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197744825) (lf 8855337975369133785142) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 90169483231246) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 66528440295513)) (node (node (lf 57728185999399) (lf 112162266251316) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 10403037198) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959)) (lf 9445881521099733975230))) (node (node (node (lf 9740061023700435124228) (lf 3277113) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716973625493) (lf 100067235512366) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 16846340214) (lf 117112149942421) (lf 117112149942421)) (lf 140203907735783)) (node (node (lf 9731956873) (lf 3162487) (lf 9731956873) (lf 9731956873)) (node (lf 1007679) (lf 7822320299542938452008) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 1153011673687425032) (lf 778315) (lf 778315)) (lf 136905641074869)) (node (node (lf 123158188507280) (lf 94568603549726) (lf 123158188507280) (lf 123158188507280)) (node (lf 125908377247941) (lf 9150548940839411433544) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1153040261392826382) (lf 1925349) (lf 1925349)) (lf 141303956299993)) (node (node (lf 828755251310133384) (lf 109964048269376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124504285601153092) (lf 1130522263658627092) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835915945) (lf 1153055656166457382) (lf 136904835915945) (lf 136904835915945)) (lf 141304224555201)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 117661971955796) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13624729743) (lf 140754333909014) (lf 13624729743) (lf 13624729743)) (node (lf 15906726059) (lf 130856380121176) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1130537660042870852) (lf 65426780905495) (lf 65426780905495)) (lf 132507192107241)) (node (node (lf 117110136283269) (lf 86871082516496) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 9002839845076273135624) (lf 6510321749) (lf 6510321749)) (lf 69826975031351)) (node (node (lf 1026919682631073957) (lf 117659019165736) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14430036103) (lf 1130493675550572552) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 1153012775078117412) (lf 15638241445) (lf 15638241445)) (lf 1024123))) (node (node (node (lf 13221798021) (lf 3277077) (lf 13221798021) (lf 13221798021)) (node (lf 105015105872015) (lf 139654889193596) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758963857) (lf 1130511269750145062) (lf 13758963857) (lf 13758963857)) (node (lf 139104127639757) (lf 1153055657374416952) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 9371909846634584522782) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 1130537661385048152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577880275)) (node (node (lf 118209782145159) (lf 131951059927056) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 7822320306140008218676) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 107761535320076) (lf 6376054815) (lf 6376054815)) (lf 140204310192311)) (node (node (lf 100617059360903) (lf 98967723868206) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 1130484879725854732) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 1153029267752779812) (lf 7986798663) (lf 7986798663)) (lf 1153060609606910172))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 116559507521576) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639890) (lf 16845946950) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298226494919463764140) (lf 1153051260267364422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 3162479) (lf 10671480967) (lf 10671480967)) (node (lf 136902151184567) (lf 7084360464600666636328) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509781) (lf 140754334679156) (lf 123709622509781) (lf 123709622509781)) (lf 112434676557187076642734132)) (node (node (lf 10551960982613777399822) (lf 1490998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 9150548930943806783542) (lf 1613893) (lf 1613893)) (node (lf 193520556802136) (lf 91268994875406) (lf 193520556802136) (lf 193520556802136)) (lf 66528306077753)) (node (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 1130533258372415502) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731139051561) (lf 129753513033766) (lf 57731139051561) (lf 57731139051561)) (lf 141304359002353))) (node (node (node (lf 9740205152083120300038) (lf 3350935) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 828761849185206420) (lf 109963242962996) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704738771141) (lf 1130512370469748792) (lf 134704738771141) (lf 134704738771141)) (lf 140203907735727)) (node (node (lf 1187981) (lf 3424633) (lf 1187981) (lf 1187981)) (node (lf 1564843) (lf 9150485872852442087464) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 7305658325498614562824) (lf 1827037) (lf 1827037)) (lf 134705544077493)) (node (node (lf 55528894341157) (lf 105563719991326) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964864197) (lf 9150666034429723279432) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990891) (lf 1153011674626949142) (lf 1990891) (lf 1990891)) (lf 136905775325369)) (node (node (lf 1044936279962468488) (lf 123158187999296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906480325) (lf 1130537656821645332) (lf 15906480325) (lf 15906480325)) (node (lf 136904835899593) (lf 127555697705016) (lf 136904835899593) (lf 136904835899593)) (lf 141303419248833))))))
set_option maxRecDepth 524288 in
private def p30444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cf610480149e4b012c7924f3b851a06ba79cc5c3071d3cde02b83909e6b214c478c8e311e13cce12883109e6300f40914f2f8ba21602796c8c910513cae0f485d100ba071a428c07b10a23ca6482882a9e4f23244684f25871e3c8e03d8f219132240c4144f1f840e090a78ecc8904c22ffa473c79f11cd0f5e1eb8f1b80660e1278cc5810f4e1afc28d49098b8a183a47fcea50311207e484881f117a1562410c82111fd3c5e48188989e2b0a345774f1380b6022a3d7c79f06361eba35dc7a70d76146a788c2610b16009c0c34f0f8b120ecc2f5485985a6216448188729e1b081c04e80e29e171bf43de4f098216048a05ec551068e1f6205cc0b9001602f277ecefd0ab13a063d285490e7e1f5a17bc2f705e23a02783c33b0f4a1c8c3f487d691670c8c4594f058df21b9c2c04f038f421c4c3e24f01863a18dc3d94eff8ab63bf61a78efb9186231444447bf8f4a0cec2a187ed0fae173429687bf1df3186c0944ef58a863bd277bc5290c62239a77ac7a50fda22be19d87d89093128c45788489de714cc3df41298f461ef43df86b90b421602092c125001a04a2049c0310b5209e40f781a28123024c00480909bb300f41c0481388b6105c25d4811800e204c4084d678ab61f2c6aace6f117535461a285608ffb16741bf47d58b3e079c30844b3853a07ac0e4423f8b1606120acc3410fa901c60388d5480e711d4242851a80e3012402584b31bb212cc02580451ace010c07281610ffa12cc0ac807100e6012c62e8c5f047e0aa615482a306211ff604e823901c508fe4ca8edf02c208e411f81b30ffa2792259c4b3009201146a84edd80023b72778c25906213bbe1e28eed8b920e8a6b7c2510561359601e812691670c5c1a748579d3a21d240bc8171166136a3edc10b028d15863d287da8967175c0ac807301ca0114021841717b22f5c42b8d6507760e8c20684130966146c2b089e5027a05ca42bc045082e2f5c5ec85d700e201cc0218eed1d6a0ab46b78eef10ae0e8a777c413081a0394259813d0a3615840b94eed808a01cc03885d7082e010c77683a310ae35bc156815912bd3bb6039807102b20e544f281b3133121de47188769aab011c02580451aa93bae229851a9dd30e1c21383849dcf14bc28d4ee5840e08a274fc00500023a7a41ec905107923ce33788d111bf240c46f481b903623ca771c40d08263616259851a9abf3a744694d538b5600fc1c141598512011c02581591abe36140238049008a010c75a8d529dc322e444a4d5f82b20a24072804b008a010c76f8d5f1acd3b7e0b081410026038a6afc28902b2010c02280491abd354e20b8d529d3f046c74f84da9d3b24144284d5f9d6a354620b8d5e82b305646a84d6d8d721d226a8c0e5008e01240258045008635546a88d6702c205c26a8c4171abe175c6a84d6b895a0f0c1d14d51882e2f5c5ec8413081a35441d184b30a3615840bc4d5788ca282a6a8c42f02f1215e00083c3078a35a46b585890b663a743ab80a70bd6234c4098851112206141b48d5708c211942318d511ada042c01d827d024d207640e8856813f054404f4edd8b1217ac76dce9b06d13a9e47188b2908f3a9c4234ed784e616a435e87089d8f063400a4ebf882e3b5a21dcec7108d0c7e331824882b310ec75f831f00e203940508047009201140ac8eda8ffb0524768839518be0c420acc33712ae05cc4aa89590296056410388491d1220844ae8871049e0a641498715057625bc3fe835c9db70cdc4ab817312aa25cc4ac85430fda052c0ac87a5040e3a243eb884912ba1c34410824f10e20a62413c847104e22ec2ad4ed98b4a196a21dcebf00e60394053843a9aab361420b8d54887725940b9843b12c53afe75f8337009601144ac820701c2359c76bc41504913a763ab85b31d393afe0398ebe9dab1e940e585d10baa1f6a769c5d503913b4608881409d9f0ffc1164ecd82160502765c68f1d9303841244ec7922a22ea18fc31f0656255218fc32912b601cc75f832d063e25cc4ac868f1d8b0384761c20704913b06297848c9d7f029c4b28ebd884e258a75dc16d12a93ae6754855a9d6f1e942a6868f0fb13ad62eb81ca9d6728f417489a6907f238c41f48dd91f22372758c6b90e013a7e74f883c9d5f1e8c3df4ead920a2242755c5d7039122b648a88ac90cf242c4334ea99cea22f2753c915120d22be41088ae9d4b225445c88549d4714cc2054ea189b6224474fc90511611f563d287d49d3b00042c483670bd63a6e448890511a53a66368831b0f613a5e30d865891d323a434c4e95840e0912749c5c70c193a461038653031e08aa30bc5750e89185630a85750c2d244e2e6874491d3244c48a88e49047208c4744e8f9cde241a746c20704593a2e42c8903111d21963d186550f81203e2f1869a840b203c43282049d13062c114486d921621b2743c4cb089e11b2742c44f09453a0e1368e7c9d0318cc3d94e7f84a239f6103831085f339d4441429785f20a5a73dc5a707092326481885891170d2c412c825111521ae40788c90ae508de11b88e5122a21aa73cc10b002939de229848e91cf1a643d988e71ceb242c4844e73922a211a738c91b109b23144264e6f922a244a2afc57311a2240c464455d869e0d4e489891511010d461a982f106a113d62af84f50ab939b6312830b0a35) (ReplayFast.packedGroup 6 0x2062450c8b9114120de45c8836914f23ac454483991d620e227ec90b09f90bee48582fa914b242c453486f922a21ba43dc8e311f50f9648183e4901b240c4064573919e15ca40ac8cd0ae513f645a84fc87cb22941f242fb90f60bea003c815000d20364068006903320640034fa98f6e16847d44fe180a23f8282cc05b1ff53f2e02b8fca9faf0ebc7eb4f418f4e3d027b1c5911ec53ce602b8f389de71e8c7794f1183ba3c42457c7a5115d35ae0348d6a8fab172c3ea4115829e0452362c7a70d891f4e3d287d28faf1e943eb47d98f4a1f62312c7a90c491ef63d187bc8f771e8c3dd47b98f461ee20b3c14d02cd1f063d187c09da7019c7694d518a9a3542465c5d3119512ce03384b29d030d0474040bd8f4a02f275ac06b1d6921962998864a0af10041c15055860a0bfc1584fb18b6a3ec41c54f8187663e02822c5b7208a06ba45bc6950bc921f627e82fb10fa22da81cc3b32071031e04b80c6a0a700a481c4f978b6641147cb42b7879612ac15b4fe78b463f9a73fc33d1cfd21f6462887ca09b042c826505180ba07a47ea486390fe218a827c7cf0e8d40d60eb9034a09b0ab40a3504b804a029c1b348458d6e127c1488844a05f17348174f279e4e17a278dc5b51e35412630d85809f0300a47878e9b207123f60eb8f80908b04bc39088fd1089411e0eb87590102411679385ea9da70ab476950439022226a6b6c7711ad9410628884c2a07f0a7c81ec5d503893efe3c88fbe88d711ac81dc8bd1157242c4554fd18b4e3f443db84611ee2097c08d50398b123e7a81bc6bb0a36044c22f44879f6a1d0a23bc48708ed40d62db8ff4a0673f8411a8fc4a06316d47d2502f8f9e1d0a816c0e700f540ae03382ad1ea940a62d08fd0a04f16d41c750258b0e1d747ba5023803601f2810c49b07213ece2c48fb2a03f0a74755409b8136146a80ec5b51f593f562ea8fd49f0f187428d4d518d1e3542482c0691f0d11ce239851a8843108428d48cb80d212dc1d1466f8cde15cc470890511953dfe0298f7ea03714bc2474d678a72359a80cc4d11445236e48288daa02f0f9c28d50158b2611a436e485983aa0a3442c8080a02700cc0474831920620c27bec04b020a0a4424f8f7d1f954046017808e9f9316747e448f590c61b7443f88f4a01f05840a1500d8066022a7e4c4811f9121e648a887905f5402e3008580a0131194014811aa00f1ae43a14ffd89363ff2802c5990c361a7c32d4899803622627fec1d50b863ff4801c28b1f954006017808a9fff1ccc15a4495805e0222248c4910a0212527fecfb70721227641a889c9123144428584b88b83224448280570b813fee01680fb01113fe601680fb01153fde2b68ff5851606ba7f9c51109713f9e01c8fe69fe30a8417748b1846619ba26ec89108ca241445884dc9fdf1b043a24fed820a04ba7c3c5c907923e1a7dbcfb711413fae2df838e9fd3166401c83bf1fcf10241c14fe5808e01f27f1c5470a35226644c8f389fc316ec1c74fdf806a02d27eec90511223e9a78dcf1b10c53f6e025838e9fb31c8c2c04fd780963f02155c6bd06210a9615282ab06213cee2b68f2491fb21fc47e4895920a232c2b9481b9036225247bc90311ed170644d8f388103170479d407f80fe00040404fd5853e07227e9c01f06d13f4635c87b70e013f3e10783109e533ca44484fcd803e3e9a7e4c03d1f913f2e2e181ae8967172c2594fc987aa0e127e3c5c3035e0e4414484970e913f164508fb703593f0e01a8f089f8316fc24c83909f7f15a42784f8185161d7c13288591f013ef67d2807c91332264481882900f93eee0fe89989f733ab444d4fb7917221827a6c5cd0f9e3d347dac57f0d213ece00f8366895316142f544a78952129c28d4fb19f5617aa7d7c5eb1f5b0e3c7d5cf1711a13ea632c857f0e013e9e2c9846306d13e964178f1b90fe228c1c744c187823c6a25fc4bf0a1213027d1c45309793e8635c85a70b013e7e23283689f3b13cc1ca84ec87af169c23f83d69f37007c03e4f99806a3d127cbc2911f013e562df849f07213e4e7ba804b1f2323647c7c07d105b22e44164f8d80b6023a15bc5d300be0e8a15ac2b505fa0ada7c5c0311f13017c04748f9828e051400680d3011520d647c88349f0f12b41d14f85801a00240a04f8383aa06b4796807c9f0316dc02981ae9eff041414581af1efb04bc42f884391c6210a7bdc547072a12e2755c06b1d553de62a584bc9d6f0d1475b4f7787a2167430641498a0a13fc1a087d6828b052400881448e0b0b24382470b864a14ec77e470593ba0b3c4e946618216048232ec70b0af21c122bbc6610aee1972434c79f0a52029c7808637043a243447588689eeb16d42f541a58b56069223bc4770a353dce04c80b29ee31ae42d387029edf04cc088828505d53db619f834303953dae19e82ae9ed3042c0a14f678aea15dc3484f65920622641c74f638046085c0c24f618d723d327afc10b024d3d7604c80e2816f026405b4f5b8f4a1e8c4024f5986223d5e360825c8e971ae438347478e8e15f43a54f558baa072a7a9c3371d853d4622d854b0971240648c8871920221c27a7c7170e2627d27a6c5cd0f9e1d127a5c22b0462082405a4f498e8a1d0c15684ba9e8f0a8425d4f45813202d27a1c15101693d0622a86c49e7f226c477c90511dd)) (q (ReplayFast.packedGroup 6 0x91a8c1c72b1aa12336290881f119946060d982b4a2fb19fc8be517fa0aa09128bec3450fb145ee1a987c8a2f31b443698b72a2c714b48b151778a4622d28bac20310d145ce22d8114a2e3018c0e1516f91963e0c158516d8cd21f2e19985410f9545ae2f18e26a2d31524457516787de027a8b2c5a50341458e3fb8eae9f6b15f47da51618a521eca8afc1b5037e0bb28aec29d00ce3b3218fc0bf063d456e2a688ae833f16940cf51598a3e134c2aa5157833e16a42d287c0a21314e4884515589a611b23dac6370a521ed28a9c529119945463f8914f8de21ef2066c3ef019a027a40cc1bf1ed5205640c8814a29b191c31e8580a26714f4899514b864e1f228a4c31b0daa1ec28a1c0ad2285451e10380d50d1e0d14124434b85920d2a8a2c6690f95450e0548014a283062c0fb42f985f21eca480c9010f9144fe2e881c4a27b19fc1a2824500c6092248cc7150f9224643b3513b8b9a04a289cce6f0f9544de22b8114a26b07446ee51338e261f22898c2290b4a068a897c5e30d3944b60c5912922571edc115512983160a02893c4530975449626986d30ed129fe45a8a7e852b06a414a512380c60052890c66911d1447e3258eaea23b1934057822c91d323a43e5511b899e13d288cc3330f9239c40af51178c4e08b288ac3050455444e229848aa2230bfc115510f8a4e1b3c3d84e8f9d1e1ec248cc8211231393e1b084c91c9d443619b824888e311c428d510b8e3e1f22884c7150f9121e61278878a20f0344124490d8b52067a453c90d114e0fe2882c2290416195a6c0c03b033933fe095870d0565339e0d98242909720e44254ce59b02339c02b805519c9339e6c08cff00a6339a6c0c0470092012c6c04f2180920ebc2e1807d1e420e42750c46500523a841b4505b879a416a42bc59504c6215a880c59b2201440e01585951d4a3e9a73cc0611cf10906031824080e301c403e51018b8a1a943c0860ea0731a9c3084f298036408c7949038a0d311a483450ff8b560f3c21050fd8d4e242223ec06308f943ee2db87631e1d3e7e00d83b51f3d43a62d590e8a1bf00ec86f46bd86221af412e50f980ce0a740e450f790aa20b403b5067807616a413e81a2877b0ef483350f58b5600fc1c350f380323c92878c213062143be3118212a05b0064022902ca1db042c13b8126a1d7078c80f407180e201fa874c03f0709439e11a9098a1cb0eec21050e384ee0482870c56709d53d967b2884ea0af16741e884209cf700f473d44218072415a20fc41f08413dce0788f72a1bf07c42cf90dd84ee068a2cac2630b29436e2cd87810c1943662cb83669e5b16f400c80e71e5916562ca8186a1af0eac1c750d587d21892869c2510565215e42b82d29e5b08d403d8f2d035943463c983d90c29433e1df8382a19b175c0e350cb871e43267908078a18f03d404850c582020242861c28b132943061ed8ff8a17f00a413081869feb014c7fa50bd8202022a85dc5a9034542e60809000a16f00ac1d481871abe3dd285ac251067a0aca859c4ff097942c602e808ea15f167c0d04fe388a63f8a856c02b0b2e3e7c13090ab912e20740c342d590ae0b5282fc5c520bd42a6018808aa14f00c411850a58b2e06147528368a14716ac0d150a18b56068284fd0210936427640b889ea087041404b80212086408284dc031011142662db81d903593e4e02481d920450d5e405880106ae1582120c2410ba2072a23ec2411f2511ce23e8472a12f097c0925077a0ee0e2a810c055204135b62ea8d6ca12b1b842c04d6d855a35b244ec89d0719424e19a835c89fb156427e88bca123094413f508f8baa071a846c20f0b01422e1f383ef01693db67b69086a11312241c34faf8b6a16247d750878a9e059a842ce9b0bc9420e3ba8da8a103154c0ba507f8b8a166434f860ea0fb166c2e3876f0c1d41ee1a08310a0f3154c0b950779d4e227a83ac05b011141ce2d18386a06b014c81a507184f6122a26ec4dd1151413e3bc904ea05f1ae43b6902ea0df3c5c79c506d823a0452835c5870ebe17aa834c59306d1419e2408384a0cb153c19f8166a0c700cc2ce8382a0c3094414050258516409282fc6a50c193f1e0f6805d011936867e38da09f733ee41c845ef83da18422f6c5ef0ada17b282ec8d10bc939ee2448e7aa0b7017c77650538aa2059a1f5c3eb013d41366158c2d0a35411e3c384929db740cc2c480291db528362678a0ca06716242f450298b9e0e8a812cf3920073edc7e54ffd8b3218327e2cfc51e713fde300877b0f0e1b142c04fd185121d327e3cda503ae364a7c9c5d1038d001e41f80069f07175c1d14f6f8eda3f427a4c0571f8d3c2e0858f6e9e0717547a448f980c223e2780c0491f053bde1d88f929dbf1e7c77b4e998b6e411a243c5cd090d39b62dd903290b3012442c491580ae3ff2434c31d10d1242e0308ede92071ea473648fb80ce4132475c3ad2049238e0298ff6919f015c801470586921c12466c79f1e010bde29182f6918b1e8c78547bf8f7e3bd2461c53d1e0522e675d896082bf052c0af47b58f3e1ed20aec14b02b9056e0a5815a8f8f1e843e347cd8f421f323e4c7a10f911f163d087c4916b1e7c74c47b18f3e1ec23d9c79f0f651f2e3d087ca91530ecc829488d8eda40a241dc88d107521fe46288c2905f21fc41748199172) (ReplayFast.packedGroup 6 0x97c133874b18e143de74e8ead002e11841b48c59007e30841ef8186a1a320b446c882b1d5a005c2d985e90bd61a4c3a7875118e231e4868846108fe0da462c50d18f6e0c2c7d4865d1fef06541144f9f905a23644158e9d1d5a005c4ec8c590b120da42308ff70bd63e7c3ac8c749fef16c42da8c6d082a31727cfd06b18e2223463c49d9807e00f46108f1117d920760258049008e317461b8c090bae35aa35ad1ad002e31840a18c6517860114185814d0b0615d42d185a50b4231641148c2118e23e7c4ec8ba300820edc7fb846106d2225c417881d0b2a3154825807b0092011c35a504b829a03948db501f809601240238c5d186e407c6044ff798ca2e8c1db8c211fee412c42a9097a12e061a825c82d1dc2412c03d804b008e31746b58c08a097412c52a4ff7974630840a6820103f645740928c0904be0b8c023818710aa20b403d80e502e127666388c2118b2141c183851513b13e7e6108c5918e2141c183851503be2e8c4ecc02f17da124c142846904ce2762780c5a3079e17be1ff838287bf120423f8bed04ce31c20a1c151029e050c00a41f583aa01f20a1c04517860c2c1808017028631640fa81cd07be2e8c2f78c61076a3c042e285cb0b92171c61b824518ba31d40248f2121923f5a780cba318b231841da86ad0b320534308860f078a3174025861300f2039421781728c270ed441588291d5a3c5c7e68fd718e21dbc63a45ef87be2e8c0fa8045039a166435683d921a2184462a85cb03aa30da1efc1f5039a050c02285ef18c20f7c35691b30c2917be62c802f17da141c28a84c508ca123426285990a1e145435683dd0c2217242e38c5d18ea12e41d3849916d907d60a18c59002e01142cc830b0c2631842f7869f0c3617147808ba3006200bc1148c2117da196c2cb846507e20dac1ee88970c2220740fa90bf18a93c062f785c5008a166430d85810c2631840a18c59002e2f0c1da841518ba01c453cc04b076a20ac4148ead1e2e3f347e08c710d7231d235acc0922ba30da2f7c14318b2184c63085ef17460ed400b804517860c2c35686b5007608a4610859700e220ac7568fcd06ce31c41f885770f6e31e235ac14318b2184c63085ef17460ed4636801717860c2c18085070a2a2fb4020848d08ca01c44158ead1f3e15b452f81f103ce315461b82451e021ad411a8c5d082e2f5a2f7c61318c2050c62c80450b32141c28a802f17da123423286ad07ba29e42e585ee94f331b41858301186e09148d48bd7046a29e2309c14318b2005c5e1830b0602184c2d785c50b9617241228c5d0d6a3df68dc8ba28d6b3c848d54613808a16468d983d58b321ab41ec860c828701142cc830b007e00cc01e822918422e8c5f685910d6a0f540a18613236618327bbc69f0c3618347fb861082872fb45d1814d0b5e172c2e485c7186e317463a80491efa30240a184971f0a0a247e5886111420e4a790c151029a039407380e317ad2b361468adc8287053c0a681428d6b00cc5d1801718c20f4435a85cb0b92171c61b8c5d18ea126479046b5807a141c28a86ad07fe3ddc3fe85770dde123a309c6ab18f116462878515039a076c0e88c55186e3f5425985cb039231d46048289008e164463084bd093a3fb4421889f1fae31741df8eec8b230f543c98612808b0c2c11691ad18d22f0c8de8c59007e00cc6108ba3008a16440e681df03b607446328c55186e16741ea87930b96184a2c8c30b045a46b46348bc3237a3164022803f0066005c35a8c6518423d8c42a882d1746164403b8c5d076246fa03bcd6b00ed16466328c211ec63a74469884f1192085c2c88ba30a1e0c042d790f70762317420a85d70ba631b461b81fb18ea158434a8049035e2b3438a85e6a1ef30848df8ba28d6b00fc6108c6917863d8c42a882d109e232401e8bed00662e8c00b814d21ee1ad462e85cb0b8e30dc63a8fcb1efa0a247c28c088d6b16746108c691ec62154416884f0b2243dc62e86b50d4e3ddc8d9c78d18f11ad663485190a1e141c28a890318da160430c85bb0d6943de4828077882e30245eb80e700ed01160198ba3007e308400b830b060231848d983af0772317463284170b923afc5eb804501ce43dc0e681d1038e30da8d9c0331746318401f8c21042e005c2878515237e07340ef81db03a2319462a8c371faa12cc63a84bd236630228dfd1b51ec546f65e18c690a32141c1af83f5081625928ddc8ff06cd01de0238076a373053408091b78ace05ca87bd0f71ec546d642a882d00e146ce24e89b28d6b1ad443551b1853a3e128c9c53b232546a60a8814d235146be25582b2a35b053c0a88014a3570eac79251a981ee038a462c5311189427624c909d1f8122162d185a1091521c62a58733027a12f2149c32105260d3443888848c431ea4310851aa34f047c37b8490a34b04d409d8014a34712fc261845309e5468622984e10919467e1068248a33b191431d8580a3371ba437d8580a33314e488491979aaa15628cac57d0aea1c1a884c32d221103a627a80e9107720ec463519382be087e21d85588437087c179821aa32339bc73983330f96057c33180bf084941062a390410849463e1f3840aa31b37e46fe83b51a11462e37787bca31306cc12347b58a52229c3da51878a8e0e7c21251858d1e091a125c72b0a921f5a123c24b05fe))) (q (q (ReplayFast.packedGroup 6 0x412c62e8c6518da16c4792483d808a01ac6138065001201e46348415192e20f461b4c978776207241ecc6d107a011402186b518822184416807b188b31941db8c58988316f40d68c3d846a2f5a617c3bb02ad292e03d902d1495309e6328bc3008a01945eb806b186e010c03c8c69184e30ae796841518d9309e1d283b702ae31624ecceb90f65071675487b282af0ffc6a9407998d207340e281571f2e27645f2804500d601e24eccc6503be308203cc07902af055c5d14079838a16ec0e6904b18ba319480f81df0b6a30841c78be511461ad45e1882f003201e22ddcc6503c231520e2c1cd0a0e16640e285c70b76186c34f907f177a1dd43b787bd084e195a2ddcc6d02ae07346138be5174627640228c2f00d631742dd83a50d5a1f522ddc5bb02ae07346138be517462f0c00c804500861ad486549d9838a07342cc8f76838b07140ab81cd184e2f945d1804500ce30bc4ec804500d214642878061084907160e283010b96143c2e285611856055c5d18c2f18f21aac1ad856b101130ae0ab8ba30b9630bc3c78c78838b07340e289c7985631e20e2c1cd0b32309c5f280450012068c0ab8ba306160c0418385150566271c6178063038a092430d85810dca1b12617cc3703aa31524e3c1cd0b32271a5f2c03717c9309e0ab8ba302ae309c6178c20985716646154c2f8b9616640e681db18aa31e4615c78f1edd309e61b8c2103a22e8a5fcc81b20292f962d282270341055e0ab81cd07ba43120abcc6502ae07345f28c3703ae31525f2c05d17c92fa62038f4282af055c5f4805b18112fa60e68be59ff601120abc157125f0024016804490fb141c2bb865b0b421ef20abc1010bde04ac0e6850f0a0e14540488089074a0f6c1ee83c70086016402e84bb125e123443e8be50b4a06841138be9192e2fe46548157196d2fa62db8bd71786318462e904317d92f9628a8507091a143c09584bb17ca2fa46138157185e074c65b4c279952074c6154be9984e074c64b4be597f2074c5f2487d8a2a141c246850f025612ec6228c41187a2fa40abc49b08ca287a0aac15502ae21f284ec75b213943de05a86b4a1c70c2c0a880b5017200dc11550cd81fa00b404650c9829e0544035801490a3165c01588510309425e0f0807ea0e315040af50518b0a07642f4504b98ca0ec462e504980d643327cbcc3703b231927bbc5c70efa271a4ecc5c513b1046e2cc83070a2a17147bb4007800e046a652c14d02e52ef62cc8610922b0ebc48a4a4b829e006c41e90e31779271e356860e8d6b0114185850f060214540a68bc30d6a2f5c0738ba300b6017402f91b91812090c62e8c610976126c52580c5138d1ad6032806118123174287851520961ad46304c93806242f2647cc8f1f2e0ea41d98ca4991f323c64b83ad19253e5e7cb8ca88bdf168c01983d30bdd3e5e1d38cb69edf1aac3074f3b8fba1ef2791c07b10563ab479d83669e43150488c4bc184c227524ecc599060e145430d907f0b021e243be86c48f0f166428386110c2a15ec3c3878d0f7a195a41ec01d00322f0240bc04b1e463f5a038c01900e11d2e00c91b48543012c1c84143829e00ec09140778c363cba022c0451786050c6328077054231543a58ba3003207841dc8071105620b47568e9d11b21d8c40b8c590b123e9c7878f9f18e216bc2d88c750b421ae48248c6c902f053c0a889d900291d2e1508301029a04040b883df82e615ac1ae42a180ee050c632814f029a1d2c0a08289053a0a8461b8c75235a20f440b90d10eae41147cf804911a62e8c75683de925f053c2838515024641c4090474b8e9646b2446cc59103b168c2f7474b981201dc0a18c65178601143a58c37103a20f61dc83b3174600cc62c481d902e16dc86884c517860c2c2838515103a31d441e85e90bd61a4c3a7875d18e231e42d086b90f6e2234381811f04f2123411483790aed20f600b88d311b23ab441683df00e22e8a40ec7571f2d205e0e981d9184200c45d1474b981231943a58033005e41441ef8c5917da31d444983b308ca1d5c24e88168e97207462e85d718ca434400b8c09098a0c2c28783010a2a2e8c1dc883d18b21d2c63a84bd093a3e0c2198ebf1e4224ba3a5cfd5039a078c0388c2110563ab474e8fa706d2061c638846104be16843b9874a907b011c1dc90d1002e143c180803f007a30845f681df020a408c415882d107a3a7446c818704ce31c47cf8c750ee61ae414f8f6f1f421d1430d87d89f3f16cc3ab85ea903b3024262850f0a2a0e2435ac49b097625a21efc033005e31644548bec80ef050c6328c61235a01dc1ef8c5d1efa07340f083b103b2315461b8fd518ea012c00b814d209646c460490c91f290f7e03b814318ca0f7c35a8ba287bf01dc0e691ad028631940188c2103a60f7a35ac1cd03b20f7e61b85d7038e0c2c1808ebe80ef050c63291ad21a21ad400b8c61178601141858507103a0e948dc8ba3076e0ec462c8c5d007e0ffc1148c2106fe11fc1ef818710aa20b403b857b0cbe196c35787bc903b31848dc814318ca46b486886b5002e31840228ba3103a43dc7cf909718a943de825807aa1a316242c58c59007e308284bc82b1d3a3ab400b90d118ea1dfc87b915d18b2425c01d8bed20d231c435c82790e0d425e00b8c21212e01028aec017007e00f46108bed030e) (ReplayFast.packedGroup 6 0x1534604488d80be22327c7c02b21b13e0e29391489efb0ed47e64f77805241a26b6c4af1ad90ef601e83bc9edf01547ca4e6d8a9e39b243ec5a710f93d9601f90a09e9301ac7c141a5807e0692796c3331ce639bc2a08f2302ba1c3409584bc9e5314842ad4f279aa63f9c1144f258ad6112a791c3330f913bbe0d98f6a9d7314f48854ea38a860d043eb4e858a8239cc737815d051e1f22736c34301c2059a673c5390ab132a61298c36992f460c647c80b1d6d2f2e33f87e501792f265e58bc90a3531d609e9064909321240ae484b85860d42010c15f109603aa003c0970042001a638c53b0f42156c6b388bb0cc639cc7a980bf02bd31b61f388650caa3a8c11885a7007e3ba437e81a298d31564632cd550f9131862638e8498bb0cf46734c59864e448262ac551068e1f5a622c6f10f75310633e80bc987b0c140c5822a986f09141248099224530ae88a82809843062c88a912898131a2439487d297db018c7aa4be98caa3bca5ebc6830b012f1e413815e97871ca47ec4bbb868e414a53cc3e707fa146a525c1e31fa9271e00f85890b6a01f477b882b10523ab478b836909960a82497c0f11f3119b630c866c920b012484c48b78b123f343ae9084911b0f1c866487d807a4222260c585116d0f3682d8547079a167426090630a5e114c80b48518056165c1b443bf8b3a0efc867806b070a3bb441ec52f07ce3f8a40ec05b0fb5205e8108fb71fe91e1e0a7815110f9184e25587468b231edc1e2c56510010e662d987510bd50c0679381ac82531d742f540f38516411203fc3ff0cad01e603f8ba3020224bc63480790732011203cc0f3125e01e4634808502522482079c3c50b22011435a80f300be31a449585ef191d03ce2c8804518d203cc02f83008177165c05d4591925e0e6463443d5815e195a1e4c2b31d690f1603f8f7c817700ac05d439981fa2fa20c2c02b0b2e0612180c5190a1e0164212412981ca2fa435a411b880e195a079c59906160c0430d869f0b8a1604308860d01e61a4420d81b5048503ce2878301060e145439187d721b61b1205dc3671d4a061203fcc6901e602ec62e8129009601fc2cc807902a21ab40f58c5902360f644288c61003e3174025850f0a2a011435a807b102e20a43098a7918ea232478b85c71e92183c61b81b900ce12ec3a4411b98d201fc07981eb18b2007c05d8c5d0252012c03c811b07e2101c35a8f22823731a407980bb18ba04a403f81eb18b21ab42cc807902a2046c630839901ca43da1ccc01f009601ec40b86131d2631d208dc6ad0a32143c2b3844b01f2046c21241eb87a22072094c3a50756223205dc0f318d207ac05d8c61076a325c62c40bb83d60e94094806517ae03cc8648c37009201fc03c8c69023631b4620823510ba20d405d86b5018e2f0a05dc3a52192172403781510d5a101c1ea878701761e4c11381f683d704a40328bd701e6432461b804900fe01e463481eb18c20f2408d8c6d1e5a31045e18861149620b45e3807a83d704a40328bd701e6432461b804900f207ac6158bc283d704a418080f321920c2c0328243186e012403f85c918d2166403c850f14963fa403e8c59105620a475688c91f4e31046388c6d0c361a7c348858107321ae486d87d6825346b4079c07f18d20024022803918b203cc1d583b518ba31842e4859081e70024022803517da00dc610803918b2005c03f807918d203cc62e812903d63154856883d18c2011c4828c08825303cc1e28c5c81e70024022803517da00dc610803918b2005c634807f00f2012c41e8c5503d630dc07985c5025208cc5dd40f3986e31b40798e6d17ad07ae2e581eb138d20f641e8f8f10a92eee2e18fc481e70c2c1808245008a05440a680f301c504a62cc85070c361a7c2c086910252195c0588658907b165c85f43c580fe01bc63485c90012011401b8599029e143c28a814d0d5a0f147778bbd0c1a07dc3be82e10f26050425e407f98d220f403f83a51fce311203fc07f18c921f601b801480ff20f443e807f18d231642d190e480ff20f403c8c6902a201fc004804310a3101c5f480bb01ca0854113885080ff21f420a807f10fa20f4037807906160c041228c3718da01248d68035006e2fb40fd8f2918c20f0c20b8c3d15a521464288c2080ff21f441e90c9006e01fc20a80e500de0c2c180814d082e09248248eb504020b740b8407f907a21f4864803517da01e443e807f10563ab44548c610786258a43ec83d18d22eec30d887c984f3eb48354bc781ca2fa243ec07918d2054462e804b0b6a2f1c525807b105620b47568e9d11b2309c20380bb007200d48688c5917da17a47ba836920d21a4c3a7846118e23ea443e4c2780f231a410a8227047e3082525c15114952f1e0258c6902a203945e38017003e02d42048c58978f03946348be901ca2f1a5ddc83d18d22eec0728c5d00962fa400b8bc78b6a01e463480371842101c05c82151eca08fa5ddc83d00f231a40a88c271497005c00f801d18b230842048227017520f60228a4b00c630dc41e904b18ca2eec00c8bc2977716dc35a80791e4a3172525c83d14963172094cbbb195204a25ddc50f06020c1c28a86c50f6e1f5a525c0450086002435a807918ca0ec42da90f30b6a0ec403c8bbb1f4a292c84b8bc6996f16241b34ca98c361f3c3508690984f)) (q (ReplayFast.packedGroup 6 0x4a760db8580a53706dc12347cd8e3e1f32822c2510dea1b948224fcf8f523f3a11dc23b05614a66343868d0b014a5e22984e10a5e0db42455295827204cc00a529381c239b4948d0ef00ce090a8cfc0e11cda467c8d250f78f4e43da947c035006e0a1a877c249048617440e44f3b8de23cea775c52f1dd5027604e90eea51b14cc779863f22754a2e05c8d468c2f1ae430b8700a37f0d1c09e91bea513116c28d435386a64a1e18a834ea50b151c91f46bb85064a0c35d870099ff15041998e731cde33fa941c27f0b520a0a81bc70d0985058e0b19036a50310c4279527f80d2051a831c25120c549f60d381f6a4f70a042d29148a4f307e4100805d039549b6936835c8c9314cc32487c09d2f169474b5277864e0d3a93ac061028149ce08e91b0a46f1fa4901520b89c639da8e1c54b02cd36962f0869c9ac717543a242c783520b1c6b14d0383ba377267dc33b1b4933a667d8ce903ba340a89ac5130a0a12326d2c7eb238521262e292368a7f1c5c227853f1091364e924802d241533ae6758da5226a3442675cceb03b2077c6c948dd827204cc79e48d591ba2352938c05900ba090a139c30504e608aa89dcc55227602f2937c24900ee090a936c33902e54446888835ca4d71e8c852822b0a0e09e43e052699a2e37840e88da899d733ac0e98cf8a4cf0e1c87a8039045148660ca9218a4cb1f8c19d835ca4c712540178011024549862e88690a4bf1bec32887baa4bb172c307525b8fea192c35952598b96080292bc4590e4a1b948aa5145a29a45142c051d38f0220025d1c3330a82474c3e545bb8b762e8a92ac423097d494e12882aea197016c86552519e1a0c42927c1a919f1088e1118310a49b478c68b524b920e39bc75c5249805a0222923d1b1210d491632b8f4aa48713fc2818424a4832e9462b81e118cd48fe1f38424a47b145c212523b80b6050291ccc57187207545d252378b8e158291acf0d1eba08b2919c1a9058e37528f8d1f11a0d48c66468cd303c22ee2917c5d500c6071a916c5c70e8948ae00580e288bf117c28d52298cc6456a003c467000d30262a68c0917ae1f62913c53f06663ae409691d29ce30cbc7385225866244ca911c271062148861f183f8a43f37ac68381db1b3d487602d8146a43717347da8744a43300b4114521780c23c3290ac1971855484e02d805902cd484602d9075001a051a907c05d039148366a08d0f01ce35a2905c00f0169482610081f9240f01747aa5205a0020a1a742c02f050d39c63348e851ce21f2a901c72d18a948062318e34a3ff14f47e651fd8c8616028fdcf8520e947e61038ec8a3ef0d0c73e50178c8e405a764c3431d911c76182827e8e371c6c38e905d90d6417281fd03f227e3ad40e1917123eb019c82051f3a07a3ad40e18067097d47c667b81d31a6903960728178a3c309448798e7f0f4e4782120c551068e09028f7c253021609fa8f6c431012147ae1828284a3d30c5c3d851e78e7e1582764c6811d91479632587ef1889478e6a380e71ae1476e29991daa3c3094473f833d0f5241128efc18b0461477637a8193050d476e1f3840b084e43a28d6c20f228909068d68241213147663db8286a38719f48e151d78c923bca8eac60b0f3932a617e83051951474e738815c99ff3c8c67f815ca3a343a428085110815473e30386b2a39b19fc05e488b864e222a18fc7cb063e41c28e5c2fd04fd47263d4820b062143ce0cb86f505013a162a090f29117241c4888e851115471e02c808ca3571cb48d551c5832e1bd414351c38a9a1f628d8c0df236141a60c581f8991f41a464751c1865e057a06ec14f04a639f206bc0dd01ad46fe39f82b29ac7358c8b88dd4a0cb031419790648d931b2444a51bd80ce071a8dcc701050546de1828244a36b186c11551b3860a09c411451b181b200528d6d02b1daa018c5dd500f89ce403a120c2411daa019c0b351ab8a9a1f5a8d4c3050616442a8b0c3050501035e06b8014a2bb23ec141515584aa1b125fccbf91eed45261408283007606828a2c3ed0c49448e1298014a1131cf48445121841a005288cc1b501ba091a87dc24521f60922885d08d062143ee03181c8a1ef095418850f3818a057a873c3710dfe16b286cc5790aea1d22821d0430509435e188820b0b0143460338ed4a19f00e41c350cd8026051a35fc6bf0b01432e02c8bbaa19301740e14e83840e01e47418228a17f027410950b7832a08c2852c22b214309b418850998aa20d1c2b050978a4e18cc3d9508b8d161602844c7370b01421610590d4a0d31cb46a850658a7e057a434c31722a621a448882f5104a0d3a831c33f0621414e096853f02b941463189160a097064c100436f86de16b2822c581205a07041585043860a08ba816c7270e62160233cc6730cf2160280fc18b0401405e0cb9015840e08aa807c395097d3fee33a867b0b01359e198912092330cb448c47a18f42359a4e3c3a9138d22de1dc88b6902f170c40b45918f0616426abc3b51aad3fa62db905083eb01240fa4fd98a3e45527eac597216d13761d984dc9f5f0ea47d74fcd86624512630c53718c113062d884c0877f43241df43998b0e0e627e2c04b21ad3ede0eb90fa9f270ee47c94fa5806a422a7ccc061201d3e5e02490e69f2b00ac8524a0d89aa2832791c5411e453ae61968eb89813) (ReplayFast.packedGroup 6 0x2abc8848aaa951f45c484790d281d313d4460883901d203ac547807514d92a3e27a88c1107203ac03a935b151d253e199919288bf1aec22f83091b0902de5b58553086241ec21586af0d62253c6c382010322105c2a984f3100a02dc506841988320d640b981611026491a05bc201032202dc2a98e119bb213cc6a0ce071a8238749ae83f51411253e20b86b116d6154c218894f1b0f1fd40bc494f8aa613cc0b980e101be05846c3894f12a5361e0e3857d1b0d37666a9837f1bb2169c1434d8780c6071c8b8857504a21c048a449539bfa361c67c8ddb26ba4094708494f99f2410a4a6c5f30395252e2cd859f050114964a5894f129a254c292919896d70d6c9b649018e2a1c7c5b5429992020a629c3c9fb098e27f29c2cea90f613776290851f15312a7e01f8ddc953703840b94a8595362a7c8cc8a849293466c3e049478ff64db24a2c947129246644a2538394ce14e42ac88bb1cde295e52b8a63244a298222fc45f0d7531a629c8c68a7030a343ac8af088bf094c184825508bd4dfe199832b13e94df681584b8a6f70cbc6ca53799aa60a1a836d06d03f54dde28180e2a6d7047c0c88040a0db4dac0ff421f84a641b20adc53b043e056a9baced3048d4dbe118822b1e960c1436d40e39aa6038a9b5c27726d5471e37f8280953b148c2908a9ca19f1bac7a040e3891a09f4245400b80160024071447188f611c2074c0e914ba029c52a4aa38a46147c551507b88724dba554c3171552133c5554e4f8b460dfa6f3c7171c9d36c62d190ce9b37017c018808c887710ec0ae4d958a76087c0ae4d1d89a6259a684cd09099e134c50f4cf38062471a676c7a504a241ea674ccf31a3a33b40e981df19d1347667981e103ae33a2676cced03b23652679ccf31a3a073c0ed8ce89a3b379c0e88d1c99e736c46cd81d519e5410e4cc84d51345377601c803d2085342651584c7144533e66848dd51bba078467c4d09a6ea34440eb8d08a6eb07640ea8dfea6e7167c2cd8f4b046208ac01a91eaa6e301840319252a6df1fac9b6c55302f14dae6a9827909214da68918310a6cf21fc2ad4e1f846a387a9b2c57d0aea1c029b1c98b09a626129b0d0f722894d7e269899ca6bb386c68783b11c214d6e05380e8852b0ca414a4b898a46148428f8b88a6b326e426789b2a6af14442124a0d941a28ac2668a10a3730a0c35c91b8a26f05848d88253226d46e694191b8a19b21fc27a47b5801e4332379c637063a1ed2371c6e30de51bbe29886eea68f05349a38166a6ab019c25d53538a623c143de535183821a34123426b8d8e09aa9a7c37109152cee0bd8b3aa69b1d4c7164f5984263d6214dc3110536090a9a5c5a90e0548ae02c922b01154d1e6048310a4eb4d2493a51dd85ce4772604c2a7268d1c8e3918c08a693004c00880e28d7f1afc28d46ed8ca21bb43dd534782223d5a9a2c0671da11f3619687cca687152c7d15341867a4b6299fc17b1b512436486819f0f754c1619a9304a67b08d46f0533b85d6380a99cc5471e594cde09e8e6ca66b0c5c76f5333a65e1c22998c13b073e01b2997c72508b212e2996c7250e5e4532995c45b022a0c2428d4f198ba63c62010c0c500414ca62ba85a524f14c9e26184ea84d7045c13552c58a8e4b12983c335260d4c7e0c6931ea64b1b843de53238b4a195a990c71709961da289dceaf0c8244ea43cc32910f14c7e0588228a5ef0cec3f492f68d871b0c22d825ca63b195436f886484d3093c134531b83660cf474a445d88ba1b12149c24f057a0a4a98cc7a704b60c4298bc013001a02d298ac01301690c7e7398e6f063d4c4e273844aa623198c3e247cd8a7a1f32987c41b0d654c3618d905091ab235431c530b8836421a984c33905da0d72983c7f3260b0b7c1ae518b8a62462a981c7f325ed4c060c680b104614bfe3fd92f6a5fb15d434851e78a66479a97dc6270d8e1f0297cc33725ef0ba41ae51e78c9e1bb43dc50958682479a31fc5331de61ef431f864f21294bd619a82dd06b94bce2e485808ddf1bbc3dc52f18fbe3102977c7dd24054bb60d98c5d048e08ee182823aa2ff0cf40d982dd25da213448d8f230f961c34331917ea5db0b74199854120e2057405f812b047b08f462e52eb8fd21f5a8dbc15b0256460477787cf236d46ae1a091aa847b0c14777409d847a0272974c1b320aa46040b08c5ca5cf1fa475b52e58fd64732971c1bf04854b861518242a5bf095c18852dd845600dc2cf81a2a5b71b8c7a052d99ce639bc67f8305063d4b5e2cf8230a5ab39b47698680a5a70c841a6431f86660c7a829c32b20a54b46103929386864a4a967c11104b9428e01f90a2a59b05ec6da52cb8b361c0a964c00d00220222379c6f30b011b7e116822b006e42ea36dc037006a09fa2b7c6df0ade1b6a963c31504313b2e1a18ecaa1171a1484552c5884a0e54225461d8c3a1092961c00902454b0693d87c0a57f3c2494f52bd850600ec14052bb805e07da95ccf091cd94ade19b835ca56b1f8c75b52b38a820ccc0ae52b18dfa14c43e05071866641c2957d29f006209fa956c55101c239b43478d51255748fc21388ca8d03038434052a98cc602fc12346818d02091a760c4e108a60db4760481982722062953c5a10cb14a960cd828684771f3c11d52a3841a459a950c5490ac14a7e13f92830341)))) (q (q (q (ReplayFast.packedGroup 6 0x371c1d38dbe8a571fdc3de44df8a56137c73b4f87910a195c3d48f8699cf14e418b83270ab622ec45e88c71cde39d4412914b0f620d3438686c705761e6a3aac31719ce31a445e88c71cea20948f48755069932a612a9299195145be18b863305f24a1a8b3c7f31d5d451634c91399046230288bc2cb1cb14456652883ca16f1fd48eb506da19a222280cc7f323153eae6aa84f49cb3396488d46f98c9e1be43e04f9d866644ca7b0c537099e1562272c4e502e5197e19b82491ea6083c32f4ec5866231a270fc2dd25d1386e1a18ec48b231abc2c849c78096271a709c76d1ec1117606d92a284b7096c22e4c718d0e46b2185c30b222e01e20aac33318e1052e0a581549c1315048c8484580ae21124ecc52313b13816034916e9bcf27dc26889fa9b63053c98c40b7887202da6c2c59b24292a1629c8a850ab1295e2568a569ad326746a0c4d1133134c626a90189a5739ec13f4d259ad22abe70f8dda950f2a1c8cc8aae9a230c743d84ab98a7214ec55c488b9116454a55fc5390a7614dc55f4d0d8b4e0e1a58ec0671ed12b2e239847105052b0e06291c0816f02dc83c4a9f8a8e12ea536cfdf04fd2996284935694af01a41d14a0d801e00240594947a35a4a7221dc43b0ab525162eb8580927b28f426a8a14925b10246d846f39da612e205bc6a9016d03a653280e907620edc70240e99c120eac70940b78aa603a405b46bb9f563f12292ce1b1a1e07846fe44198dea106222fca9f070110660cb85ac81c716041059144816f02dc071907b0aa610c422f854f0a4a10ac35d842507de1abc20c88050672421c9b784f1032a469220cc41909e51aee35d8339210e12b427846bb900a10647ce452586b61aec279445f886202dc2a7842b01c641ec2a9845f083220141ad86af26de1494212851126ed149605b842b0862038c2a9907b08be1064402835b06721abc9b786b1203e421c7a98ff319f2410c27a88bb1cde269c034814d032e065452b839d026a3cf49b0445f886202dc2a7842b01c641ec9b683391ea60d6c843845f084a0fbc35786b120c6407c88a8231045a065446e852488bf154c05b854f08564db43fa833906b6038c29a9087029a1abc206845f1f8642dc784421192a234946958d3081c71aa44a380b70a9e10ac07184c5086229b483d8553127a1fd419c835b210e2a7405c84f118ea114c256842507c6140c1f786b1234a13d408f88bb117a39bc73a82110d8e11fc9b5892d128a1bcc5338acb23322b0a496c92d153a36144de8a0d00ea29966888d0b07523432506cb2523322c7249eca6d20f6154c242d139100908469bc849281c7251c354855320f602dc2a78a6d086244e44028339210e0d6c0a6842b153a02e43588211084a1444281851707da0fbc07191ef040224f437f86eb0b023504506848d04fe0e0c18280090492051c8f98cf920861212506c11f04ea00541888067048e084a49ec5110a06038c100851707de02e454e90871c0e458408f82491c2246949298a0d19f212169068944842302dc53684310aa641ec2a79139100a0ce41ad842b0d621abc20682110dfe1bac5328453073a379c49e8485120616026f3cec9061a46a249ecff320da24f2532ca9d1e922834123906d19f24e0a108c40d0a9e05341088d53050e0a0418484768423421c03488cb017208442ba904b0746299449eccf9208624f2108c491023a047c03488cb1bce114c1ce9155002a160410891669bcf3d248368de6a2731abc9584e078a22140c2474de782ca4524128927e94db251c5364dd9a6ce246a632cc650ab52a1689c88ba94e314e48a54a6fa27e071c19f8139210d29b65b580b720f610ac21886a90d62381c0ff820103224db43fa833924a646248cf8d0909ea22ec45e8e6f1cea34242a984f3171237646c28747150a29c45398a6f14da379c5355253a10e019c2a7814d1fe6109428b83ed07de084c9b44ff39d6a31d47a44e0788562dac2188dd90d621aa405b855309e6381c96a824714ca342449e4a658a9e31d47558a5d9fe61092379ca5d14ca029c3794e078aa613cc6ec9115127b02e470d8d0f1c0e48341db893ca26f14e419383151dfd44568218d0919f231d48f950fb8a7228fa292d20d26ba1492867c539064e3bfa72ccefb06a135069a882131c21043e0878122951f0c9c3d0495380c62a3a05bc0b720f124de182825121f505960068253023a4a7a05bc553016e03a63fd8178816f2dac05b86b11cb210c44a9907b016e1abc958842b153a1314358816102ca037c06c80e116d602fc5478cf924a625140749063126e047c0ca8d4108fe0a1a6a0c11f032a01024a9c0b70d6205840b280df01c2153c5b5842b08621abc20b9127141a254c100901f1aa602e46a04953951e254a72cce590401418e05a8195222a1b6a72cc191126f49cc89b421f88ae087a49ac255219d0e5e1cb85d8925b24b449b89350a7223344914e11829a418a35dc8050833192c95840b7928e10ac83c80b726da1fd41ad84310aa605342a780d90a6a13cc35786b1082e104435d8231032a10645068e108d7724bc05a928f04e61aea724c5390ab5390606d82071d1a08ac01b80b492a3254472483ab1cb134ae1d48d2a92a30ec41db8e408a4b14944a84da39bfa343c0ed8da2a04b0c5c93b4d8780963eba05bc947016d36165429153150e) (ReplayFast.packedGroup 6 0xdac74581b082970e9c2c1905b222223fc7304109817618042ce85990b3e1df42e387751caa2c241d3805d0392397c399905a820f05f405d859d0efa1dec3ba8e391c6a0ed469080bb0eea1dec3b7877d0b3238e42ce8e35074e1e7c04686010b3e17fc2c18a911c6e36d471d8e3f082e232c82d888d005618c431486330f5a1eac6b98d8b082a1ccc6a4836b009a025c71e8eab111e20346f5883107ca04240838235019208140a5417d82fa0d2c16a8a0482fb0d2c0be89bb017618042ce85990b3e1df43bd8231031246346fc8dfd111a0e9c6fd41898b321dbc2cf877d185605f41a580bb0b3a160c3bd87750e9e0b241618b350e662d4c6d48e2d1c1e388c0ed8463074e06242668d170ade214a0c4c02b031115be75388f109b215bc24b905b1cc105f62cf87750cce36a405d808d0c0216742cc859f0bfe160c3be876f0ef61d3c0be8e1d1c16380458383a7039e344c70a8ddf1592416a0bec17d02f618d410b87b9231a076c6858d1506d6206c2b747b98f8e0dac3dc88931c4223c42b747c79bf234fc0e780fd005a3f1c6eb47b9874e0dac44988f10ade385c4468d448ddf36fc6e984631b95199e2ce876f0ef61dd47118e2d08c6383a1a5c0bb011a0b542ce85990b3e1df43b7877b0eea311437786ed23ce1ee4296834b0cce1f1c5458ac505922c2a562cb4f06c218d47054a8b89a2388a3e3c7c7169a18d471447c785924b32333c7c70cce2c5a3e3c7c7164e2c5426882c91c711f1e1b087c70592464458c47c786c238d21a5c34b16222c845918b1f09a20d847268e3304c636e21a5ca8b069618d459c8b6902f613446e5434b86960d8459c8b6902f613446e4434b9c9636f42688b3a81770b542cc85ff0ede1dd405d834b0f762d921a5c0bb011a18042ce85990bfe1dbc3bd877506962c0437786ed23ce2bdc56287c715e90d2e3ba877b0ede1df42ff85990b3a023405d866706952c2e0bd8a019b6636ac2318dae86970d2c5a486ef0dda479c59f8b13167a1f1e31a8b0a8697311450940bb811a0b54300859d0b32167c2ff85830efa1dbc3ba8d7d13ee0d2c05d8ae11a3e0b0c59840bb86961dd43be85ff0b3e16642ce860105aa02344fb87c715de0af471a8e3b1b6a18c431980ba8f8f1dd43be85ff05aa199c4fb434b811a1dd43b7877d0bfe167c2cc859d0c020b546be89f70e1a1ccc3968d8f06962c0c333c2c91c050d2e38687750ede1df42c185ff0b3e16642ce8601011a0b546be89f70e661cb46c78317064e280457c82c9069638d471f8e3b1b6a220436686310c5239bc7c787c7111e199c4354a018bfe0b544fb870d1401363e5a58a01168135f64fb825f0b06347c6be906113c935f616189989a3f38d471d8db50c6218cc01591ba9523347c71c4a01864e14f48bd90248993396c4658eab1b1e0a2c6f8408d8c0217ec4d085fb05aa132450082c313de1dbc3be859f20c20232264c4c90eea1dbc3be859d0ef617fc2fd8e3915222dbc68fd2011c7d1326046876f0efa167c14387750bfe17ec2ce86010ef638e454889a11442132451487331a3e34640178d7d1c692a463bd859d011a469c3be87750bfe17ec3008e391c6a2a446bec3a7076a38dc7c48d20811b17ec4ed85ff0bf602345074b298a7237648a5408d8bf60b545008d7d0eea1dbc3be82c91c7e1dd43bd877d0b3217fc2cf85fb0b3a18046be82c91c7238d471d8db5074e0ed473b817b1c6e3484046888d04622ca2888c59d0b3e372c6df8dc7076a416c67b4d7d8c0217ec4d0408d9a4236d471b826700be35f4017842d011939de1fa8d211c6e22346a44d1f9cee0ed47558dab03a2378a68ccd1908c6347a6f7cdef074e37b216ac7750ede166416a91109aab14ec2ad8d551e4544463dd897085ab0b542fd896c9a8335046944e77876a0ebc71881db1b6d39967328cf7039e3482732d21f1a523d241d38d2e9b4f1444281848a961739947354b0783b6369a16ac7750b320b5471449b58056073c4da8df710aa118c220cee106d50b563ba877b0efa2c2c3b785830bfe167c2cc859d0c020b542208ac6936b06240e782631bed26b66e38def039e38da491c53918c911063198923160e11044d689b5099a13444d98e77136137d6297848a924718cc1f88091222237d4491863300ea34a467b8d211a7223fe015846304c623fa6fac633135935066df81db1c692c2e2cc859f0efa1dd458586330c6244444d748ff91fe0daa585c5990eea38a2584ce3b1b9e073c6fa4ac98e663aaa563c77b0eea388a4cdce391b96076c69942d58c0216742cc85fb0b3e1df43b787752312266c21482d486c7004496142d58eea1dec3b7877d0bfe167c2fd85990b3a18048c4899b0b061d3c1b182d512d635043a78349235218cc4b59111158a2b1c266852f22262b22583c0af04610b561f88e511cce46b472886d51c72372c1a4802b05aa061a1b1c7750ef61dbc3be85ff0b3e17ec2cc859d0c0246244cd83490b061d3c57e8b0b161239448e08b0706c6372c7338e390daa467a8e0cafd16162c2472883f108c246b66e58e671c7200ac2ca8ea59d4a0daa584c4d1099a2c1c73b8b08933726844cd863106921d3c8d4ce6b1c76373c72a82630056467e16a85949ccb39942318e54a32313447284f359e6a15ba8c4c6010ede16643ba87bb134939de29791129b8f)) (q (ReplayFast.packedGroup 6 0x2fac627828f093e099459946cd8eb20a343668c1b17c630442c382650d6e23d47e546cd8eb240d442f887b0d9a127c65888fd17e91b3614687a31efe2d8459987210d9a2ffa24ec50d0a26130c3aa830906060abc1d287fd101a329c8748c7f18863044659881b051612747bf8b5f17ea12243cd43bd8b560ef242bcc8d0eb2338a40dc7570ec6322a3e3c0310f8e06aa406c3ad18c51ff63fe83a9075a32523fecca7076632423e3c3a50add1ee6210822c8f5b17bc66a47ab83e6319a1e5c52319cd0f060d5805f074a324a0d5c1f318ce1ee40f781e5039a06aa161cc7f00ae30ea13ec7590eae32020d5c8c906060c2461c8c570b6e40d460582c311a63ab43d582b118ee0a340408fcb0356013c62f8bd904fa0f2c25688f884fb315c63b875900621e94631827d18b616ac1e0842307062d6c637866908562d5a13ec00100623e0476e8fa717de1184639827d1ebd1eae4648c57206a302c78b8f3918be0f1c46542c3a06a302c2db87a50f5641ac63b8c730f5a318c15b8771095e317c16187468f7307bc0f281f3039a1e8c44788d118ce30e462b85b720d631cc2d487ab18ee1eb463183d70ee2316c758858908c20da4241802917dd1eb62db8fb70ec6316c25485ef18d51eae2db87590bd612a42c48c6b0bde316a3bdc7a90f4e16ac2c0476f8ad620023aac5b50b6e310a377c5ef19591b666558c9907562eba35fc5890b0e327a333c7fb05ca4ada32fc63113b1170e2c483a91ee916f62e285d103f5163e23185930db9137e24c85bf0e4113662db85ea8993015424f8392896317143528610882709945fc43018b6e0c021f2c30525c10f3619385230ea90efe33487a086d70c7431989d885ab14ec2918bc6859314b48a84205858a4b4a0e4c33b25d506261f38ee68297007c2c78368811b007c0f085b51f2240ca003c08d0ede1dec3ba874f074a06240e68607000e052c0e481f303da37b46fb8df11b3e164c2318def0056165482d885310aa125c7538ee109b20dac2a983f10202112a0e4c7750ef6001c16a414b8eea001c70787750ef6001c1d2814b11960f920a5c7750ef6062471183b50392052c0f98d1683931dd43b78e2c82971d3c3ba877b011a06247118463039a420c1318d8905160b4c439814b1192238a0a5c87510e623bc464814a800f014c2e3800700471e9c3d48580800f1dd463c83a5004606243be83cd039200fc93e800683930efc0e4400780460f3410283a50826105c4658189011a014c3b785c70ef61dd4004803d082a0e8c39287330962103428d8a790ffa137c29882c91a0e37dc6f88d831ac235e40238265020a001a164c5c71eaa3db44a3865f02e9081682b87751a8d072620988cb00a61df43b785c70ef61dd41c2838303d60fec23b84150409008e82b87751a8e06243ba877b03923784164818903e61dd426480231b5113261d282c9006606243ba876f011a07342648e2d0e9e215c1458d890adf016c85e44c9831207cc84142c985921dd43bd84c8888315c436e434b875e3862161c2891f9507260f6856e83130e94029876f0b8e1dec308818900120b0c01e834b038e072481686ad0d4e083c86a86251c0e1ff21a5c7750ef602340c482c300661df401f8039074a0d2c220856f9a2e132670c83af1c45110602985c70c221dd420b82c90872478c490434ba43e07540e78cf685870b0c1d2834a87cb388c70c83a71c1d0d2e02985c70c2210e404842c38ef61dd416a41898eea1dec161818905ab0b2470783b51c450b263ba8d1685870e948624189874a0622102c52f2036482c284851308aa1afc86a830505fe0abc3ec874c8313014c1c185c7085618420bec28911923f2a084c49b09b502ee2e18f36811b1df43ba8e0280a7014c2ce85990b3e1df43b78775011a21d474e80bb1c76373c72a81091cd502ee30081070eea1dbc3be859f0b3a02ec0298ac7011a21d474e82051b8e383c1d3802b1c6e1654730408d958e02ec2ce85990eea06240468e55074e397a046c189158e014c05d808d0b3a167c2c1877d0ede1dd43a78dc71c1e0e9c0158e371cc216540be846310aa18c422042059b523d8c4468d468313171c300810720b61ccc90785ff1196014c2cf877d0ede1dd43a78de11b12380c6d48e2d0516098c169414b8dba15c47fa410980561652083c59d0ef61dd40838e510eea1dec0838d330eea1dec3be85ff0176041c71c80530c02167c3b7801f07561d3c6e58e6710ae0a24264410780a602ec04686010b3a16642cf85ff0b061df43b787750e9e041c084814b1a7233dc690817d8056118c1318f350b29052e3ba876f0efa160c2ff859f0b3a180404680bb00a616640838d2902130ebc1da8dbf1cae38d43a7801d04c6061c42b884f10a60a2446488f10db215c472388cb1d5637b47fa8d8c820f041c69b83b51ca9041e3a78107075e0ed471a8e471cae36fc465801d1b1a215c144828b1d5637b2083c6330c6233dc69c8d2908c606140158ea480a702ec300859d0b3e17fc3be85c70ef61dd408380531a82266c1da83a71cca33dc39981cf243e34bc03581c880a71dd43bd8e230b3a1dd4707817d011a04243198631020e02ec300859d0b3e17fc2c1877d0ede171c3bd8775074e052c399920f135a26d46cf88cb111a105c20a86ef1a7a35746bf80531ba2009414582350b7a) (ReplayFast.packedGroup 6 0xe3478b882b00960e3c2df81eb19a120ae025808d0046079c64c801f00fa20a478b882b1d5a0e3465c8f7d1fae333c668876d19a501f60e6807c871b012c4148f17071a3fac668438d80962b2424b838c811b008c0e685b5076202342d5877b0baa23f44cd906b09521d8c3ac8cc1128e3372254c4a90bda01fe34987a90f4601fc6354a9180963eb247ec02303c6315a046c02303c6315c47e81cd18b62c542c4801f0762012c0468ef70d261d3c5488cde962b162400f804b039a1e9c3d185a90f8e3bdc415874f1d5a1c04230848896131e9c3d285d5055a1d3247ec3b10b6a012c01181e3039a23f46138c7c91fb073401181e3076216d402589c71f5a23f2564c7a70f4a2b2247ec5870b6a3dd4819906b0e9e1a4c47e4ac98baa1d0a011c02318712a2e01d90ec90c31e9c3d2877f00e1157e1d48f7682531e9c3d18b08804704140118ba480e3174c255874280472a2c03880230762012478d402380e223244688861105a216c7568a8b004607342af81291592316c6318f7d18e52c1e64f875d19292b263d387a304f216a4384934b08c21e1465184898b120edc7e94129825212240614129891216dc0948ac90776317a094cc2f02ae32c465383a502512b262d5830d0a0a144c8748421091e08b4583455f9516008c0e680a3159200fc2d5855e9593008c05180711192234442d8ead151616dc56483c318bd2b2635f81cd18b60edc7e985eb08c21d3c2b384f280e32a2c01181cd00e20ee41db83b118c6028c56481910326316c2afc0c31e0216dc3d48517061e14342828c5f18e631ac78c841518ee31bc35b8751093e18642af4ac9834a316a26ccc91078b105464e41a5834a0e6601f830d1591030e2c2858719aa30bc65840a38f4e1e8c13c878b269501c60e68023151601c403dc5b7009206bc14489050f4a316c00f858909b231cc03d85eb07321d3c3ae8c7718c6184c1e28c5e80f7162400f88d311b23ab44168cb71fa63ddc03d83f108c22fbc01d8277024e040c40880c301462f644978bc489b316243d387a304f216a4384934b08c21d3c1b48e9b09b101c65458023039a1ea428b87a7061e143428287a30b5601c458a8f1918ee0e64639827926961e1463d4b1580e216dc0248c5f078a31cc8188488878b1e8c3d2858711d617a47ba8c630d261d3c1e28c7a891316ac3d387a304f21c24244847f17de3e4c631407191b220b44688b1500e22f1258ac5ab21ca2c468378c5e961720a44168f1711b202ec2f684970e9e1d1a584c27926952c1e13b81a495eb0d6c7ad4ac9a1fe3c041164ac78f22334a562c40121e92a2e01181f118cd28163bc8cd2814316ac05090e51799028618680a1185e08b2011c105004607fa44cc04911322fea480c3a511961b620f5c77719a502063d387a50e861d1424b82891409008e4da8c570102041428683030612144c2cf89ad004617dc2f985c70bf20ac40f58901097212741ae89f692030c0c3d28a8b06ba2b144808b5b16aa1c4c67149018f4a0b145b3890119c52b163d28b59170e2ddc38f8ce293ef27dc5084a8b8f461e94400880302da05124fbc9e5058a27da0f5c59f135a2a2c8748c5f075e07ac548c7a30f4a1dba0f5c03f061a0c246648fc908fe07ac82b8283045a0692545c3d7093a29e63d58cb4940b400c05d49b5820a2e924d6c7a90f4e4bca4cdc3b1009640724a3c5ab0f4e1e8c23f87010f06338a48ac5c903fd23fe3d1874f0ea209f4644847f26c923f6640849d191923e61d88049203923d63d187a50e9e0f1413e48e391b220b43e3488d8b6e161c47585e919021a547808c8490eb11fc3804873882e2f7a42fcc3f188630bc625484580923a62406c41517651f1e1db8f9a81e701243d487a70f4a1dec2c085830b521f1c42280f30e9a12ac40640f3983a33743af80f2901b16dc02487a70a1a1e9428984bd0e8a1d3c07985eb181e306c609880d11a521163e387a70f4a334464c8ccf0e9a007c03e84ab105632e4406cead1ef91f1e3d387a50f8e334464c874d076a12ac65c47c78f4e1e941dc83b7194232543aac4ab0e9913261d883b71921127e2c286950bcd0ade65c83b11759020608281cd0a1a144c0ff859f056e1d542d785f70be617142e484c301022edc6458c51183a32cc48a8cc1093a338a040cce506060c241578c5718be0c3418182450f4a02046038c4d051e127c3e38b630cd22d72040c08110c222842648c0a8f8f2cb45958713165d1eae65183ab17711d5608281ff0047167c011449d8f461e941e243d787ae2eb465383ab19290f5e1eb8ba9075e32421ebc3a7076a2eaa15bc7a90f4e06ae2e38580820b07340f281ef03561eac3e38105056e0f5c2e9877b0907318c1d98c5a87af0adc4068c5e878332041d68c7e856f0e9415b83c121d20adc1e084810eaa0c2418182af0f4a0f5c3a384971872315c5f78f7f18150f5e3bb8c7a8783317c1d48c5a820b1f1c3d581ab074a07bc0f281f3039a143428983c10eaa130c24e810507ae120c62f46cd88c213aa241c3a50752303c61f8c7d206a0a2c24f87590ace217c7bf84eb10f62fcc39084830d6e327a1ebccb307523282082c50d0a26130c87483d708c212040828c8b18a2307460088fd19b9041618482830eaa0c0c15786cd1876303463f8bf1191204143a888448d9b1d543668c071886))) (q (q (ReplayFast.packedGroup 6 0x337a0d5c6190b52160c63185bf0e1a067403880190f461e940d58ccf0d6e334c2b288010f22320c1c5803b056e225444d42b78e1a0c0c1848f6f1fc230545ee806102163da40a380d7038e0ac20d5c6190b7e1e942f288d11e2e237c7b78fe110d61adc60d8be100c206ac38c8b830cda2c341ed8233176a071c0ec8c4e83572dd415083db176906760ce83d90b3e06ac15b81b10187144c282848b0a1a0e2438684b918b6318c0618c7286bf118c5c542b78b3e1ea43d385f50b0106ae2cf87a90f4e06ac63b41b180321e9c3d19067226a1c020cec19d036200642cf82b700de01c418683030f4a0d7c30a87d5048a0e3491c878f18f50e365818afd0cd22b4a1afc6b118f506c600c859f056e31ba0cecba5020200645d283dd19e614341c480190b3e0adc91e4103861a040a061c4630ea612645c54071874a01c4061819d0362354c1eb835f049a1eaa1afc0c3074a06c46a98071033a0f5c65a824d8aca093215bc5c5207106c60ce80c300e20e940d890e907ae159c53c824d8f461e941af41b1818601c415b83d7049a067400c803b21be167c0d087a30f4a159c0d880af02f249b41afc78d06af1ac440041b1818601c415b83d7033a00641d281b10c2a1e3453c42b7849a067400c803b0b3e06841d2830d02ae1004116424d833a0e9400c824d0c2a06c482b819d00320e941268615018601c43588a788363006428b850503623d94356840a849b0674061807100321414289824d2146411c1eb424d8a0a0c2428986f7091e1e4c14141b1861a1934116419d833a030c03886d9175e32ac1d78097056d068e2648bab07522ea20cec071018606745d583ad07522eb404b8ba8833b01c41db83b10772324404b8ca6820703f411640c3874a028600c90c4812f00641cc8f6480fb143491e4071874a01c403e809680ff0064186819d03461694116407d80323e2a038c07d020a01c464c8105003202847b2407180fa0e941dc80c300e201fc0ec8c5b0b5607ac61c407180321d3c0388f650ef6040c3ac875111fe04a41cc8cbe8207143428287a90a2e0c3c2d58f1900323d941cc8cc080e31d3c3d387a5192a03340388ca0819b1d3c3ac875118fa04a464f407f871200643d48517061e143428287a30612316c7b285ab21461dec6a990e9042a07ac78c825f0b5e173c1f88461019a01fc65e8cd9077a11fc1418cd70d6e1b7447788d30bce1a4c66d8429036101fe3bd85af0b56040c2f3849f00fd06c63c883568207354c1f880191eca085446988d111b623247cb8103022b186434a8638820730bc43940cd90be313430c869511aa127a061c07d07120e943d48517061e143428287a50b06177c2c285dd03d63c6442f80c3018f325435f8c9b0b22328a061c01906060c2485190e9018609e437b847f05623204660828d15e1025e03e8ba9074a00647b285ab061a30bc3dc407d8f521e9c03e8581074201f406383b7074a2e9400c830d0612144c0188d9b03423e348088115002a450c066407d818e0ecc1db83a50b5216942c483030612105c04b804300d201ac02f8b9d17422eb45d88bb5173216dc20a8bb30c3208d40818bb710c20abc03e41038d6e0a442b988630361025e2d485a506be145c2828513012e00c401d803717622ed45cd8493172e102c23483f51531025e2ba83a3082a105c2d485a50b12079c5d68bb1176a2ecc52b84ab0b622e745db86b7012e15d420b83a303ce295c181850d02ce040c21a817282071e8c3d2856709ca20045dc40979732013430c80ff17320c3428b8b97013e009404b8015020620520f3c019011d031e00c8105018e2ebc1d28f8a820b167c4d640c7876a0d7c1d280191972041406381e7182a21846688eab18920a441868303082a105c666824d17ba08d44e041e790c20064186830306120ae4073cebf2091031e4308cd10146333c35b859306be00640348d6b095a43ac81485af082e31246668bdd009208d40f382890362216c42e8895106a18646658be5179a039c06341e78a0a144c3ed849321c1041603783a500320c3418183091906041448080691ad612b466890290bae381420b8ccd189209345ee81d5051a08d45684105990600641818309182a008c62482af03aa430a03ec7a70f4a174c3aa40239d5646bc7a44019861a0c0c18481050046079c0f1838d074a00642eb8f490ef60f244158baf076a01f465c482b874a3d242eb830d06060c241db83b300fa2eb21e4c3a51e92175c186830306122ea464c83b9192a01f675f8a5709560f2200cc38d0032008c0f38105175632ac1dc83b7194e01f4648438d8032317c1c689b50046078c0f381cd0bae07ac2d285a91056319c45188e2808f011c3e348e398ae31cc605875f008e238c2f6482b98ce20ac451c3cf18d520ae00f841398ae31cc3af8d6b0bda318c7ee88d2879f1a5420a8c6e871f105466b438d98b6006401185ab03d6317a1c5cccf193233445fd86b7082507ae3d487a71289006608280191749069624c838a811b18ac44a407d8046078c18483cf00fa43a200cc3890046078c0f381050612023400c83a5075e1b648748cb900fb11fc24082830349006601181e7011a078c641804b03d61dec2ea8cd1071a228c417807d00322f3487f8cb9213a1184562438d83d61dec2d78fda83d7008c0f3808d0096326400f807d1052) (ReplayFast.packedGroup 6 0xf2462942c380961f1a093c01920ce16a42da8057011a01c43d387a3024e322c63e8bf10ee200a4380846106d2223c78b82c31ada2b24606849700aa0e42161c5b5071201c400c83030f4a0c241618c3b0722076424b8ba70e8e1324157412783c2075c61c85a90f521e9c0668bb70baa1602066c0190791015e06680a318e60334046805719c602062b2879115e9015e066819d00ae319c3bf80bb010230e205dc7a70f4a175414f874481031a4c3bf80810aca2bd2040c1a701461afc2da877f00e21414289808109260d9405d849717de316c2af8ead11a6049c1ed84ee80af03343bf819d00e21e9c3d283a301020adc2da83f50e861d1424b84af053e015c61f8beb180e3ddc02a8fb887eb03341d185d518a60334038819d0efe0e8c04082b700af033405183a300ae01c4813836591363ab41eb42b799322fec7bb888f1e2e0adc2ea8f3918910ade3d387a50e861d1424b829f01763122040c77f033a01c400c83bd04ee36042ba85a505da0a7c15b808118cd0ade1ed812982060242040cbb918a60764040412787ea17a2066c08d071201c400c87a70a1a1e942898c951982033465f812702522fdc1de85750e863d1c3a2412987121e9c28987a50a1a3c0c62385c11eed049e3bc8cc8819b1dcc09440a196022bdc36a8ae0812700c413b92c9024d02360ce838901421a4c2c882b7011a32e404983e0811b0adc2c880a10d2616fc0ce80710032028c1ed80cd06ca2ebc5da85890ea2179446988d11d5a3c5c2af8f6f17362e741de8a8b08c202321b2c0a10b220adc06680a30b7e0674038801906ca0ef413b858318ce17744698ead1fa6118409243658142164415b80cd014611142df819d00e21414289849306ca333c5fd8f77111e3c5c1508497158e13b21b2c04b014616fc0388589203a1772066c3db0146111434985bf033a01c464c80cd17521afc2f288d11e2e0a8424b836508c211a21b2c0710146067464c86bf0b7e1a4c06685e511a23c5c7b78c0f07b62ea415084971192234c4778c9f0d6e111428285130dba097c1b2849308d313b43c88ca286cb00641de8a8b0aea13a487c82ed187e0a240ec8fca856f164405086930b7e067403880190a0a144c63180a3056e326406686bf0bca234478b8f6f181e13245d482a10912124c1de857521f230fc0ec8ca30f222bfa15bc0a30d2616fc0ce807100320adc26485930b120d942308a8b08d22ed42ee88d11e2e170a2eec69300e217742f245c38b7e170a234c4610b121a4c2df875108d217944688f171736170e1508489892e43821b2c593033a1a4c15b80190992028c2df80710a0a144c04683bd0926282a046c58900e200642ba85a521f202345da8cd5189e3f4c74d8fe8811b162435b87510bca234c75688ef09120d9436b808d1761164e0ce8693056e006426480a30b7e01c42828513199e2ebc2c986b70c72223c3368a0b09260ef42d28ccb10d618642e18ccc8cdb11842348a8b17f518e62c980711eee3f4c5fd846115150ade38683890a1a144c26182b71f7e334a15bc50d00e21c342898389098616fc00c8589056e179446988d11d5a3c5c7b786390ace1b3424442b79f7e0ada31cd0c5173917763a88c728b23164463145c38d52334a2c8c39918b602840ce85c30b121a4c2df807118ae1d642ee85e511a23c5c7b785912481170e34985bf00e2006481988d11e2e3dbc2e18c0d09923f145d345c38b7e1a4c038903311a23c5c7b785890bba16442e18ba48b23006426485908b8716fc34986bb2065028662d8c7b071a02821d1c79109390e363d187a506b615ac40341ab8e9e1d4424e8129197d02861cc838d18f606ac0ce807100320e2c0508c630aca1e943d1924115fa170c5818b0115f6234c29185391d5a1e84178865f074516461e48c068ae70ac40ea8f14871b06746338c6318f612743c8874f07b60e340d585bf033a01c400c86bf0c7215cc64e8ba918fa11f40f085eb11a23c5c2c84573803219b423e85728cdb2ecc643804b03c23eba31ccc7b18c60e3435f849d0f221d3c1ed81ab033a01c42ef8639190e17746264639883615ce2b992411f5d177e61f8c7d0bbb015c74c4093806232542c485bf00e214142898093091632fc3a885e511a623447568f170abe3dbc5fb90ed182515ce00c804b00aa15ca2c8c07100323dbc813804b0ae701445ed8b9917a6132601883db1f190fd65dc81d918a50ade38682b70146215a0d5c1ab18f50f5e66f8ca30abe300a1dec03b21b906ae63183990e1a198c0ce8389035617642ba849d071a1d3c3c886bf077a0f5c00c83c9248226821ebc69518d50ef60ce807100321ea43d18657077a0f2601883db21610ef61f892411eea234c75683a3974a3ecc62d4399833a319a0d5c7a90f4e06ac2c0438d8f0612721c5c70d11ea215a0d5c19d0b4a06ac635869518cd06ae0ce8c630b520e2c2d285830b7e01c400c81ab1996326c66a85e511a623447568f170abe3dbc7f08bfd182e2f7c085806101f23e6484d849705422ec20d5c619033a318c2d4838b0b0616fc386838900e2006428687a30f4a144c0d584c3071a159424e879109ce138c5c18b8115fa2dbc5bd87c30a4e155445e8e751f062d140cd8f8d24810e361c684e7141d0e363d18b7f172a13845c88cd319be1b2c82e438b8e9e127415bccd30ea2)) (q (ReplayFast.packedGroup 6 0x142d487a70f4600a4262801920ce44d43848279061201c40018bf300764abc018856f20ea1ea43d18449087e195c081403b9752012c81188291e2e0d947eb8ca0800b0e642da8003005213140ce838900e200643d385050f461e94289848b0d7e00145838c9f0bd6234446b8f1710ee4084607803b08ce2fcc03f83e1175202847eb82a104be09dc650849718fa0d9416985751fa100ee26285130a0a122c038801915ee0f840188056800b00a426285130a0a122c1cc85b5000606741c480710032271c00280c715ee0f84018803b021223ac3ae88d311a23e047568f171f4e40840128be3177e03f483a41098b6a1e8c3d28bff11523e0476d888f0e9e1a4c78b8cdf1002408422390751835031e2318465176a00ec5ff40058732000c01489c70b6a01c4002846319122ed43b1807f1e1e306c4688f17204100161cc8029098a144c282848b000606741c4807100322bdc1f0807f0b6a13141c4850d0a2612ec582849b181a1d8c76e8fae800700a4262819d0712006400183e1000a32645d780c720ce44d46ab8bfa818f031c0ce80051932000c5d7801f005213141c483e100e2006428285130916333c2318f7d16e2223c44988971e2e3a9c4178fd70212334460a8ed3189207d45028c82818f06740028c99005213141c4800307c201c428287a30a261d3c061848b199e45e43b084630ea62cfc6418cd104ee0ada002c003005213141c487a70a1a1e9428980050e9e1d743ab80c3176a33740ec8f03189d030e2d481b0800b316c0ce8029098a000c00c87a70f46490400285a920ce024e13c91350e1100160ce8029000613141c483e1248200642828513091600142d283bd174a355c5f7400580521314289850509160674001838907c216d4920807118e631ac3d1846316e22dcc5d28589116e3df463d8629111e1de443586b718ed000e00c800320ce316c5f780710032067401480310006419c2d484c5036242ec12f80931152223c78b8893107e4024002902681271d3c64c8bfb08ca040483a8c150936427c2b68ea0811b126474f909c800700a4262819d0a0a144c24580031932333c046807f1829023623184c507121434289812b093612ec50f4003800631ca01dc019077a09dc04985a502063602001c029098a144c282848b071214343ae80030076030c095849b0976031c046877918f5031e01480710b6a1d740638c3f08c6427a066cc39018f075c62b40c3981601fe018801900af040483a403b80061afc01484c50a261414245807100ae00ec23184671942303c5f98a8b0bbd00ee00180570052131428985050916067401d8c7709321d742868389098a144c25c80c300fd00ee2868389098a144c25c875d0a0a122c3cd803b1716075c24c8c5080ff00c4262807100322e2c03f8b6c8187016c60540578a1a0e2401484c50a2612e43ae86bf0b6a1414245819d00e2126c810889f114221ec46c85e50d26015c2318b8b0f360e343ca4057994230fc35b829109bd000e014875d0b6a1314289850509160674038801900ba000c02b9021113e21ec061846308ce32845f986b709be0a24147920f18fa15d41de40c3893614341c484c50a2612e4018807100322e2c5b6807f0f35015e28683890052131428985050916000c25c805d0eba00c40ce807100320c34181805701863074607849908c62db4046807f8f2a022401887a30f4a112422380fd100e0b9403f40c380ba41d414e80f721de4322046c7a317262e2c36a846308ce2d4413b8bf280af00a426285130a0a122c001819d0f36015a01dc50d0712131428984b9191600ec63e4057818631da01dc49906bd000e2da802900e2006476980032042302a001c0190baa483c14485130712143401484c51da612ec386875d00e21e8c3d2889b113e3ab44218ea700ae015462d84631f4e000c01d405780323b4c605403b89362e3c26b8b8d0262148c6aa402998c60e64014805700e200ec1ed808d018e2ee464685b520d6234478b83a31945031e046803b07b6015c0ce9230811b00ec1ed80290732015c046819d00e21594063874f0eee32840668d87176d031e2c387a30f4a200434992410b6a17a44688f1718b60e8c5d2403b873216d40148057011a01c400c87a30f4a00ec2b280c7024e03343bb8b7d170e0b0c5c240cd991607840eb8bb7019a3142161c5b50a4614e42aa88bb117a39bc73a87c90f8a0bc419887b30d2a186447984c0824f00a41cc80570ebe315a063c58716022c0c57d85230a72155445d88bd1cde39d48a587c90f8a2bcc17887b30d2a186457e85e90ff6234c3648afe80770e6402b819d191a00ec0eb9231019a314a01dc3990052015c646875f1946159c2c385b50d8e023403880190f461e9418485eb16022c0c57d88d311a2148c7628c691d5a3c5c569832d06660f5c1d18aef156600ec5dc81011032022a014c3990f4a00a42c48585018d00a6046802911a623447568127058631ca1d1c5b51f890b0e78b808d00e216a41618ca106cb3c5c3d487a70b02175479c8c3e858716a403887a70f460b0c380846106d2000481342c38f061dc46714029811a00a4093ccc1197e16a40d8876d199100a62da805700e200643d387a318e616a483381270bd217ac349874f093a1c042308ca3191a300c0148369111e225c464882f05862ee42648c1f119e) (q (ReplayFast.packedGroup 6 0x18422b6c99713460b2c4c9455fa70e27fa295c5a500ed01163c38044859f0b3c1a8435f864e14e4291835e89fb03441a18ec289df0d0c88344df8aa2119a26cc7f317d10a661278298888b0cd422244c985ae35ba260c5391f9912a619883be891f35c499e8e2a89130cdc74a446989a64662233c7e3115d111e3f98c44888b0b5c869443fa3e207440ef8df288770d6c10043d79b420f5c0e78d02882722d4267881e838b071427a43f58a46253a1f9c81f0f650f5e6ea81d31bfd0f3e29c87c487930cb43d043c382f634ea1ddcd29077634ba1dec325250d0eee1d48d348747451427a439b86662a121ccc1a30db10e2e001830d04550db618b905086cb03440bc435f862e3bf2187c43309d50b4e1f984fc85871f748d542b78a6e197a0d8c34503610a861a3824a852322ec147ce7320a509f683d8eb684f341ec6204021865e00820fad1cb06b9079e32587ba83c314c40ebc7f5223d06c633f8248835f192c80a41ab8fea23120d2c2d721250676378828282fb0b0448c415784a20b5c141414b84a20b5c19a82ae82630b9c0c58286825322f473a8f82824f0b941ae410981fe0112082c3371e3d040e1a092ec81fb433448740f392a20ebc1dc83b51c8503be1d383ad1a4d039e1d98d2c818f14ec195843a814722f427a409790620322049c327069901ee35c902b055a1d243a6876d1d6d01c630d861f0491012e2ba857b0cb500a67ef80b90026085409184611f29009618e86330a461eca011c3ff0b421abc3db86570aee187c793401f8c364bf432b401b80560da200cc52d0a55000e00c80030b563d9418680930f46000c2d580250f4e007c3a7870100360064851827920ce1dec03883d307a20eec1b6804b0046323435780288097000c1e8801f00361d8c633401f8006025c1dd80c7003e012c00d80190006428c01290670ef616ac01f807100f63ba2046c72f097101ee12f84610dee268c0f081d717362eac5d0808d0baa2eda00fc01900063d9403d804b0032000c851802504f2097c3bd85ab00e21ea428b830f0a1a1414051801f020a07ac78c8baf18922164668401f975632ac1e8801e814700640018f65061a039c05190f481cf012c00d80190006428c01290670ef6097c0388461012e0f445fd8baf011a33442ea8c4903aa2262063c01900063d9403dc3d30bde04a2025c019004a000c851827918ad008e3d28bf1190a320c5d38c7f103617342ea8c8718761a547c981d90045006e00c80031eca031c00c802520ce01ec5fb8003214609e4640877b0b5e01c46a983d307a20eec5d68cb9194e006c0f0804b1f79031e18680a388023b3a012c019000601ec01285ab077a1414289848f007e3ba2012c003004a00fc2d58ee8804b01ec001877b0032428c12f803f00e2118404b83d307a20eec0518ba7190632046448c7f0eba161c0258025191617342ea8c871876076447c888c81871d7c06140a38006025c1e88c670006025c1e983d124821dec1dd807b0b5e16ac0388ba5014612a483580c3814232fa051cc5f00061dec2d780711521025e00c80030b563d94186809382ae1ee203dc0970005015e1cd84b8809309f440d8cc0808f317c63b849918c5009635b8fc11e7e1b72011c82902fa2c2a001c003018d007e63f83030612171c2e58cb30ae6310a001c10518ce000c02384d9008e007c0018c5f0146203200fc0c7008e009403880190046015c20a8cd7003e1a4c1c68cda803f007c2c287a30f4a01ec62685b703b201247f488b711a6234465e8ead11920f0c430814b196e06bc5808b0319b21b3c315871a80f73aac144829f19b216cc3a886b70bca22dc4688cbd11ee0f0c39084971e91008e02380250b0a01ec20a83c30bb601c400c83030612321c0f080931ad6008c1578c19189a2bbc14780f28127175c2e98c4d108a336203dc047004a01c43d487a700f616bc2c085a9012502863ae87631911024e2ed806f2482007c1e7841311c501ee2ed806f248200942c2807100f63ab446983cf0bd101ee3d487a718de318c2e78f7d0b0216a46394047804a16142ed80710032186434a85b10186031c03d8c5b174a315c920801f012617a475688d9105a011c60580e718c622dc45481f5014231ca073c7a5078612b458188cb15f2225438c8c76814300642d490670141024e2d886950c321614038801911a623842f48fe903c2024c61d407b818e030c012869501ce2344464807a812722c4824405780321e9c3d185a920ce015a03dc071174a024c61c81d900f5039e0128071174a024c7f48c38818f000c62f40c38006317c051c03100be0f1c0f340a183d62faa012c00318be0414633841500320c34181802501ce006461c81d9174a0f1c7c5402598b600942c480710f52145c187850d0a0a31bc63585b10b4a17ac8198f190d2631dc1c58c7b1f3e06aa012c0710032234c7568c6b17ca2f140128cb707e200a43578c7a8127006403fc30d0606039a02bc0a3012500ee077924880531ea43d19322800b0cc42918c68800701c400c8029098a000c1cc85b5000a419c061874f00763c3c7c088d11e2e40845f1805718023b4c79c8bea80af16d40d2403b800a16a43d387a30052131400c9067226a1c2413c83990b6a000c03887a917e631f401d8c0f00aa126c8108817113e30fc2c088430baa3fb41478ca08077) (ReplayFast.packedGroup 6 0x1e9c28687a50a261d3c781804880371d8c0ee910303be006c4e38c5e8037162c3d3850d0f46144c5d58bb51faa3dd412f88d31d5a3a7400d8f8f030a1184384865d0b421db45d884b9176e18dc24c8b7883bf01740ee90ad21722fba040c0031846013c0408c5682ef0c341818ebe8103008c7a485d700fe011c2ed804f00061ea428683030f461e94289876303ba02041008eab20922c045818aff10e21ccc559879b1e5a4114371890715c23e0c57b4081808e07743b1802303d6160c7a485d700fe013c63d8003061a1e8c3d2808118b600ac0ef818710aa3a7477088d306ce3c3c2f683f10b621a4c1c785a102ee08ac37a8b2510062004047816f0171077e023807f009e008c0f587630bb6020462d8f490bae31ec001850d0f461e94289825f02ee16b431381df0f36232c3998eb51cda28544c08a131e5a241c3d741df83be1abc5bf41df8f461e94349876e82ef00ac0ee90ad0ec6125c2c187a30f4a05dc32e846106d2224c7568ea711a6135c2f685530d2620020bbc7a90a1a144c3b686e3097a2fbc0178f5e8103000c18486c704c60a044ea407f808e120c63d804f008e008c63183ad18be0ee403f806b082a04545d9407f83d6168c03583b900fe04545d8407f87722e940bb80810d8e028403f417799020f0413283b300be31f408ac101201902060408c81078232241d981eb0b4e31f2040c1df0102318c1d683b302ee04540fe821703d61bbc3fe42178b4e168464d41fd8f5a327a0bbc3b3075a05dc0f583c50b4e0e3a0bbc7a90f4e1ff46588caf0b4e3cba08acc630ec60eb400185b1022a1ff46588c2d1cf607745fa849f1abe3c4208acc630ec6077c040807f80060c342eb85b100ba176c181841700fe3afc0e692791fe6127c46988d711b621dc08090b902ee16143138f2507e204547fc808e82ef000c184827f05120734181843502ee0d2497f82d104ce06b20efc3b907620edc65f8ca70b563252040cbad176a0eb41d98bab0b562ea2011c0470bb6013c63d8003061a0c24066830103fa0d5c0ef826501020e345cf8bad176a0ecc5d485a71cf6008c210827f17362ec45cb822f042d0e36001830d0a2e143428283090a260ee41db8c31197e32542d38e7b0046108413f8bf7197608bc5e4821784c2085c560426599020ee45d341df97420ee4623408180060c2436382810bb607f4066830301022e7c5d68263075a077c5d588cb055e2e741458adc8103000c18486c7050203341dc83b11862329c00e82650b2a020442788cb119240d460940c39cf609fc7b840a1818602846404357809e011c06685db00063eec180c04f0006011c2ed81f92189099e3d385050f46144c381865d0b4e1232132cc8104c632fa126ccb104c631fa040c30906060ac46408c47010233020efcbb700062e7c5d3830306122e841588081839e2b32023cc6718f6020412687a30f4e31ec027826703be14142898265008e16742458c6318e607b45d28c5b08c60ed459f40478f4e1ea418087750f46099c0ef850d0a2626b42c084b90b9607b4023923915c909963d18c7b009e1e9413285b30bfa1dba132c0030f521e9c132426780061ea43d383090502252c3c082658b02172c13281f70c2909962f985b283db000c62b8c2304c631ca0efc781259506b600181ad184a30cc1328be6835b3c74131826717e1023e0018c23178a085c635408198ce02040f690c4810331ec2b58c7b035a013c126808106120c0c15887750f461e941ab40818f461e940ef835703be020402d87a90f4e14343d187a50a26023c0068f85028e05ac0b684b901221704401408f80b6023c045816f100617cc2fe858083bf020402d87a90f4e0e340ef805b0a1a144c0068f85028e05ac25c80910c0226b21c6c08100b61ea43d3850d0f461e94289838d001a3e140a384b9135a17ec300880702d202421c6c05b03bf0c0404741ad861a000c63d81df04521ea428b85050f461e940d6805901ea024404580330d6215ac79288010816180432c41ad860614340b38c7b020206b2180c5f72015077e2868303005a03ec045805b00b2059c0d6c56b02e502ee0018c3504c23002040c7750b51013e02785bf18cd013e2df8c7b009e30e40408ba503d24312040c0bb0bba0c040ef808118ee0c3428683030a26318c1dc8f9f11a23c5c7eb8c5f1e9212f475f829d1d6902ee3bc80ba809f177418080030f4a069c2db81d3009e2e940fd81ad0e9e1e143bc879118e631dc63186b707722c0c2f588d311a22254464838d120a19ac637404f809e1d3c0d6c35b0ad63d6a027c5dd03a616dc18081ad0bbe17ac468804f071b1054588404f860217740e985b7035a177c2f588d31d3a31bc0278c6b0d5e0e32027c1d30d2a3d8c0278bc517b201647fc41ad8bba074c2db83010f22127434986a90d5e179c6378c6b11a6234474e88c91ec62f147fc804300b206b411a8bd88bbf074c2db8c63075a0ecc62f8c5b00be10542f78c6f18d6127c4698e9d1ec63fe45e245dd8006308a180c0030b16308a027c235009e0c022e9c7a70f46169c43a45c380060c341148fe7071517062fe89ac8b7f31ec358838c8b671ac430a45ab8b4e07aa2d4c7a70f4a48b22c9c02f1e251646116822b01323b1a2c4c33d040e094473f80dd02a20c2c36d801526e24b8a2b9c33b2541041e30a85c7020e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f41db90c5174d01f618180030bb607e40668309056230e462b938118ed01760278047003a033400d85db18f6000c18183090eee0ac40fc8c3918ae26541468c7680ab000c184828103da2b72021c01d06ad009e291853907e5008e01a8f72803b011c2ed804f0006015410080270256010c92087a3160231ec00d84c5003a02fc2b28afb0a46056c0b08ab2803b011c2ed804f000601541008023004e46f42e8801b003a01f2013c0470bb6013c00180550402008c63d801b003a1ea428b850d06061e94184802700c61094354926080ab0174021804f2172000c184827f18ae308c5e08bee808731ec02780470036007428b850d00fe0174021849d0aca1aa43578ff902024314278808f0116073424b8173002e00cc2128161014208fc4278f1718be16d41d4839300aa303a050c0030a2e1434282851318520ea4826404398f6006c2b4804f003631ec3c1877700fe0174011801d0f52145c28685050f4a144c05087fb0086498421240a180fe04040bc407f804631ec02780470036007426285db00061e8c3d28309248208041cc856500921e0c140807f03da2bac5768adf06be2b9a03fc00306121e0c14087770a1a144c3fd80a100fe06b2050c7a30f4a2b3c5748aeb15da2b9c040c3310a460efa024c5c318f6006c2b284c5009e000c3d187a5061212742e986af050202ec0d68aeb15da2b04573808f0a7210044668ae2804731ec0278047003600742ed8003061a0c0c1848023093a0124920820101020e642b286a90d5e174c2e18249050203e405081ad0177120427940a19582023c20080b8810331ec02780470036008c2ed80030092080492084c50f521e9c3d187a506122bfc5808b030ad22bec29185392332156457788bd038239d42c088b515c2471c279404998f6013c00d8023003a127418687a70a1a0c0c3d285130aca1aa412480f5218a13c40db81b30e8a05cc0b084c28047008c00d804f003a01248628663003631ec2b480030612013c3c18281098a011c2ed87a30f4a49040408ae115d62bb457383990a72148c2ac86a90b861e8445e8ae9158239d417b40818f0607b203fc4811aca13ac08584c28093011c2ed804f0a261414286801b18f600743bb87830ad20c34181824900c6010c92080bf0046000c1848281098a1e8c3d280db01c201fc0d6804903462c045818afb15660ccc16a407f95d62bb455883f515cd0126240803d09d639e42614023803631ec3c18777009e011c00e85db00060c3428683030a0a144c0da8201004609242b4804381ea4004045803302e6124c0b0932680471e9c3d481b70b02011c2ed804f000608040d981b50612006c63d87830502131428287a30f4a144c33180230c4e168c35085650202400422581ad0926194c5418043162e2c6c5878b190a4e0f22021c31d1502148c0e24023808e176c02780030402006c63d8783022a16b200ec3091e9212ac18185d714ae0acc0bb8eb48037007400d8023008e176c02781cd248201748094027a11e0acc0e1401d8036013c011802703d6169c03f80470142000c18482810bb600743cd8b47035a00f42898f490a1a198425e401d808e013c00d8023004e07ac2d380a100060c2414085a31e92318c03f850d0f461e9428988cb003a2d245a38b4b0e663ad47369015157a2c4c796831d120e454c59e837708562cfc84b8b44803b232c7a4849703d6169c2d1806b035a00f42ee804911a6235c46c8e9d1d4e20b400e8c1b04c6303200ec4db003a010c1318cd5176a3d8c04580fb179d010e3d180431911007600e8fe4809307ac2c185eb0b620e3c1318c5680871b54509402798c6006c03f8023008e176c02780030f52145c3d3850d0a0a144c0248027209a16d404080bb04be06142ea85811f42160c0d68f75007a234478b902107223014021805120560ab40858bd501ae3b320c2c5130a2e000c2868505209a02043d387a309722ddc3cd85a70e12118483b84da8177008c63180270a26145c001850d0a0a4134040804f008e012400d807f0bb60c2405d870d09722ddc5a08d2b0f3502ee0118c63004e144c28b80030a1a14148268081008e013c024807f0f521e9c61a85d50b02160c7d840818006125c24c849b186a2c246024027809e011c0118049003601fc00187a90f4e14343d283090a26162c04085a71cf6160413f85af0baa17ac25c88d31d3a02ec5708b4b1682061c0dd802716621c7c60040bb808e162c0278023009201fc3d387a9003602042d385811cf6175463180bb030a12647d8418598fe09845fa40bb8176322a040c0470b16013c011804918c6006c03f81a70bb6000c3d487a70a1a1e941848513050202042d185810b5e17542f584b90f3623445bb8aff170e2d1c78b853d037609348108b5909320cb414c408180060c240278281008e162c011804918c601fc2ed8081190a32b466a85b51eea098c46988d1168e3a7478b879b030e40840008c170722125c584408180060c240278281008e162c011804918c6006c03f8081049a06b42da8f75007a234478b9021030a1984606418584c6198460d408180060c240278281008e008c024807f0bb62d1c3cd870d01020e2c58940818f4a01fc5a587a3169231ec3198b450ff21fec5a18b370a720c9c1a9914a8037318c03f8023008e013c63d80810bba316c00d8c568093) (ReplayFast.packedGroup 6 0xefe2e88a6e81c719e4071429386260a4a1d6c59926510ea616d91e0873316646c24393800642821c8c0df26610e3e2a481fd0fad0e3619d822e86d30964362436788a60d7e27081a2845f1f8c117846686af1f748c543539f3a246c184c87f22350c1e29189a484970cec3f4824a81eb1f8407a43038f460c42078c0f104510c0629c8d6685f3144420e84b885d702dc4b5427b84f60baa17bc4c71b290b8692a909885ab105425c42d1886e05c2158cea91ec10a662678d9484cf04b41334289a0e24aa43e542758a46156a139ce23269a38ba138cc7b0621060e29d831d0cbd0566331848e82a314e41b5411b8a6e156a08acee314b9036e0a9817081930b84305879a812f11dc20540958e7e3542044c63b01121f6427f8eae81130bfc75785030c4901ae844815880cb1cec08a4029831a07da011c67f0ac100760538a74800300741858023066e037410383070db630dc1ae8001050609fc0c591010f0e49c401485890b761a3c70986630a1e14540a68a67148229645d192270256130c530401d80460cdc1038e7d003a022419b8001003a089c143820721ee1684032926f01c203c483c4065803a000419b835d00ca01ac11391d880d70cdc032801d004639fc73e8207045630f4139803710ca03fc0354065803a0cdc0118e7d040e0194044c22b032e00dc654406b9e8a0a348774065803a101c000801d044e0a1c2d08065066e008c73e8e7f040e43dc06e835d0692195c2bd861b00e224dc61b80bf243200e480f878121b61c044b585630fda468445c895f12e63c849138715154d019619b835d0ffe25aa00ec0231cfe0cdc73e82071d1208a40ca801d2246036c877405181d620ec2ad401d840e08a419b8e8d0b4a43dc94c8f5300c61222000c20700460cdc00091b306160c42000c337040e0004115802304e20c4400e80af029a0f7a014c06500d6090a00ec337040e0004115802304e20c440a880ff20c5000601a8023066e03741038c370c4e186c03c90f7000210242d1892f05a1000619b80230c4e01e473e82751cfe081c87b803501ba30dc1ae86a1044e085412f82330ad603fc2038f25051a02d449783a521de0254347828925321a3475f81cd0c06407c40085832182048c0b9874f0f3611840a9874d092e022401480511b8237146d68dc31ab2007406480011dba0da42b8889311e2163a00ec833106e23bc46c801c80a33ec46ad8051113a0322044c0891f6236ec6ba818300a2025c42740899c8a38c47218db70306214c74e8088811f03bc691408991e2234c00e402386121e8c3d3830d0f52000c1408023071608a42d080890e02199c08d40898612000c13f8337061a008c11486db05020d743d187a50dee0474158876e80470cdc1ae856b0612000c13f82810f520c343d387a30f4a0cdc1ae8089004609241218f2f0dea1aa4400408985320c24001828104fe1ea43d187a5066e0d74044880123a64a9c37a86f7011e0b5400187a90f4e4a740fc42d594aa498c92040898612000c13f82810f4e1e8c19b835d0ff60224017811f0e02252c2d0924104020be2044c33706ba1fec14c8309000609fc00d82810f4e1e8c3d282d50022047408581730e02252c2d0808f0112412c77783db078e185c6318f5105ed0226044924114a90b5619b8299061a0c040b982d501ae0922180c309000609fc14086ff02450be60478a5485ef34244b542998612000c140833706ba006c3d187a502de0a6437b844910010b563d38ffa85a33cbc12142b180060c341c582290d4230da14cc33706ba05bc14c830900060a043d4830d0f4e1e8c38086670f021db4158838b07aa08a2158c309000609fc14087a9061a1e8c9538959011e1b6c7e180fb0046048c8698201002243ba14cc30900060a043d187a50dea10e4400428d801e002405a42898316081c80a8e89225a19443db928f1951099e265853e84cb3aa48ac424d8b363ac211fc83b01d508be03e87d6809f14dc027421788b604d425e41fd8e761cd42c041ed882a12fa0f5c53b1585077e18b82f9069d077629c81c58a3e207c7c141a3872a2a7a0c3c4c7089e155c81d846c82ef081c0bb4185840e3b0c0bbc2431d1a14ac114415b8c4e488208ac5490fa503d62a1852d0fae01f43ec40cd8d122f5a061c54d1e0d02ee3de84ff17861f5a050d3250dda3abc03fc6410b0101f62e68ef91d5d01763968ea280ab186c2e78580809f147c2ac40498d721db43a440478e9233b43a14043807224b41c385a70f8100762c3875f088241aa00dc3090f4a0c0c027801b003a015463d877700fa01740218047019a176c00181f9218e01240d1407d91960abc3094055809e000c00e80470bb6010c02e81f900aa43145d083b1082e310a02acc7b0036013c001801d008e176c021805d03f20c2418182b1218a01f402a8ba70762105c63f407d809e000c00e80470bb607e48628043176e0ec420b8cb280ab000c2ed81f9019a1d641468af10f06015202ec05d003a006c02385db009e31ec001830d060607e4121849d00fa01fc61c8bd9046a1aa4637407f8e1a013c023801d019a006c2628c7b00061e8c3d2830915b62b6456b807f01860a0456786d1014101fe0278047003a03343d18ad90f4a2b6c38680430036131463d807f0ebe0286050856915a90286291853918d21564178938480ff)) (q (ReplayFast.packedGroup 6 0x27d40ee89e88f8f27144df89cf03ba27323e1cae116062c040ee8af68f73275450a8a1303ba282a3d9c993133a269c4d28d6903b91ebe207851a8f5b345c7078d571af51eae4e284d113851ea62828d008eff114c27383550ee64d3c3b546578efe08b426bc4d70cad1e4e4bc84a913111e1e7ae8061073e12fa3c2c9910bd225d23bfc22d0b4a08a23b0c76113211c867da86910e0a1c823aec7790a8e3dec3ae801b06211dee51c8a3f13c2179450e47798a261b0c188477189861ddc25d4569834615a454f476f88b21b0c8e485808ed716a47ab91c88c73022c02d86388ecf04dc79e82a88ec74ccc3cd4761934212a44d3475d8d8612e425e839f1da10676378875d03391d7e141875da57a3c223adc02d1e95169e058872a87830dfc2d383c086ef1f3c1bb475988da038a0f5ca4503d629da3abca7b03d6293a3aaca5303d629f2310c53312910dde1ea81fc80af14742a5814d09ce2a8c54e8453252e18841bb80570dc50dde271872f06ed0b8639f82e08ea7474411842a18fca0a82336c50108b21ef43368eae8ea3167c306446f840e11ba3a2c7dd05411cb62be85750e5e1c243ca46e18c961bb40f386e101c619e42f886b28b0f14c422985470e6a1cec3e7807f0b0e3c143e0472ba3620faa393c14f25111c8e29584bd231e1164382437b86f616b60cc85ac87d70fac05580148e43082c116471b8d6233e238cc53b178d1326207909885971c6426489f10596274223ec47d05711c6626489e28e0f18141e5452b8a0242ca264c52b09910ae612882b88e0b194c8fe43eb87d60052381c7410e031ce42c046f98de22192379c2510e82435a377c07f045508fe11f84f48dbb1e0c3c882828db30e4c11446d78eda1de414146d58006488a368c13b234a3cf404f441fa362116c20f8a9e8d9b17d42ff85808d9735a490646c9873a1cbc25f43bb8c8e4cb425e8459229a1c242f8879487570eac1dd46218c420f521bbc4530dc616a41bb8df48d8b04ec0b091a507d73cf41f546bf8d5e08c235dc58126264cba35bc4590d8919f65328a9e8cdf154c225466d8ca21c1a335c64b1d19198651e84d3144d196612b83028c7f44fc81e85728c73017c25f46339e7a0c42317c8c50c2d18ae171926c8c53154c30b46258e3a44ac143461d83163a2411887b722c10e5e1aa82e30d79043694c81b70bf20e5a009c013021a43c2088c111048514fe3f7864b03ce1bb4370853e84370f542c0417f8c5e05fc10d46198bc644bc97d8766843b029c31a821c80ff194403f46179a12184e2768e228b8314ec794436f8a9a17043eb80530ca61bd41b743798f4a15440c4845707f60d1c1bc45fd8fd645f22f7c5230ab63aa48a945ed8bc60b343b545eb863a09922f4c53b104e07aa2f3c6b70cdd0bce303879685e31e9c77842378c623b7c34c82f305e208da14ac24f0529011e87b80468bcb0c6c32f45df8ff6049a081c1b3020602fc8db45dd888a2c741f945d38a9a17022e7c7dd0dda170639187d68abb0c9c2ae8fcc822304442e0427584ea22ca132c265221d170e1918efe87cb044408283e50b83019c0a345bf85ca00021a6cefb069916ee16283508b6f22ec79445b584ea40922d9c7fb26090dbe0cb836e8b6320f4213801a8b5f1a0c1c745ab9e763114378850109fe191431d80bb17860bf436287d30cee46722d4c72f0e4a16022cec4532671165e95e9294811319c4044458787da19044814583a132114c2a8858717750de61bb8379019a160c92392ab213116162a685848b2b152c8d2816685c30b845dd458f873e2a7a2c5c12b224d162620f84c280cb19dc03245878846130a2c2c7d70ac219f440542b18a460ac445a45838312115c8d8438d8a620e322b8c551045d15b62a6822e8ad30e7c04540f5868a03d22b2c18f0bfa08022b1c22107250ede37585808763087c92343ab8762394c1d58e5c87630edc1d88e468a871c142b644098812290a29fc2071ff6473c36f452b858a0b044e944c993ba0af45014035806a4c5409143ff8d5a3a4a1e6c3ff1c9d00ae01584c8848b0cd4777918103660c14386931104890d361938317079a148c1a6875b0ec23a3c53845278a423922287c35b000108be19d8533045d143668b81d51bc1142e85186f721d114162828d1b03a236ba282c1cf03aa33c213ac88910fe14e413a44db81a2091a24cc6310931135e30d861c8997171c3ba860c899321442cb90aa85570aac3de449f8626433a24dc72b2131126629481de887f10fc8f88d9f03b23732249c63311cd120e1a4936c890304ac81b44778a46077a237c343060511b622984e30a8e0e74046445f9d561bca22ac7f30c7d110689f903d0fa5108612b9172883b1c9c12c82b287f711540c440078f32001c3ce438587060e141fe83fb08de146a205c00d0012051a204ca511f062922203c14f22860c2a0c2c33d040e090c0df87a3030a450c0a792de830b1e8c19e820706163bc40c24401867a0c1412c926e84770d0411d43c585b60f1217cc50b05f1088e001822284cf0cac13343af829a47da03dc5d500f503be1d780ee87cb0bf41f243bf88fa0efa044c7df01110fd60179074842f152c10b4023868a008a1f9c33509910fc601a866087bf14cc37c405d8fce01721eac64321090b1e0e682c685370cf414d43c5867a41121e0ce4f08bd) (ReplayFast.packedGroup 6 0xeec98743bf86720534172872d0a8e0ba412581670f660efc359932d229a1e9c08a43bfa60a0ba48f98339029a151c17286a3081e0e2c28d87c70ef1076e001936d03b60dee2a9926c83ab343c6fe81d51bb5076e2a981db02e5050698a814083b7151c001936d260a0ba48f982e50496053419c81db072a0dec22991271ef604d40b0876b0efe3d9c921437b80064db498282e923e6076c2138339029a151c172824b0aa6049429a83bf0822058406f80d9201e4cac00a877d06f61daa1dfd36d05ca151c001930505d247cc0ed8395265e109c19c814d0496154c0b38135027609748e486cd0e5a1a4435d92c50a2e18cc1bdc1990b920aa66f08e2703a636a20edc00326da0ce41748553089602441c881db0a8e106c20b816107aa4cbc3648813097e1c142c0872b0ee61df41bd41db8a8e059c09a872b016249320e8c5a11029023628084ff0119015e397877300ad073e0e881db0f520aa40e78cfd08c63412154ccf508c633ba0edc1db03aa36746cc84631b2d074650082a90a0a074468c42a99bd237942318de2843717fc2fa8f7b0a2a1dba0d6c0331a19015e03f87ba80074db42a9800300ae13940d681f3a66e4b420d6c337040e139c0d6927101163fe40c68ee4835b139c3c884e50f1a1fec21d81ff031a06d473681350e56112a02bc00309ca015c9b683390a96000c3c687910eee139c27184c50fe61fec1258553035a18440f98091043646c422d82a88437152c1df80b10436152c1fe84c308b20f3438285d912a603a43dc43fda0920e747ff870524ae01d21dfc0b10ea60aa620b87708437152c3318423077e130c67c87531342189c1d141f3a6da000c3c88553035a184406f80bf00ae152c3c687830eee139c26281f32362022c22d825b087607fc3b8818f0846175c10d41f3831a10ec037823e835b015c1f3936d0672152c0a6800309ce006c3c6879109c613143f9824b02ce129c25681350276490c1f58403080a0ff4980823101220efc0ca8cf901d21f0a075c06300b207fa02bc00309ce200a01fc18d03f1000e2a9800302e500ee10391311d19000e00180e126da000c19b854b02ce31d4103814d0b7e1de47a9866306b61fcc0f980570ff6092c1ca84271ef6195c3b6934707e206b44f083c913a1000e83c936d0fe607cc02b854b055202fc00187fb0496154c1ca80df265e00fc037803b213608a410586cd084e20542ba81c706b60f5c075403f884e0e540a687f30ff6184454f900f0a02144c3ba841f07c200fc0f240eb81d620e4460855b0a72299a154c55302e6000c154855326da12c48f981f3084e151c3f987fb04960ce41ad81670276416484d88150bfe0f5c2e442a983e6000c2a9936d09620e5421387f30ff6092c1ad82a90bb61dd47bd8a650cc62a744b6869b11da21fc20ec55b0a7225ca154d1f3084e33e42e4421787922b42100c1e51e96168c26b41e580720dd440a40c9842e07fa001c1f30aa6000c30880c90e66403a064c55326da1fcc06480850c22182c17487fd03f201140c7818b03461b241ac876e81930ba4308860b203e07fc1008063031e1ff43998335019210743ff8708800707cc305936d05d21fcc3fd855309620aa404280870006481c0f281cb0ffa1e6c2be85750af649141f591ef02163b043844003a6da07cc2a982a9010e0214258860b05d207e4001818b031e01140b9854b0672059c09a876b1e7a1af43cd46338672421c09a825d0c6512c663a81728553182c17481ff0402085e2a38395084e0f8487a8453224e40ac7bd41f3a6da085c0f9801b0aa62a6c1038105194a05cc36282a92525085e25881f326da1fcc2a980911006105c2a3932f16d6184440986c9097e1dc489387050eea48bc3a98cf9016246c410b461182c205ca2e4ca9d0ec112c60f9801b26da1fec12588030a8e0f9c31c84b1247e461c2e48611177a167c118822b016210143938f3c8c734db440181f306b614ae048801b26da154c65281730d8a20f463a813b026a47cc1f58cf901621b2a258cf670961085e183878483e74db42a981f31536081c62e8f53066e16fc00d8ca502e61de42a5934705a907ce401821703e60164915808b0a9602c401993010c86194c0b0872083e7085c401852b0f021dd42fb81f30e4602c431c4723846208a438283050d6d14ae10b880326da154c40d87f30a561b12390c6c90b521c8a362c17306b2470a295c2e900b6164c045818d260207e4114865320561c740b9854b1fe61f942298762842f200c9b68553042e14ac3ba86010bee1b142c0870504160f54980822d084602ac3c391a5097d1b1622c817302c23de2295c2e903fe018c0b981610fb61ff4399852a842f200c9b682e90ff6092c2a987d30eea17dc40d85470e4205cc1ac923f02ce085c7f980290d89206e058881a8fa7200c9b682e90aa608040c687d3103702ac40bc17306b216523e9c01b0d6a05cc41e87d2902b4414118480d8316458474448038aa64db43fd844a8fff05cc0b093428ffb3ad47aa84be8ff3152c0b3813b0fca07fc3f3c1f9031a022a3f2c54b20563fcc25c47db82c2053400d843b031a107a3e9c3390a96059c63a82e90fe6407c21d81ff031e3ad481587628f970cc40ac47c7887e088492647a19d6a45c489f81c3207a47d20acc1590f4101d63d987b900ea1f1c92789d113e6))) (q (q (ReplayFast.packedGroup 6 0x26e65284530ffe468c2c4839d08f6096c0714075994a16c4652845306b2026c2a3844b09c201d41ca84b903461cfc15392170606200204dc45302c20d7c0b0854b194a0d6400d802901920a9412c809a854b006c39f83d1100103260b08359087607fc0c6818f03763d141b482f1045a0a9403f809b8b062002014c3bb0052468a03bc00f26da2dac0018553013610ac0b982e100ee0322170c0c9194a13cc0b9801b027a0b8440085330caa03ae980841e8193109c27980c88137026c21885530136003c9b68b6b000603ac0b98077994a04f42a58359072a037c03b924708b6108454f84c3024a127439c901f07321bca03bc13d0a960d64006818d087607dc2fc860306d21644178807f00ee425440040eb8aa605cc9b68b6b0136003c485854b079a0d641ca924708b62a7c2618bed07b207fa04dcb6b26da000c2a9809b26da19bc3fa80030aa613cc652801b001e0d645b5890b09ce03ac29a841e81d715949a482eb07221dbc3bc85f301d63c321c8c547097a163c7ab925081930eec48584bf00532fb40ff85c70721003e9b685530192003c231800f0052154c00d911480bf114c1e3805f0115003e007809f98ea41e2007d36d0aa61b14014855326da2dac064809f001e138402d8f131ff2063435f43d386ee29ea007c43106b20f4c045800f102d0f4e229818d005a05cc11886ab0ff10f1e019802f0919027e064802926da000c2a9809e80bf016c02f9126813f027c270844a813f114c04f802d0ad2016c0458f7b072a3d34962924307a63e948d0409f9e4a0f1c043809e81934db42a980290192206c35a85b08193154c25880c887a314c439c874100fe0e443e082a504163c12064c02926da2dac00185530a0a13841e8860901910f46270845301923dec2fc860307a23d3496283ed1b4e07f478291d28a0b4db45b585530cde139c35886a90a8e07fc75a842507de205a273c009031a10ec4a681f689af152486881ff08db21241c840298aa612c401441ed8a8e425439f81ec816b000c9b68553103613cc90687ab26c617a428f8a2309aa282a014c02926da154c23680b508c70f6c1e380871036027a05ac46d00524db45b580030aa6206c27980b50c9a1ac49808463013d02d640d86c50ade164c0c69301263e195438e88010cba02d2236c029084e11b21e6c009031a0f32236c029085600a45b580030aa60eec2a3923f06fa3d342e883bf00ce468a014c553096200a21b4c30504161c0415940c9819210ea04dcf250fea1ac42b282eb0cba07fc0dd80e308b20da2014c0030aa6026c01483db09e500a69b68b6b00521ac404d86a906b210c4231854714ca1fe425d8f850add118e1e3805f1d6a1f9a04dc0290d521ac45b580030aa607fc75a9281010b151c2128a65112240ac25d40298aa632949b6835916d6000c2258395005212741ed83d9087607fc80f818d031e021440086c500ce072c2be91950ba218cc9218ed104461f02042c44b072a151c76a8067037a1dbc2618f4d03fa0fb496240298aa6112c1ca8547194a4db41ac8b6b0006139401483dd010a021c04d87a3013e3f0c236846324763b4422d8303097208849044463826a3cf41fe409b8a8e32941ac88010f4a3b540fc818b013e088418883fd1da100a60018553089613941ca8547194a4db45b5802901361e8c0b9835902760f34110818b07f90f3621d81f70bf2072a04dc3950a8e32941ac88010f4a026c231806703ee062c110831118121d7204dc8010f4a0d6409d8241013607fc0fb83cd0c06062c3b740298006154c22584e502560e549b6835916d64834014861d013e04940c6843b07a20102014c5470aa620045c4865709ae0824014936289cb0e5425f81a31e9a2992014c0290b29135e2f480c7138107ae27a88bb1ce61d5c0f5875488db062c31243bb9d6a0eea1bdc37b1529096615a82b30b961f5418282590ddd0dee73a837a83d746640f5409b9002026c014c2410051118e7688ed5062208840fb440584b2038a1fed3470ef212e204fc359102e05cc104809f0a963a2428b934711210f560c6803f1ffa08c21e6c57d03fe07dc2e3818b008a088425f92cf06210efe0e58390877724541c843698e720da21c8c1ff0ea207da1bec1ff03ee167c82f437b94fe2a4a1bbc9cd116a26fa174c1fb0b7a072a10dc1ef0eb608c210bc1ef1e9505067c2828d028102d611882290ca60c141bb86b7019a15ca04dc535016a3d0c04d41db8a720cc46324075a4ea068a02bc5491daa3ad49aa4003a6da154c0018057040e4be4982929302e5015e001936d0aa649b402b84e7000601d45f4878b03ce19ba03ad36d0aa6000c936805709ce4db4174809105ca0b7c27184c5049640fc03a4057a6da000c1bd855302e6000c0ed86e126da015c98282e923e60b945f4901904961d3c2a9814d0672112c1ca8f7b201e086c44885010d86058496291670cc6088c6ee82a91d661f2c10b40578e4a015a0edc00326da0dec0ed843126da0ba417281db06fa17ec2f8877d0f12038c35b83050d5a4b74116437da6da0ba40488003260a47cc17281db0aa60eec23683bf261e1acc0b9839106f90efe31e83be86fb053423685470ce61a8c20a86e307164cbc3ac863306fa16b21dfd32d0dc61e521ddd36d05d2024400181db0aa605cc2a382e50aa610ac29a83bf02c2) (ReplayFast.packedGroup 6 0x68e1aa8562816b000c00f855300164db493682ed0f42112c20a854703463ed448980b508a6138425c40b5887e02d20d1c54706761f5c341838f02e6497c0b38201095e0f820a0c00b2499007e00f86a726da002c97a81a3051a007c98b85530c5649b42a381c7000610c420a840f0d463fe41c582e9031e08846a9867908b2146c28e817307164bd419c83fd072e13140f380a38756028a00fc55300164db4936844b003e17140f8860303de1a44016c20b2369007e0d1840f082a154c225828d26da002c31592f50a8e071c001802d044e089417483db02823ed400f8913001e19b425c41418f4a0cec1fe8172805b10542a9844b03460a349b6800b0c564bd493681c700060e2c01682e9006e063c0f78fb5122618cc0a08367097e377426281ea83df0cec2d7402d805a085a0d1c55303461a8c116823105fe063412d41a38aa6002c9b6926d034617140f880e304520bfc105838f0d21068e9b6800b25ea154c9368547089607bc0b9835502ce068c09d818d05d107be0f7808704520bfc12dc1a302e5096614f91a2849b47b492641e58aa6468c25c812b098a365205ac1cb016907562a487cf0985028e1bd80a2839f04148af83ea838f01e435a80638c4e438a005c00b040e154c0b981f31cda018c09d8135263e1caa0dfc5471ea6041434693451fde130a0ccc1bf0209018e005936d06b600042a98ca500c6151c19b8207000647e407093371c3620043bc86630f464d1c0cc8f7b098a13846ee80d981b2257c8cc897281b3036455641998016154c8fc844a81b30f244f840638016081c2a98ecb02e5003e3d1800e80b31cfc1f9400f8a623f8a005c55300060164218806310021e8c0f2936d06b6003c652800b08a613841b385311ef63f8c81583ef02e613842298f7b06ce10c41ca813b234a09641b980d907c1002e2a9800300b210c4031880103ca4db41ac835b001e073c0b987a30aa63294005842708620e542a3800301be37740cc81d5098a0f6c1ec84f519f223049178953038e208c03b84c3232a14043e08627225e25b20eac431072a2a7c25f850108b248bc3a0825900fe33e483e87c08333109c6ee84310331073e2a9805900c607949b6835906b6003c0b984270862000c8438c751bba04ec0ccc7a104b233e41ec8199039e273c4e284691381073e0ea84d30cc212a451041999bba01de51e89cb095228d2031d36d0fc61e9402c842708620e542a381e506b20d6c0078553194a018c22984e106ce3dec005902b0f9e4b1492183ed1f0e07f403b837119f2036683e848a80c74db43f18059084e151c0f2835906b6003c0018b8900c6066405f841b212a03640e7897913820cac38c41cf8bd20b1c4be4199839e003c02c936d06b60d640f287e300c6109c5c484310a8e000c2a9824d09ea22f44608e751046096c0cc873f212a434c33183770bd2203c4c4425b896210c42a387a123f633e41ec88490c1e167c6d1424d89a64d8c2f489c4839f003c02c936d06b60d640f287e300c6109c5c4800301b1066621887a109ca0f6c1ec8cf881b3272c2f4898a80c7154c65287a5084e10c42a3800326da14d4031825b0836104406f80d90ae61c9c28d8015245e1cec252825919f2183c1268199039d096e2188547177631d409d87a104b233e4424860f0b3e0f642cd81cf839e259a12cc3dd21360f5a0f2c00f12ad072e9af89a28347421c09a859507de1b42071c59925ad032624a909b050d02662a4909480ef41648539074801705840054063a1ea07948398f4a80b34db400780770122006c00185530a8e104402c87f50c2a112c6368533013202c4393801500c60d6c67c895680b301dc20b854726da003c04880030aa60d6c064880105d61abc071923500b2018c38d40e38aa620041ad8161234648bc38d895681934db41ad80770836151c00780910036000c2a987eb212a15cc30a8f250f421cd439d8cf90e0a0c1c3c28061882e151c0a68161107a13cc40984bb236202c43a9400b8016242c90b80611e6648d47ae9130816b13d445d8e6f1342264426089a6813f412491791a281370d6c67c4077801e024403b405995720c1c02c4077801e4db41ad807712ae1c6c04f87a080b301642ad88bd1cea026c8bb8ad90bd22ada04dcacf0bd22ac203bc00f0006185479280770036154c652883d016901de9b6835b0036003c0018553029a20f4279852a80eb12ac20a857280b32b5c2f48ab4807f3d540e585d12081003e2a981730aa6003c03a936d06b22dac001854b02c201dc01f843100b2022c0c6802d0462191c064403f80ee003c0b0854b0aa601d402c8b6b000610c4045818d005a08c4355803f2412026a03bc00f02c24db42a9807500b20d645b5800300ee068c04580e303470634016822904620c148df82af100206ec328836880ef01d42a9800326da2dac007854b02c201dc043835901c7491c22d83db0ad101de02c808b031a00b411883ad00ee481c04dceb5234501de1ea803f073a132c8d140758aa605cc2a9936d00062dac007807700ea10c42a98077194a006c41e800f02c24db42a58b6b0aa6000c03b80750aca0d6404d80c981921ce43a080e28193468c159839d0809026e007936d16d6154c001807700ea139c3fa8a9d0fd6006c0b0854b0aca0d64923809b0e1a25cc29c855b117639bc3e4832d12bd)) (q (ReplayFast.packedGroup 6 0x289a03bc1690566285426a80768567096c26285390ab622ec2ce8792855f1484154c4a912d9079619781e4854f28541b08a26854b151c151840d073e042428d42a3a6fa2a7a150c431051b08b40f8c9730a4207c44b642879cde39cc2a38e0925663c8c288848084ef14843c94273a3364552138c93b014e29a200ec01d128508b60158553049615243f1838d045a09b62798e2304b734c450884d3141508b61168553086605ca116c02b0a921f8c1c688af049633ec116823f92ce134c4b7422d805605a4001866309ea2304411896d00a304144ac4039807201420c3c537030d01567da805483df07bc8ad422b829a0de2114c54d0b9d013e263804e844f0d242a14225866a3cca110c7a707f5086e1519344842f479429f4201800625a20fcc7dd0b5504562a3811481771f7405d41878a3e061a0f9c7df0112076c8cd85010f7619148ce81fd22a9076e8cd87bc839f14844b241cb918e20940df41418c6211da015c02b2101037e2198415234500ae9b6895b01be00ac54e89610282072c21c85b51471072e19184a908ee18c450e4141947e12a421c8a3681bf25944b081cb0056037c0698bbb068e154c2c284af0872202c05e81410cc64cd451a84d50866283a0e5c02b12e1071e2f791530c6e13dc4534141828235da0e1c253015a048a015c95b26da00ac4b081c712e6259429c85210ab612a4463896d104a070c0df8958838f034c63a802b12c225cc4b7896512be1c542908b288057256c9b689610396034c63a832325e21d140a681c708c2003c1f1896512b2257c4b7896d0a420c5410181bf0c6a170c441888709f213ec43388a505f6208c96383f7049e369434e85e30055072e0e5814d0a62003c89d85870991072e0698c750e8a071e4af896f12ce16ec269906c83871fbc37040df81be25c20dfc323250d063637d87ba8283315405f8bbb095e388a082c6350d3103ae31a8c5881bf0a8424d896d0cc64cd206cc2cb2675032692b86f50b0101567b38054813f07e485481fe80c701e4031830a8067151c75a8033153d00be018802e80df484c064402f805e1c7490c40618a1a380a028c5491d02110201cc7a10a8e412484a85d1237a0752019ceb526f900b62a481ff049611b200fc5470fc61cfc82a86568007000c48e400b87164292001c55302e6007c8fc855302e6007c0f9803326da002c00f92b70006154c54d82e3040e4c7c74883371ea604140e785d103c636c401685808067007c01980e120f100ce00f803303e641e2019d36d003e002c75b81c7256e0cdc103800318ba0b8c3bc866f072a00cc0df8270806719bc9b6801f00164adc171820718ba3d4c75b81c7066e000c1ca87790cc6151c63d840f07fa146c262851d01b1007e00f84270066024483c801f0856002c9b6801f0066000c2138339007205841ae854b029a154c30a801b013e20f427980510552388c0a090e9024a1eb2028c553029a006c41e84f32086388a01cc54b02ce493409a813b0b4d00ce00f84270aa605cc0018553003e0f9c00d854700164db46528eeb09e64bd4019890b017e2fa406f8aa30ffa00e48b4841700c2204c8d1865323620ffc0c681fb00de08fc330853900a100e61f38547194a3bac27992f51216108c0e58a9f03de140432980ea806741e400f84270036154c9b6800b00660f9c2a38be90006053419c81671dd618ac09a813b0cba2a8c1f593010c9a100c28d84b50aa613cc13980768067151c19d87d903de194c0c79301046202ac2ca8172803f154c0b98033086200e40b0803326da000c2a9801f03ae0784280841709e62a7a00fd36d0016154c001803902c2152c00f9169082e468c3868a9d12b6076c4b94039a6da0ce42a58167027631d401c81c30006002c984803306ba071c1268d930ac6028e9348956810b1eb47114039a6da002c2a9862b067200cc1ae801f22d2000c01c821b03d2192c54e89730a721f2c2ad88bd1cea0f4a01cc03300164db4218801b0aa618ac19c854b02ce04ec09a8c7506ba071c00f9169000649341f88085007216543198f3d07de15e41cb8425070612b4248403988a60ce42a5816706ba45a40c680390d5a17cc259822b04164d4c54e89730f96256a01cd24d0072063419c854b02ce07ec92d8ff30fca2a7426280a2810b154c6ee84f31c4619843d587cb1fe602120a0c19504da09dc8b991b080674db401981610aa6112c1b3800b003e45a46ee820080674db419c800b003e000c2a992c518ea140c1f785950896085c018802f00660f741ed8087234247cc0a04217803e154c962800b26da112c19c83ef0b2a140c9268fa5007246846ee800b26da007c8b4820192da25cc0f8c4a912b507ae30d85c50d3e1a4200fc41b003d072e4858423039613cc22c8a9e8397108c2a389131216468a0d1c38b214a0d7205ac33b071d007e005800326da154c936801f09620bb405a907f26e643f205ac01f016a364c048843107b610542a9800b26da49b400182ed034600c40cb907503de486c25f41a38006007c2a9800b26da49b417680b5012210c41ed8f2b0a8e08a4118830505fe05cc0b383f5050a168440a88c50283388c15481ca816b105400f855300164db493681c70006050425887a105da02d421886a303463d2c01c83ab087e296a05ac141003e154c005936d24da071c00182ed016a) (q (ReplayFast.packedGroup 6 0xb6c85a40a38c6a44ba04dceab050d026607f866a80ef037493586270ca201e474190f72286033c93740758fea0692036c2df19fd01662a485fc80af0b5c0004051a2721552020c4d1038900fe29c91970f8900ae3789257088e0b9400e919d0c0e1cbc3cb400f801e2a7200fc0fd004900260048964801f40646ee4009801e007c0158009014e00cc4e640398cc60fe41f192c4806714840e3400980122472015c01f0012000c4d4401f801e002400f891c8053000c4ac401f800625648ba8970801310cc4ad84390056002412582af12e500464c6915312ed002621c8521005600440b480330012131412d80770052114c2a488af0256105425d4009803e00ac19d80110a9222bc0048033088213d446088230c2a05a4290835d05da256c20a803914821524457866302d204040f7843f1aa6065c1d581e1149900e62a984150c2a006c197937b0e3204ac05f840f0202388c03684f302123f8c23c83ab133228448b58a0e803f00cc0048553005600440b48521003e256c197937b0e3204ac05f85470f42123c90d80de806700ac29080111d0201dc004855302d2007c4ad832f26f61c6409580bf0a8e424c019815912e500ce8248258801300ac00881690a420024262825b00ee15244578e81005210542c5400980560024008800f0a9222bc331810101fe10540f78033031e038c11885a30756258a019c4f51182208c45e8e750065002600880390056154c0b4804109e6114c00f800905c61484007895b26f604ac29d8011007e1c34762877a807f151c1978719017e154c0f280df1d6a123a004c02b002205a400f85210072256c1978719017e4dec0958553008213cc22984f51176006c080854707760794143921b084a123c28c803f0baa358c0048579070a18341d58a96808300447114039a5ea00aa00fc27714a50046007802b0aa6200400884c504b6007c30a9043007218fc028403988a6152439f82d50131007e008800f003d00a601484d51302031c4f240299316031c4f8401f8aa6131412d802b003e154c40087cf0a92131412d845305a9007e22988010676026402b880106760d6c0514011805605a42a9800f100201043e786630022016422985490a4200ac20d841501be00e403a813f026e256c0f2802922860d6c00f40758aa620042a486150a423e147c6895b03ca026c52040418aa6003c400802b0022026431f861509ea22f473a852100ea03dc176804081ef268c4c988b5134901d64ad8553001e200400880590056026431f835b067615242b0815b01f2040403a84af084a087c03683ed07de07f400a80cd8dfe047c952405186b601060808cf8802300ac0b480108067014411a402d8316450c8ef81d110190046015805908a6154c00788010a92006c290803300ea256c00886630f9e0794014807508a6075420787cf067615241ad810101fe00b426b821b00ce0424253847308e211e47a080cd0ece063c020402989ea23044118a4d020a25da008c02b001e016408a85531002114c01980750676152400d8561095e0d6c19d85490ac21cec04c8029084a0fb40fe83ad0022063c07f823080230cec0088560805303dc014401181f2040421283bf0a320fb41f780111eb104562a9880108a600cc03a833b0a92006c171811501f2040409384f51182208c45e8e750a9202642b084250e6a1cec1f685810dfe412c1d68c210bb608b411ac9b722a628da116c69d03db18c431a89ba824f103c0ea821b00ce042456540338aa620042a4803312b6056c3e782d4822b0cec17180a3820200b2019c54900660a8c20a809880b3154c01584f302d2028c30a84f5117a39d400788010a9214844ad811500b2049c04c863f02b50166015855309e6003c29a8549003614841e080590c7e056c3e782f9082a037c393812b24764dec1088a46822b00ac007855309e605a4051895b09ea22f4400822d0a4207b402c812b26f60452116c02b001e154c27981690146256c30a853509ea230441188010a92006c290863f02b6198c3e782f9082a037c393812b1f0a48ec9bd8381149a08440f0c1051575056e07c8d2480b30cec39f809900b20b5c86986892379049e3e780df02564dec20440a38056154c279800f0a6a13d445e8801003614844ad80a3022a0cbc9bd8719025615240f681270f9e037a093c0bf155e3ad433e41159cea1022051c4f306760b8c2a480f9020200b4152845901461f3c3418f2f01be412c10d894a814702641dd8a64803b1fd43788c4523ca049c17282fd24f5003e150802b051a003c21c907906724bfc04887f500064c1409387a1121a028a007c2a1001e0074116893d066200ac12d828d0fea14c4757863b26a61ef437381e103561e8c290855312461c3421c815a803b270c26a89ca801f00ac14687f5045a10e400180b9001e00746a3400f8542154c08a84f300560a343fa85310f7a1b9c75786450c7616040d5800f0872000c3d185211d8a1c340adc547073a468c0b9814d067204d409e8fe304ba0fbc8784115805608b4150828d001e10e400180b90fea1e8c2908553198a352c0b9801d06723b141988a850e1a198c0ad8c75210e35dc08a82350a0200cc6f8415b82e6153c20b86112345003e27a88bd114a00ac14687f5054214842a98439000609c405c8bd11a9613cc298800f02b63aba159ca1509a2) (ReplayFast.packedGroup 6 0x26447388974801b00648b185a10fee14b43d1816f066e081c95b806306060aac137807f2532122402c81b704ba003498b803a80fb25940b780b902de071c3fb8d46802f017400b896d12c225944ac80950fe214b4047843702e2315403e80bc811f02543f8808f018a071c94540c582d625cc4aa895b0a8203aa04ac959011e18d44ad896f037e221c4118da5085e258a047c96112ca256421b808f0fe202e40e385671a96025448e8635038e0c9c9438887085e20e4411896301da0ee434e40a1857a257a047c0f512ca10dc4b9832712de036c4aa8e6d011e4a1c4ac408f82560c9c44088831cde21bc433913312d204f44ac891d12be0c5410e8715058a0a5a00bc96d12ca15ac00b40858d1a175c20b824680bf081c19e8658802f005c02e852d014210dc3de8eaf2316017a039c21101e6023a02fc5a101b201741648567085e04943a7805f012217dc6bd8e0f1c461374713405f824a021200bc05d018a005a021c40b1cd9005e2968eaf0c82189c3de85a10f4601e421b81710a8a005c021805f00e60366217837e80e710bc039847508fe0e0c4b18e23078e10341a58d1680bf256c0b8852d0f7a383c06c805f232a1a447158669085e0a9a02fc1710a8a14b49a9842f12c6159c71183b5074e0ecc68b8e191c4e017c1d08eec81b3383c2968eaf0c4e231421782a7066219a44748e2b0a7a106c63a8968808705c419f852d1d5e189c03c87bd0b42081c18180e10801005e2968eaf0f7a168410a80d904be23144b381df1c1e0f0443e9267035a43d40218387074a1c7468b8da91a8e005c17781cd0e9606020efc36103be380c13d8d7b08ca159c71141df885e27da0edc9791396273c4e089c30a82178448c40c580ba14b43f0913b05a101764b5896500ba03142bb89710ad625b4318816f017235340e3c91d014e2562062c96512da3aec0e3897102de03144ad8e71123903164b9895b123a3bd40628663046d071e75d8207066e25c40e3831f120e4c340ed850f12b9076e4b88337040e071c18f8907261a239431892b712ba0b94171896f225e255a0e3c0950fda25ca04aceb712e501764b881db12c201745188a19038e244441288b31392323c04a89ec80bb076c4b0843712ca25b418b90511222209445981df03c201744ad41e1923a21a44ac405d80ba0784103831720a2244441287a51dbe0d44331931b044e38444aa41df8c6214a40ef832112bd0786192849883b725cc4b6897112c225943188529064e077a0eaca2d03a328fc91389f2838f28c4519836d13fd04de62a81370e9101ae3ef808903b615d4035418d8e6e42248ce818c838b1e9470887e309be0b5c62a86230e7a42248cd818d0b4a4582035c67700d506ee95886fd0c3e0a041118ed8834f14c437e92c0832b448436a401d803a05ca0c7c339045104de05e8671239a31541a3814d0f4a1ae436081e70622084c85f813682b71bc462282db04a2191431d927b205a0bca00ed0190de20b9400e86070f3a11242754159909a246c3e6413f8aa2008c33f80d109b60ab45dd40fd868e04445dd409d84a2472407e407b80f64572023c047013a084c09bc7b51775042608482d72121049e08482d720c1040e3f181a481bb0cec08192b681771f743788c450dda190405d40cb8f4a0d1406e8207036244f4065840722863fdc9b440fd84a20d0416c80fc8213062c3d28e1104120d04128814d2392065c0ca9089252a426423e8bba81fb44a48cd873d037635ba01cc251067e05341818209239200e204dc7ef1189021e70882db0c3e3b648b0406d81c20f9473640599ea6122472081c100fd00e616d86f121e64af4816929521a500ce291916e80531fcc8a7400992ca026c03680090aa600a402c8086805325cc014800900da026c99b8033123a029c07085210aa6149c45e896d12be229431a8039079100a604d802880670024036809b00522474053803301c2000c2a980b902f21a0408487f521f603f2084d24d049a07a4936409b80da00241a180d1238604ec09a812b0a9605a463a85210aa610e4093809b230635443478c970e7612dc25784b50866109492183ed03fa25844ac8315021213d412d8f05110a1f0204dc52112c2256420e88c7104a026c1938972824f451c76181270cc6281c1e489e28213231c4128108824f081c761914321de090c3318e89034e2a3c4f0829313e902561908498810f152c73680951aa21a3c07092c5026a04ec25b84af096a112c1f683ef002a07f4043845f2309021e1ba80870c060f8202cc05926d903fe09e80fe822b089411c814a820b1a844a440ff85ba091205ac539069a156a036c95520f201b407f80b5020a148429d855b118e20944ac83bd12c1041608a806c816b092c00483450a9214ec29081150ab6041446088bf0fc6119c1c69265104620843eb86630d0a25bc15d896d0e1a02d409382e3031a189c34b85e312ad049e4b3912512b904568a3800881ff03fc036410992de2584102895e81ff002402c908081374a1c4b0406da10203fc4b985c1117639bc0048337063e0c1473982891182208c084811500da4c0c04d4115866e0c7c1038e6f1e4625644b6896f0c6a1c54897895f22fe255a084c337063e081c29d810581fa256207fc43920f103f62f7897081f30b8c95b40f78cf64a6a071c495255d037e8ce8948819f))))) (q (q (q (ReplayFast.packedGroup 6 0x49624b81251a121f8c2a9861282d714dc88d855b0a4628ea0afc04f0a6e125c68485590a4628920acc42d02e504963f188c4818f04b406340398072479404481f900d7278c9138a068073154c501806b13f600e40928a0713f21484034406b8a3e099c03489e300d6281a019ca25144200cc4d8401992e625b400c895e8283279c9138a1c824f27a49138a268187030c4b440d39cea034a084c32f0a76057c8c9884d0a3e246c552916d1541041e017907881d3109c12d40c3805e030a037c977131a2614037898e8187011c83c40b5816a2a9a015c3170a46131c385401d8056007205ec33b02dd02460179080805314cc014402f805e256a037c31d01d101962918068800b133c389800480b707fc02d809e805f00bc4ae40398fbe2312017c03902b200ba023c42d001100be023820126da000c0328347029a00bc0e2923719da042409381170d8e014c08f88dd0761014e29b8d091546156445e88ab12de3a1c4b3402f8aa209040178053071a25c2029c20100a600bc0378091099e14dc6ee8557117622b41a3895f12e2259c38b84df18c204ac9854091800615442a989f114760e343f184ed1a1218ac05e89a280df15441178970805f09e402982010a6e148c017855b1182208c4b7896d12ca18c4897869d12ae176c1719068805f1e942a8814d00de062422682790aa6014c29182010a6e000c1a3896f12be02d47b08717012222ec1ad88ad2466128c4ab812b031600ba05ec1a91bb501be10085370a46154c02980031a12156445f8821117622b4276896f12be259c38b86cf264231841458dda80a715441a382e503921fa497b85d30dea014c0cb806f19d2255a017c1f7005e0ec2048c0910aa2053405e8c550c561a2486c874912121ae411084ed1be2399c731814103b2074c699816b1b9502462a8834705ca030c0e487e925ee0dbc39485d30122041c38290f3238a1064129822b1e61011e9b68065008e1f8c13c817112e201f40be800912d214dc4b6836b0cbe26ba0bec14d12de06342d88969099e05f20c6c96f1a3a06020b6c193238d011e032936d02e21e940a680bd18aa1a0c0c682d7008e002441e842702d90636032936d068e0d720c0c97102fb256400f896c82e30d1c0b7c2e50fd20d720b6c55304d9011e2e68347029a011a0b5d0cb2135056e2678a0280cb00e4032815982d225820a0ca630d9e297a074c53904c9019601c897312c203a429c8141001225944b4852100ca25bc91280b5232d01962238627060201944b641418a7214cc85b802912da25bc18084c10c4e246c958887f22b2259a074c96101d225cc4b883390102177c4b64131898e259a074c14d12e614e40748009000625644b78971063a16c4132896681d325bc4b88055016a0012069c93f1282009449c40bb9d72278a04ec7f50c2d019619c85de807f131c513403992ba256c2418039007e0d1c0a6842d001201944b280b512d2148429b8555118e209405d89591cb20b3c1628957013a257a032c42d00ca00fc3a783490aa6202c05e866312ca25b499a89708177072c88d40b5899e25a2032c279007f1d3c1a4855300ca10e440488c5085a002468489731bba01544b68669007d019605a842d153a00241918065143a28fc0a08a38816b0c8c2218a9d001225cc4b48069a26614e4267919680cb1d3c05a8a2d0076133c7624039890600e40988065017625ba032c13112de01941a387a5029a1bc43a287dd25de0d5c3dd80bd251a0904802861b0cb6034c2d285a30f6a102c1098f0926d247748658069086603a4675899880cb07e4032413184f210b40048971062e25944b482b712d903ae099821e8073120c0988973087203ac4b785390df200e4004896500ba25b44b485210cd2316401f8627098e4ac44b3405180a21a620a4c5370b8503ae4b98439085a14e44b2895901d625b2098c13112e504de37b8457023a1b7480d413184ea25c2092c6fd118a1924404410b8856002205dc347017503ee10a8e29033e4cfa07ac10b1e6101fe0c582e30c3a189405680f504a601fa07ac2e30c3a062c894912d0dd21bec105858101f649648a040839d120b9c09881c3225101fe09192b10dfa1874894914304aa020c03f81bd228101e637e92b10502189c03c822281db06dc06dc0d52532091a032c7df00d602f40328677026d034e069908681b30b5c128894b0c1e49742e383f2818b0c1412a926e81131fbc0ad40658fbe01940f9406b81121f7c03581490e7a063204cc7b724f502564239052811f2554096895e80fb0c744ac40638636257202ec95f0e3e25a202cc9b90e2626ca02ac96f0e2625a201dca3b0e2628b2006c96b086a003201ac207066e1e8c3fa81d70c9619ac04c81e7256e141c72081a3262e1b7c14d839680430c544454019a0a619a40ac401782220c0a006c96b00ba005c4b689650f7e10bc4b9916300fa00340b78019203224743df8e4f12b600d402a81eb1d76150401089630ace03ca01ad0190cd2259c4b183611c1900663df897300fa00340b7816d0fee0064217803b0c2a45ac4b7401982da003400c86c70fee1efc97a803505c6016201ac7f725ea003400c86c70f7e00d402cc42f00b100d61ae82ff03163a24462803503e9016602c895512de39c44df89c10582076a02cc933123e249449589270a8217840be403b9242) (ReplayFast.packedGroup 6 0x97c002800f092e034407b80431cda02761a180651e120272021c00f092e097c021800481b7012400784971a12154c276800b02f20bbc069c9570d620404292404984be0014070800f001602cc3fa815f117a097c002835b0002377497284970686010c7368d0904be00140328f0905061b1c02440c5860a05b484640bd8d4a44341238305041e172c4a58580816710ac005407b87ce01ea03fc2d90479014e0f68e288017014c03f88c504be0014007800b0aa603e40bc80bd018a388c29b8497099e056c55480b2818b003c24b8553086613c2061c1b318ba04e416c8133041a030c00a40bd80a6154c12f8005001603e4030c42d02f1002e005825f000a154c1b2825f000a018473640b3947628d432f8a1a80c3002c02980b300c2094403f825f000a0d0c9a880bd1fe20a741238243041a4a5408f80c51e820a140cd80da818b1bfc3759298817b05341a182511f9e31ec188820d252a4af406683b680ff014c00784970c510186007849704be00141a182ef00ca01fc030820725210186007849708164a7c0b2881d028e019c030895680ff0d0c032814d0aa613b4684807f199239f2059c00b26d901fe177807880f705340b1400b84be0014070805304be00140b481a5001e01ec005816b117a4b4424b80b91cda484492680d28017097c002834300a60d740a6807f040e002c32990f724dd01fe029825f000a05a40d2800f1cda125c90887b5081602cc926891c80f7014c00784970aa618ba029c07f00a6154c05e800f092e097c002807b101620241b28343029a2eec07483af1f9e0c44062808105b2040c7858285028e48741b18067223207ec80292b082070b64062819303c6196c12387c1209e1a2c845850104e502060dd875e80f7097c00280e100a6097c002807f05c6003c24b8081177603a46a8807b230902062a9880105c605a41a18e6d017e102c032874701023c241419283013a112c374810c80ff097c00280e104be001403f8bbb01fb3544769918481d30c1412880fc80ff154c404835b0aa62004404825f000a000403f81a7060a0944949407f84be00140b4807e818b1bec374919b21164a6a029c25f000a154c02992ad1011030e0c892bb0e39014e12f80051cda05840b48052817b1e943d1880080a7097c0028e6d00a60b8c12f8005001e125c1a18553017e019405e92ad010305b41a1814d10021d1c3d186fd06220a0c7a0811d103a42340a38081036e0df488c40bf85c6094470f81b318ba091c106902f0b2d02f6007849704be001402982e300020d0c20587b51e1202cc03292ad05063ea413f855323b6200204ec343029a3f3c8cd8282810306dc2fc81fe80a70d6c040825f000a0d0c2a9800100a62eec40081a725620f7c062405384be00140008081029a154c0298251034e2004676823b26ea4262029c00f092e097c0028001010205940a3806700020d0c2a98243060a069c029409180020d0c03c408186b6097c002807f9cda003c12f80050002125c684855309da0d0c03c825101b2206495f80e30db61494906892080f3102c95f8065860a0442007c9690216003a024ce75009234445358a73233229d2024ca871555003e0078169008e25a4024814d0b620804074818080a74ab4400404984be00142a58343029a01248e185330f460f9c77192850a361a3434384590c42193c2c0404984be03840024047801225a2011c0d10aa204fc0d891cd0cfe008c5dd8305048e23ec2ea806700920a145258282803b01c4953400f92d2011c9b640058122030c29b802f0aa6001417280bd001e1fec00e81a5021e014c0278559024e131426686f70f3a1814016898080a722ec73989550033414c4af40138af215d43a6400f805e256c0618091000a02f4172800f00320cd4128810f0026012e025811a80330064009402d942a489c4f2400f80521fcc80c800f260a049c02784c7117605f4737898923fe263a009c989131a02044c740058122030c4ad802f00ca0cd412882d7005a004c0d287f5000a05ac025c8bb19fe25ca002c98b131a00144c740138aa6004c40081a480270b5c12884970aa6004c37e92b102ae0a042d285dd00a6056432d804b0afe1d0a029c2d704a20cd403c4013892e014c0b8832f0a6e342408480bf002601f645d804f12cd004e3d182d704a20cd424b8e73115a33fc0ae8a270256113c0a584450baa1c3424390070e8612840ab8281257a15fc1c483630286048c921908f002601fc3de405382e225cc48e8e7112d900b60488cfb00ca0244061853712b600bc081809d12aa043c029802d008b3d847948a1a805b011419782d70a6e22ec4608e7310460574095814b043e25c44b7896d12ca197c318807d225e255c0dc802c821f148c4b8405392b6030c0488065005e040c216809c808b0cbc16b8251066a125c2a98d0915463654095814b088a46e408b836300a6423c36392f505024af43e887cf008a1b540c9810f2112187c1f6842d0a6a240a04ec16b117639cc4aa90651239019604880c312b600bc092809d00ca0cbc0e8852312be489c0968299147901964c5897d131a263c1948064813b062424b855303560272093c1271309062600c817082fb0cbc29b85591b2a22ec0968e6f13de47fc4fa41719312262c4c784cf1f5647fa092c1070122030c0178125085a2a744aa80c712bd)) (q (ReplayFast.packedGroup 6 0x19d40a3811d23ba160496d870d0061012601180070026002c04d801d808e14dc54e825f000a199c5e5801c806724d47fd40238856001a00dc6f7018a0a0c96d881d11f607fa003c05b04be001400580330012034400380e917763adc6a8918511f61b5a003c05b001600cc0b480470a6e001c16d82e700362a7400e401b80b6002412f80051cda002c00382db0816004c01982e72526083c0b480470a6e1bdc46292b10f221e3c8b2865b23d6168c08e881d24fe10cc0248a090a420072003c25f000a39b4009803300b60024005816901a21bdc1a1814d0aa6006c029802300ca0184403800723aa258a030c7a300f1014e37b834300a6201c3ce879901663b4c12140538f46018200dc25f000a39b402d800b006605a4009800901a21bdc1a1814d0aa613a400d807300460194029807981020c42039c013001613a400d825f000a39b402d803302d20024068855300c2014e403857712da014c4b240618dee0d0c46292b10132021c032405b885a00ca024c21100e603cc07780e6806700cc0248577017225944b681c703da350a024c0330026097c002800b0aa60f9c0a685b10a9e39b4070852f0dee0d0c0bc82e506ba016c024927f028e01942138425141a0a0c140801b1d2e025a02dc253026d01261a1814d04a220640ab8281257a0652019c0130016154c80c81788027016c21c80128063156c45d8e6f079e00a603089bc803b156c45d8e6f010a00c44ab401384be001402d800b068605340098207075213f487b929325321bd4041401384be001402d80d1005200240058343029a154c00984ef04861744736854f0d0e019c00e82e70046102c0a38f09013a044c8ee853525321e9c3d7401d9cda0d0c121929321f209441e2809e8027097c002805b01a200a4004800b06860534182830d1cda004c1738023033a102c78491dd0e3a0a0c02486e501d9004e02d816904be0014736830501a200a4004800b0aa603f400e809f05b6102c0468f090aea004c8f590f921ea42bc8b28033100e0c3c3ca403384be001426d8e6d0016034407e8ddd02d231143c881010cc610cc20a80b70115007612f800500b6034473680fd02d200a4004800b0686154c378801d100e01e43c580331c45018650e85ef147d016e005825f000a0244005806105ce00a4004825f000a0d0c0a680e11cda016c10383a903163a243da806514d9016e2a9817900520184004800b04be001407c87f300b625a2018c5370ab6231c41288bb1cde00c4425913713e90186030800b04be0014048c66726d90186005806105ca4db2030c25f000a038401480090016097c002855300c20534736809107524a5405c845c812339b4048817880c300a4004800b04be00141a1814d1cda102c1d48251257a0076378801d18e20f12014c42b0051012637280488053154c005802905ca0182019c9690aa6157c01f84c7064e00ca05bcde7151e0aca059c305016500a621680288167252c8a4402984be00141a180290aa60d740bc409fa57a4afa014c42d005102362058f0903420a12045c21112c500a6005825f000a154c01482db04a205341a181791f9e0f140ab92bd257102164d58eb9137900c605d8a06805300c4005825f000a154c0bc85bf0052016e09881808063097c00280e10016109c01887750eee1db412f800512d2154c0bc802905ca08041a191c3027604d402d8085240a10ea042c25f000a0d0c0058193016e16a2018c25f000a0384005855304be00144b4817900520b9492b82010686470c09d81350062016c042879b0bee180405e408580520b943c0801d013e06dc63880c880b743bc06d80b3060a083c00e86db0192016c28580f504fd016e8c78085011900c64b4825f000a0d0c8e181350276002c2a9817905ca1e0c3c680b300b606dc05f808b00623a1205fc96904be00141a1800b0aa605e41729257209602f62c080b780e231c2059d0ef01b601fe18292bc80933b5c885400f892e1d1c02180488017002c21c800e8093154c2768d091cd1008e061807e801f097c002800b00464734007855302f2069405991f90172125c3a38965038e353c021cf4f12dd008e021825104be001402480d10046030c16c8eee8047097c0028043009205a42a9800b001e125c011880501a202dc05e829d021102f60a6834304a23f3c06881670a1213fc05e829f048e19ec08240bd8572070413980de816f097c0028043009205a42a9800b001e125c011880501a2061412881a709da34240694049808609440078497029a097c002855302f20d6c0248161022a3dac56484448093154c0bc835b00860944007849704be001402480bf1ddd0126021825104be00142a9817906b62064005805701c602da021c0490086002c007849704be00142a980bd02f2034401180f7100a1d1c9588935233902f602480430016003c24b825f000a0d0c0b492e506b61d1c49a80e101ee02f40628243049206d43508ffb0326412c06690e70115012612f800501c2010c005800f092e097c0028553009205e401184848093010c005800f092e097c002816925ca0d6c3a38001126a059405e8957009239b206dd12121dd01262059075028e019c67c404381b6012400784970aa6002c12f800502f2008c4028103008639b406880f7068605340328f091f9e466c14281e302131aa412341038016) (ReplayFast.packedGroup 6 0x5a4005800312d200e40178551021e00943f4920325ee0724386895b0a6e156c45d886f12ae00644af4025821e25a429b8049005d002e4ad8959007200bc4b8803f0002018c3cf810f004a080c483836b001613ec29b866310f225a42b9873f12bd00fe67d896c8073005c83c403192e20ac44b7402d92ae259405383c280330afc14a4017885a0016004896912ca00b40008019000a14ec00b89df13b6018c32f4017805a008c00c8017000a14ec01887e9007217948d589ef20a639cc2db40398a763ca48d588bb051e27ca018c0050a7600b401885e5056228d2018c01912e100b60118cfb002d008e0238001003200b400b80050a76013419b802313ae2784063833300d23ca44e889dd11760b7c96c40238872006400289650a7625c42f2896c803300244b480050046259429d80191e51008e01182c30061008e00489690072073c0028023003322ec7398018807300244b48439002e00c40e780231182208c3f192f512da25bc4ab9229101d00c600b8005001200e480c9307007e25a40a9808f006100e600b804d0872001429d80090072010c5178a29145614841998f29117623040aa89231ce639bc41189b30e2a0a2405189eb0366267a01cc0390009013621c804a8073073c4b78f61117639bc01c4017800a054c840400592aa05a42a98175000210e4002895d12c200244b480170a6e0c4c0e7896512b225b42f291171dfe44dc4b8896f064225cc977895e802f13f433180d1068605340e7800912ca25a44b685370bca25c45478017177625ca002c00512c20c4c0e7800912d205244ad404b83e22592024c971082625ba022c4cf12dd005e1038185002d0016002802f12f5001e26380068087002450b403f9bba003201ad0b7006900ee0a7805e80670534237402d953a0032002c25f000900ae3318c368053098c1308186804339bc7398d550736466495990711f3a1c3c3888665009a0304097884110222254052817e803b18d4028401b8da6114408c8fd8801f0c640bd800e80270b3430c40118252013a007c2bf04d1002e18e8492800f147c027844f08d50006008825f000a001c2a9800100ae05d2000c01d0022097c002800b040e16fc19b80010026447480b80cb0012011c3a3804306b6003c670893503460e4c078926e80270044005825f000a451c008800b04be001400d85bf000e154c4008013001205143a380470086023c6c8401b80020cdc10387a300ed004e1038337000205cc057830b0db10046009825f000a09f400980530056006c04d8011008e001c4aa82db04a2097c002833d153a012a008c0130056006c04d825f000a199c0298009000e00ec2628021099a00440ea8033005200b401f89bd13ea02548a9403f8e0e004a008c011131e492c4be40218012261c50b8a2f145a00844fe403b80a6004c015801b01362a740048007157e00ec2ac898f145e0a444fa401b80a600240038abf00364d6401f8045099e286c2f78a3a808b014c023403f802600ac0d5801c8037014c0048007157e006c54e8559117622f47378e75002225bc02380399f3a25ca015c01304be001413e805300263774004800704be001401c8667008a263c5038a2f007e289c192802b1b2a28fc096808913e900864d9802113d5011600380530012377401c803b008a097c0028049067a094416d8cff00fa011a024c009009225a201dc0530012001c55f8559117639bc12f8005008e255491383331b2a3c8c095870d019e257a01cc0530012342412f80050466001c00986930076006e0298009000e004c0e7801b008e255403a8039064a25bc0348972807f00fc5174049898e049a022c985098e261a01dcaa3008a2afc2ac8049117a0ccc73a8a8518d216e401d8059063a009c3d8862d0b1a179a029c42b0025012651e8a3f137a17ac513404580de262a01cc00712fe27f401c8333140d00c6093937f05ed004e003855302ea25b4018825f000a004c0228959000e012429d836b12e101264c6897702a2263a022c33702dd00ce0048141142d00c612f8005000e004c84082e5066e1fcc1ae402980d627f200ec0072101004e003855302ea00740098a9d000e00c401188bd0a6e39d400888bb1cde25b44b2896f1f3a00a40f68e7320a600cc2bb825f000a0b5c06e80d912ae178c712403393ce26ac8a989f2802300444c140318012261c50b8a291366060c51640238a6e011200ec0072102097c002833700260024003801d04a20b5c9328abf0016073c01185591a12035495881a700e205b432d4023917625549a08972803b007400380130012097c00288c51a123adc00dc1cf00122afc00d8558803b004c00480070fc62afc00d8f29142e05044c1401b917639cc7378955008e010c8298f231511004e216800b8aa605cc003c00b000e097c00280130686053410390f70752006c06884fd02ee02b4054801d040e0d0c12186f7004644a40da9122804705341d492d0803b0b9c949401b8b7e4db2003c00b00360b9c16d8013000e026c011801c8037002c003825f000a199c00d80d126d9006e12f80051cda006c128825f000a20640058007002603ac37b8343006200541068ec88063033403f824304920ab4019401b84be0014736825f000a001c02480f70016181c00980230136011c29b8a9d00122f2c1a180650036090c12480670cc6))) (q (q (ReplayFast.packedGroup 5 0x4db480c895f12de3eac884400fa6da000c298800b123a003c85b80350fea02e44ac92f522ae00b2007c00326da40640038531001625bc4b684f51176230445f8e6f104620840078969266e41e2007c00b06a6230c00989550cc6255c0d980e1048d001600781728007000c003800512cd003e0a6833d040e3a3418880b10156095c06b8199002900160ee89708007001c0018005062602848368092800b001400880070006008410085330a72156445e886d0016257c4b08959233225bc3f992f90f7a255c363800e804313d400ec8bb003739bc75c895e800700140018007002224749b690b70402259c4ac896912da006c983896e803714e42ac88bf104222f44558867117639bc00586d3003600842f6895501fe255a001d36d000a004424b8003216e001c29987a30016154c00e87f308aa0b7c0b987bd0e62070403d82b4803b259c29c8559117e208445e8867117639bc24b896d12de01544ac806911861b4c3b4876506320bd434a80290431000e00580030aa6081c26c8865232a4c7462e900705ba18448c04011803a00244b489710022259a00ecddd000e14e42ac88c7104a00741938313069d00760038ddd0a72156445d8e6f008e3ae44af8ddd000e14e42ac8047003a22ec73780090aa6008c4b087f50b664bd42768957121a372c0bd89588047002c19e8207007600d43358217035e2a3401b802b118500766ee80070a72156445d8e6f1d72257c4b093071bba001c29c8559117a219c4b6801d12de25944ac806906320bd410e891c803b002483c800b00da00ca00cc86d1d8209ac94b40138e26004a005c95b004600640129019021e00e40a6800b003a001c19889230b660172012c01d004600e400c80070a7200bc4b3802512d2002421890b712c601044b840258a3e125c00884c712e23b14983805c803b008c00c8007003a406408782a8804700640038331007200bc0a68023004a002c4b4896f006201a485b81ce804b259c4b7851f00d2042c4b440238072001c00e814d000625b44b7804b098216c448d830912d100764b68005095100662a980e50032000c011891c8033006421680070a7200e401783130aba10ac4984019885a24a2005c5b10011001e0018972800b147c4b34003802e4db400b800300022572001c003256a000c9739079000600c44b492ad0011000e0018005020e001c001800b0aa20e342b88ddd09be198c67d824b031e25944b6896912ce256429b84c70039001e001800b0aa20e342b88ddd09be198c3f18cfb0aa600244b2896d12de25a44b384ed1a1214dc22786d3000e330c66382d30745002e0019079000b15b400240038072) (ReplayFast.packedGroup 3 0x80402389590632011405a8007047e257c4b7824f22120b0426a89170032258a008c0110f46000c262823f0a62011c1ef80b508a641e40a6813d0a96146c7d183e90e0500460228002801f005c9b64003802e001c29c8003001e25c4291831b0ab222f473a87b10d8e00444b4804708a614bc00984e3241637d401e8121029e16c2009c53912e2148c0094011801e004400389710a4614e400e855880234db400880150636001c01380050a7225642f7801f12ca10ac4b640058c4e002c2a985b3000a2594318896c802b004429180070a72004e2ac88bd1cea22d44b74011801e25c2002c38b0009003e0018007001e)) (q (ReplayFast.packedGroup 2 0x14e41b5849f13b225642ad89611176001400d4009800e003c0058003098a00244b484cd001225a429c897112ca258c29385e5117625b473786051d720f2c4af85b312c1003e001896f008a011c26a8ebc8017005c005800f00221fcc97c9019000604c40238ef30402189c4ab80fb12b100460018011008a) (q (ReplayFast.packedGroup 1 0x10a4000800c800725ac000c00112ba005c00480070a72003c005800312e200141008969021625641b5896c800b13344b18005087a25b2002c31b0a46) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30444 : (runProg 6 (evenMask 217) (s30444,get4 s30444 0) p30444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h94 h103 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have good : Claims4 f s30444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3311,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),(R (R Z5008 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1963 104),Z6228,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2669,(R (R Z7638 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z167 u12 12),Z3614,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1355 u94 94),(R (R Z5122 u14 14) u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2177,Z6508,Z2177,Z2177⟩,(R u103 Z2823 103)⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3861,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u93 Z1491 93),Z5380,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6811,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2993⟩,⟨⟨(R Z904 u17 17),(R (R Z4927 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1760 u97 97),Z5784,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7323,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3089⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3333,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R (R Z5038 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u103 Z2021 103),(R (R Z6354 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2719 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z1396,(R (R Z5174 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2210,Z6564,Z2210,Z2210⟩,Z2868⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4735 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1554 29),Z5457,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R Z6838 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3023⟩,⟨⟨(R Z932 u81 81),(R (R Z4948 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u103 Z1810 103),Z5980,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2553 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨Z87,Z3424,Z87,Z87⟩,⟨Z1193,(R (R Z5057 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u104 Z2071 104),Z6414,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2769,Z7734,Z2769,Z2769⟩⟩,⟨⟨Z302,Z3761,Z302,Z302⟩,⟨Z1417,Z5314,Z1417,Z1417⟩,⟨Z2240,Z6648,Z2240,Z2240⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z559 u76 76),(R (R Z4766 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),Z5611,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3045⟩,⟨⟨Z980,(R (R Z4967 u12 12) u76 76),Z980,Z980⟩,⟨Z1848,Z6046,Z1848,Z1848⟩,⟨(R u49 Z2590 49),Z7532,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R (R Z5082 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2136,(R (R Z6466 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2786,(R Z7795 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u103 Z346 103),Z3820,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1448,Z5342,Z1448,Z1448⟩,⟨Z2270,(R Z6710 u64 64),Z2270,Z2270⟩,Z2973⟩,⟨⟨(R u80 Z755 80),(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z7106 u64 64),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3068⟩,⟨⟨Z1009,(R (R Z4990 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1868,Z6160,Z1868,Z1868⟩,⟨Z2645,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2645,Z2645⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3315,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R (R Z6246 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2673,(R (R Z7646 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R Z188 u76 76),Z3618,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1360,(R (R Z5137 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2182,Z6524,Z2182,Z2182⟩,(R u103 Z2830 103)⟩,⟨⟨(R u1 Z421 1),Z3874,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1495 93),Z5404,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2997⟩,⟨⟨(R Z908 u17 17),(R (R Z4933 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3093⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5043 u12 12) u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6364,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2736,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨Z1403,(R (R Z5181 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2222,Z6578,Z2222,Z2222⟩,(R u104 Z2874 104)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4740 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1564 29),Z5477,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),(R Z6847 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3030⟩,⟨⟨Z941,(R (R Z4952 u12 12) u76 76),Z941,Z941⟩,⟨Z1821,Z5992,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R (R Z5066 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z2075 104),Z6428,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2774,Z7748,Z2774,Z2774⟩⟩,⟨⟨(R Z326 u39 39),Z3765,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1424,Z5321,Z1424,Z1424⟩,⟨Z2244,(R Z6652 u64 64),Z2244,Z2244⟩,Z2947⟩,⟨⟨(R Z563 u76 76),Z4798,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u109 Z2420 109),(R Z6991 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3049⟩,⟨⟨(R Z986 u81 81),(R (R Z4974 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1852,Z6074,Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z7547,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R (R Z5088 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2156,(R (R Z6474 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2796,(R Z7832 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3829,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1457,Z5348,Z1457,Z1457⟩,⟨Z2282,Z6793,Z2282,Z2282⟩,Z2979⟩,⟨⟨(R u80 Z811 80),(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1736 u33 33),Z5720,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u80 Z2480 80),(R (R Z7111 u24 24) u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1023,(R (R Z4995 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u109 Z1905 109),Z6182,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,Z7585,Z2651,Z2651⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6260,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2677,(R (R Z7653 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R Z192 u76 76),Z3633,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1380,(R (R Z5153 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2186,Z6536,Z2186,Z2186⟩,Z2835⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5432,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3004⟩,⟨⟨Z923,(R (R Z4938 u12 12) u76 76),Z923,Z923⟩,⟨(R Z1789 u33 33),Z5847,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2529 49),(R Z7397 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3097⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5047 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6376,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2748,Z7688,Z2748,Z2748⟩⟩,⟨⟨Z292,Z3726,Z292,Z292⟩,⟨Z1408,Z5195,Z1408,Z1408⟩,⟨Z2229,Z6592,Z2229,Z2229⟩,(R u104 Z2883 104)⟩,⟨⟨Z538,(R (R Z4747 u12 12) u76 76),Z538,Z538⟩,⟨(R u29 Z1568 29),Z5588,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),Z6863,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3034⟩,⟨⟨(R Z962 u17 17),(R (R Z4959 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1828,Z6012,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z7516,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),Z6444,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2778,(R Z7753 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z334,Z3793,Z334,Z334⟩,⟨Z1435,Z5328,Z1435,Z1435⟩,⟨Z2253,Z6668,Z2253,Z2253⟩,Z2959⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4865,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5640,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2424 109),(R (R Z7041 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3054⟩,⟨⟨Z992,(R (R Z4979 u12 12) u76 76),Z992,Z992⟩,⟨(R u104 Z1856 104),(R Z6098 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2614 113),(R Z7563 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3243⟩⟩,⟨⟨⟨Z147,Z3575,Z147,Z147⟩,⟨Z1341,(R (R Z5096 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2165,(R (R Z6482 u24 24) u88 88),Z2165,Z2165⟩,Z2815⟩,⟨⟨(R u80 Z381 80),Z3847,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1468 29),Z5360,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u76 76),Z6799,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2985⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R (R (R Z4919 u12 12) u14 14) u76 76) u78 78),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1752,Z5771,Z1752,Z1752⟩,⟨(R u49 Z2496 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3081⟩,⟨⟨Z1030,(R (R Z4999 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1924,Z6192,Z1924,Z1924⟩,⟨Z2659,(R Z7617 u64 64),Z2659,Z2659⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3325,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1117 u24 24),(R (R Z5024 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6280,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1386,(R (R Z5158 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2197,Z6548,Z2197,Z2197⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,⟨(R u29 Z1505 29),Z5438,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6829,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3011⟩,⟨⟨Z928,(R (R Z4942 u12 12) u76 76),Z928,Z928⟩,⟨(R u103 Z1798 103),Z5960,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z7494,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3101⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R (R Z5053 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z6404 u24 24) u88 88),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2757,(R Z7717 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R Z297 u78 78),Z3756,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1412,Z5207,Z1412,Z1412⟩,⟨Z2236,Z6632,Z2236,Z2236⟩,(R u113 Z2921 113)⟩,⟨⟨Z555,(R (R Z4753 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1582 93),Z5599,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),(R Z6882 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3041⟩,⟨⟨Z970,(R (R Z4963 u12 12) u76 76),Z970,Z970⟩,⟨Z1838,(R Z6028 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z7524,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R (R Z5076 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,Z7776,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z341 103),Z3799,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1441,Z5338,Z1441,Z1441⟩,⟨(R Z2265 u12 12),Z6696,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2968⟩,⟨⟨(R Z745 u16 16),(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u80 Z1642 80),Z5669,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7086,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3061⟩,⟨⟨Z999,(R (R Z4984 u12 12) u76 76),Z999,Z999⟩,⟨(R u104 Z1861 104),(R (R Z6124 u24 24) u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2626,(R (R Z7569 u24 24) u88 88),Z2626,Z2626⟩,Z3261⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3589,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1348,(R (R Z5108 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2173,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2173,Z2173⟩,(R u103 Z2819 103)⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3854,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨(R u29 Z1477 29),Z5376,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2989⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4923 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z7226 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3085⟩,⟨⟨(R Z1037 u88 88),(R (R Z5003 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1948 u40 40),Z6210,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2664,(R (R Z7633 u24 24) u88 88),Z2664,Z2664⟩,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3312,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),(R (R Z5009 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1964 104),(R Z6232 u64 64),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2670,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z173,Z3615,Z173,Z173⟩,⟨(R Z1356 u94 94),(R (R Z5125 u14 14) u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2178,Z6512,Z2178,Z2178⟩,(R u103 Z2827 103)⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u93 Z1492 93),Z5381,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6812,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2994⟩,⟨⟨(R Z905 u17 17),(R (R Z4928 u12 12) u76 76),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R Z1761 u97 97),Z5785,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2522,(R Z7331 u64 64),Z2522,Z2522⟩,Z3090⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R (R Z5039 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u103 Z2022 103),(R (R Z6356 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2720 113),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z251,Z3651,Z251,Z251⟩,⟨Z1400,(R (R Z5176 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2212,(R Z6568 u64 64),Z2212,Z2212⟩,(R u104 Z2869 104)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4736 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6839,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3026⟩,⟨⟨(R Z933 u81 81),(R (R Z4949 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1815 u97 97),(R (R Z5982 u24 24) u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2554 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,⟨(R Z1195 u88 88),(R (R Z5060 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z2072 104),Z6416,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2770,Z7735,Z2770,Z2770⟩⟩,⟨⟨Z303,Z3762,Z303,Z303⟩,⟨Z1418,Z5315,Z1418,Z1418⟩,⟨Z2241,(R Z6649 u64 64),Z2241,Z2241⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z560 u76 76),(R (R Z4767 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),Z5612,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),(R (R Z6977 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3046⟩,⟨⟨(R Z983 u81 81),(R (R Z4969 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u104 Z1849 104),(R (R Z6054 u24 24) u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2591 49),Z7533,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R (R Z5085 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2150,(R (R Z6468 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2787,(R Z7822 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z347,Z3823,Z347,Z347⟩,⟨Z1450,Z5343,Z1450,Z1450⟩,⟨Z2271,(R Z6712 u64 64),Z2271,Z2271⟩,Z2975⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z4911 u12 12) u14 14) u76 76) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1727,Z5697,Z1727,Z1727⟩,⟨(R u80 Z2477 80),(R (R Z7107 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3072⟩,⟨⟨Z1017,(R (R Z4991 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨Z2646,Z7578,Z2646,Z2646⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,(R (R Z6248 u24 24) u88 88),Z1975,Z1975⟩,⟨Z2674,(R (R Z7647 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R Z189 u76 76),Z3619,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1368,(R (R Z5141 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2183,Z6528,Z2183,Z2183⟩,Z2831⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),Z5408,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2998⟩,⟨⟨Z920,(R (R Z4934 u12 12) u76 76),Z920,Z920⟩,⟨(R (R Z1786 u33 33) u39 39),Z5840,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2526 49),(R Z7352 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3094⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5044 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6366,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2742,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2742,Z2742⟩⟩,⟨⟨Z283,Z3708,Z283,Z283⟩,⟨Z1404,(R (R Z5190 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2223,Z6580,Z2223,Z2223⟩,Z2877⟩,⟨⟨Z512,(R (R Z4741 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1565 29),Z5526,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6849,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3031⟩,⟨⟨(R Z958 u17 17),(R (R Z4954 u12 12) u76 76),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z7512,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R (R Z5067 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2082 104),Z6432,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2775,Z7749,Z2775,Z2775⟩⟩,⟨⟨Z329,Z3767,Z329,Z329⟩,⟨Z1426,Z5324,Z1426,Z1426⟩,⟨Z2245,Z6656,Z2245,Z2245⟩,Z2952⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4839,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5616,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2421 109),(R Z7021 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3050⟩,⟨⟨(R Z988 u81 81),(R (R Z4976 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,Z6076,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z7551 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R (R Z5090 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2157,(R (R Z6476 u24 24) u88 88),Z2157,Z2157⟩,⟨Z2802,(R Z7847 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3830,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1462 u76 76),Z5350,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2290 u76 76),(R (R Z6794 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2982⟩,⟨⟨(R u80 Z812 80),(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1737 u33 33),Z5740,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R Z7112 u24 24) u88 88),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1024,(R (R Z4996 u12 12) u76 76),Z1024,Z1024⟩,⟨(R u109 Z1906 109),Z6184,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2652,(R Z7587 u64 64),Z2652,Z2652⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1091 u81 81),(R (R Z5019 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6268,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2678,(R (R Z7654 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R Z193 u76 76),Z3637,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1381,(R (R Z5154 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2187,Z6542,Z2187,Z2187⟩,Z2840⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),Z5433,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3005⟩,⟨⟨Z924,(R (R Z4939 u12 12) u76 76),Z924,Z924⟩,⟨(R (R Z1791 u33 33) u39 39),Z5860,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2530 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R (R Z5049 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6392,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2749,Z7690,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u78 78),Z3729,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1409,Z5198,Z1409,Z1409⟩,⟨Z2230,Z6596,Z2230,Z2230⟩,(R Z2888 u88 88)⟩,⟨⟨Z550,(R (R Z4748 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1569 29),Z5592,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2363 109),(R Z6868 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3035⟩,⟨⟨Z967,(R (R Z4960 u12 12) u76 76),Z967,Z967⟩,⟨Z1832,Z6016,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z7519,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R (R Z5072 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z6448 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,(R Z7758 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z335 103),Z3794,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1437 u12 12),Z5330,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2254,(R Z6672 u64 64),Z2254,Z2254⟩,Z2962⟩,⟨⟨Z724,Z4867,Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5641,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z7055,Z2435,Z2435⟩,Z3055⟩,⟨⟨Z993,(R (R Z4980 u12 12) u76 76),Z993,Z993⟩,⟨(R u104 Z1857 104),Z6108,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2615 113),(R Z7565 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3258⟩⟩,⟨⟨⟨Z148,Z3581,Z148,Z148⟩,⟨Z1342,(R (R Z5099 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2166,(R (R Z6484 u24 24) u88 88),Z2166,Z2166⟩,(R u103 Z2816 103)⟩,⟨⟨(R u104 Z383 104),Z3848,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1470 29),Z5363,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2294 u76 76),Z6800,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2986⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R (R (R Z4920 u12 12) u14 14) u76 76) u78 78),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1753,Z5772,Z1753,Z1753⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7127 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3082⟩,⟨⟨Z1031,(R (R Z5000 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1930,Z6196,Z1930,Z1930⟩,⟨Z2661,(R Z7622 u64 64),Z2661,Z2661⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1118 u24 24),(R (R Z5026 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6284,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2708 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,(R (R Z5162 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2198,Z6552,Z2198,Z2198⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R Z483 u12 12),Z3885,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1507 29),Z5442,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6832,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3012⟩,⟨⟨Z929,(R (R Z4943 u12 12) u76 76),Z929,Z929⟩,⟨Z1799,Z5964,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z7495,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,(R (R Z5054 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u104 Z2067 104),Z6408,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2762,(R Z7726 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R Z298 u78 78),Z3758,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1413,Z5212,Z1413,Z1413⟩,⟨Z2237,Z6636,Z2237,Z2237⟩,(R u113 Z2927 113)⟩,⟨⟨Z556,(R (R Z4754 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1583 93),Z5603,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3042⟩,⟨⟨Z971,(R (R Z4964 u12 12) u76 76),Z971,Z971⟩,⟨(R u104 Z1845 104),Z6030,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2587 49),Z7525,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),(R (R Z5078 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,(R Z7781 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u103 Z342 103),Z3811,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1443,Z5339,Z1443,Z1443⟩,⟨(R Z2266 u12 12),(R Z6700 u64 64),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2969⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1651 80),Z5671,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7089,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3062⟩,⟨⟨Z1003,(R (R Z4987 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u104 Z1862 104),Z6144,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2628,(R (R Z7571 u24 24) u88 88),Z2628,Z2628⟩,Z3263⟩⟩,⟨⟨⟨Z164,Z3591,Z164,Z164⟩,⟨Z1349,(R (R Z5112 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2174,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2174,Z2174⟩,Z2820⟩,⟨⟨(R u80 Z390 80),Z3855,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1483 29),Z5377,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),Z6807,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z2990⟩,⟨⟨Z894,(R (R Z4924 u12 12) u76 76),Z894,Z894⟩,⟨Z1757,Z5779,Z1757,Z1757⟩,⟨(R u113 Z2511 113),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3086⟩,⟨⟨(R Z1038 u88 88),(R (R Z5005 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1951 104),Z6212,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2665,(R (R Z7634 u24 24) u88 88),Z2665,Z2665⟩,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1065 u17 17),(R (R Z5010 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u104 Z1965 104),Z6240,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2671,(R (R Z7643 u24 24) u88 88),Z2671,Z2671⟩⟩,⟨⟨Z177,Z3616,Z177,Z177⟩,⟨(R Z1358 u94 94),(R (R Z5129 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2179,Z6516,Z2179,Z2179⟩,Z2828⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z5397,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6815,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2995⟩,⟨⟨(R Z906 u17 17),(R (R Z4930 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1762 u97 97),Z5786,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2523 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3091⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,(R (R Z5040 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u103 Z2029 103),Z6360,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2731,(R (R Z7673 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z259,Z3661,Z259,Z259⟩,⟨Z1401,(R (R Z5177 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2218,Z6574,Z2218,Z2218⟩,Z2871⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4738 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1556 29),Z5470,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z6841,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3028⟩,⟨⟨(R Z934 u81 81),(R (R Z4950 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,(R (R Z5984 u24 24) u88 88),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3430,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R (R Z5061 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z2073 104),Z6422,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2771,Z7738,Z2771,Z2771⟩⟩,⟨⟨Z308,Z3763,Z308,Z308⟩,⟨Z1420,Z5317,Z1420,Z1420⟩,⟨Z2242,(R Z6650 u64 64),Z2242,Z2242⟩,Z2942⟩,⟨⟨(R Z561 u76 76),Z4787,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),Z5613,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),(R (R Z6979 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3047⟩,⟨⟨(R Z984 u81 81),(R (R Z4972 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u104 Z1850 104),(R (R Z6056 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2602 113),Z7536,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R (R Z5086 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2151,(R (R Z6470 u24 24) u88 88),Z2151,Z2151⟩,⟨Z2789,(R Z7826 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨Z1452,Z5346,Z1452,Z1452⟩,⟨Z2274,Z6766,Z2274,Z2274⟩,Z2976⟩,⟨⟨(R u80 Z758 80),(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1733 u33 33),Z5715,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u104 Z2478 104),(R (R Z7108 u24 24) u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,(R Z3073 u64 64)⟩,⟨⟨Z1018,(R (R Z4992 u12 12) u76 76),Z1018,Z1018⟩,⟨(R (R Z1894 u33 33) u39 39),Z6178,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2649,Z7581,Z2649,Z2649⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6252,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2675,(R (R Z7648 u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨Z190,Z3620,Z190,Z190⟩,⟨Z1369,(R (R Z5145 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2184,(R Z6532 u64 64),Z2184,Z2184⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z440 65),Z3877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z5414,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2999⟩,⟨⟨Z921,(R (R Z4935 u12 12) u76 76),Z921,Z921⟩,⟨(R (R Z1787 u33 33) u39 39),Z5841,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2527 49),(R Z7361 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5045 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6368,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2743,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2743,Z2743⟩⟩,⟨⟨Z285,Z3716,Z285,Z285⟩,⟨Z1406,(R (R Z5191 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2224,Z6584,Z2224,Z2224⟩,(R u104 Z2878 104)⟩,⟨⟨Z531,(R (R Z4742 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1566 29),Z5529,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),Z6850,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3032⟩,⟨⟨(R Z959 u17 17),(R (R Z4956 u12 12) u76 76),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1826,Z6004,Z1826,Z1826⟩,⟨Z2574,Z7513,Z2574,Z2574⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,(R (R Z5069 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2083,Z6436,Z2083,Z2083⟩,⟨Z2776,Z7751,Z2776,Z2776⟩⟩,⟨⟨(R u103 Z330 103),Z3773,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1428,Z5326,Z1428,Z1428⟩,⟨Z2247,Z6660,Z2247,Z2247⟩,Z2953⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4859,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5618,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7030 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3051⟩,⟨⟨Z989,(R (R Z4977 u12 12) u76 76),Z989,Z989⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨(R u113 Z2612 113),(R Z7556 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3237⟩⟩,⟨⟨⟨Z139,Z3564,Z139,Z139⟩,⟨Z1335,(R (R Z5092 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2159,(R (R Z6478 u24 24) u88 88),Z2159,Z2159⟩,Z2809⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3831,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1463 u76 76),Z5351,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2291 u76 76),Z6795,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z2983⟩,⟨⟨(R u80 Z813 80),(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1749,Z5768,Z1749,Z1749⟩,⟨(R u49 Z2490 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3079⟩,⟨⟨Z1025,(R (R Z4997 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6186 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2653,(R Z7596 u64 64),Z2653,Z2653⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3323,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,(R (R Z5020 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6272,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2679,(R (R Z7655 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨Z194,Z3639,Z194,Z194⟩,⟨Z1382,(R (R Z5155 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2188,Z6544,Z2188,Z2188⟩,Z2841⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3006⟩,⟨⟨Z926,(R (R Z4940 u12 12) u76 76),Z926,Z926⟩,⟨(R u103 Z1796 103),Z5869,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z7490,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5051 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6396,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2750,(R Z7696 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u78 78),Z3735,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1410,Z5205,Z1410,Z1410⟩,⟨Z2231,(R Z6600 u64 64),Z2231,Z2231⟩,Z2893⟩,⟨⟨Z551,(R (R Z4749 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1580 93),Z5596,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2381 u78 78),(R Z6873 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3037⟩,⟨⟨Z968,(R (R Z4961 u12 12) u76 76),Z968,Z968⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R Z7521 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R (R Z5073 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R (R Z6450 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,(R Z7762 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z336 103),Z3795,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1439 u12 12),Z5335,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2259,Z6680,Z2259,Z2259⟩,Z2965⟩,⟨⟨Z741,(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78),Z741,Z741⟩,⟨(R u80 Z1638 80),Z5666,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7056 u24 24) u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3056⟩,⟨⟨Z997,(R (R Z4981 u12 12) u76 76),Z997,Z997⟩,⟨Z1858,Z6116,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3259⟩⟩,⟨⟨⟨Z160,Z3582,Z160,Z160⟩,⟨Z1343,(R (R Z5101 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2170,(R (R Z6486 u24 24) u88 88),Z2170,Z2170⟩,Z2817⟩,⟨⟨(R u80 Z384 80),Z3849,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1474 29),Z5373,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6803,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2987⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4921 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1754,Z5775,Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z7131,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3083⟩,⟨⟨Z1035,(R (R Z5001 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z2662,(R Z7626 u64 64),Z2662,Z2662⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),(R (R Z5028 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2015 103),Z6288,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2713 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R (R Z5163 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2199,Z6556,Z2199,Z2199⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z495,(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78),Z495,Z495⟩,⟨(R u29 Z1509 29),Z5444,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6833,Z2329,Z2329⟩,Z3017⟩,⟨⟨(R Z930 u81 81),(R (R Z4945 u12 12) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u103 Z1808 103),Z5968,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),Z7498,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3104⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R (R Z5055 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u104 Z2068 104),Z6410,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2764,(R Z7729 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z299 u78 78),Z3759,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1414,Z5237,Z1414,Z1414⟩,⟨Z2238,Z6640,Z2238,Z2238⟩,(R u113 Z2928 113)⟩,⟨⟨Z557,(R (R Z4758 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1590 93),Z5608,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),(R Z6958 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3043⟩,⟨⟨Z972,(R (R Z4965 u12 12) u76 76),Z972,Z972⟩,⟨Z1846,Z6034,Z1846,Z1846⟩,⟨(R u49 Z2588 49),Z7526,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1304 u81 81),(R (R Z5079 u14 14) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2128 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2784,(R Z7786 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,⟨Z1444,Z5340,Z1444,Z1444⟩,⟨(R Z2268 u12 12),Z6704,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2970⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5694,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7094 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3066⟩,⟨⟨Z1004,(R (R Z4988 u12 12) u76 76),Z1004,Z1004⟩,⟨(R u104 Z1863 104),Z6148,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2642,(R (R Z7572 u24 24) u88 88),Z2642,Z2642⟩,Z3291⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3595,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1353,(R (R Z5114 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2175,Z6496,Z2175,Z2175⟩,(R u103 Z2821 103)⟩,⟨⟨(R u104 Z392 104),Z3857,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1489 93),Z5378,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z6808,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2991⟩,⟨⟨Z895,(R (R Z4925 u12 12) u76 76),Z895,Z895⟩,⟨Z1758,Z5780,Z1758,Z1758⟩,⟨(R u113 Z2512 113),(R Z7247 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3087⟩,⟨⟨Z1039,(R (R Z5006 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u104 Z1961 104),Z6216,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2667,(R (R Z7636 u24 24) u88 88),Z2667,Z2667⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3314,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1070 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1966 104),Z6244,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2672,(R (R Z7645 u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨Z183,Z3617,Z183,Z183⟩,⟨(R Z1359 u94 94),(R (R Z5136 u14 14) u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2180,Z6520,Z2180,Z2180⟩,(R u103 Z2829 103)⟩,⟨⟨(R u1 Z420 1),Z3873,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1494 93),Z5399,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R Z6817 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2996⟩,⟨⟨(R Z907 u17 17),(R (R Z4931 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1763 u97 97),Z5787,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2524 49),(R (R Z7336 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R Z5041 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6362,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2734,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z263,Z3672,Z263,Z263⟩,⟨Z1402,(R (R Z5180 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2219,Z6576,Z2219,Z2219⟩,(R u104 Z2872 104)⟩,⟨⟨(R Z509 u76 76),(R (R Z4739 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1557 29),Z5476,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z6842,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3029⟩,⟨⟨Z936,(R (R Z4951 u12 12) u76 76),Z936,Z936⟩,⟨Z1820,Z5988,Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),(R (R Z5063 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z2074 104),Z6424,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2773,(R Z7740 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R Z323 u39 39),Z3764,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1422,Z5320,Z1422,Z1422⟩,⟨Z2243,(R Z6651 u64 64),Z2243,Z2243⟩,Z2946⟩,⟨⟨(R Z562 u76 76),Z4796,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),Z5614,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3048⟩,⟨⟨(R Z985 u81 81),(R (R Z4973 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u104 Z1851 104),Z6058,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2603 113),(R Z7538 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R (R Z5087 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2152,(R (R Z6472 u24 24) u88 88),Z2152,Z2152⟩,⟨Z2792,(R Z7831 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z354,Z3827,Z354,Z354⟩,⟨Z1454,Z5347,Z1454,Z1454⟩,⟨Z2276,Z6770,Z2276,Z2276⟩,Z2978⟩,⟨⟨Z776,(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78),Z776,Z776⟩,⟨(R Z1735 u33 33),Z5716,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z7109 u24 24) u88 88),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,(R Z3074 u64 64)⟩,⟨⟨Z1019,(R (R Z4993 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6180,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2650,Z7582,Z2650,Z2650⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6256,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2676,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2676,Z2676⟩⟩,⟨⟨(R Z191 u76 76),Z3632,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1370,(R (R Z5148 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2185,Z6534,Z2185,Z2185⟩,(R u103 Z2833 103)⟩,⟨⟨(R u65 Z441 65),Z3878,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z5431,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R (R Z6822 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3000⟩,⟨⟨Z922,(R (R Z4936 u12 12) u76 76),Z922,Z922⟩,⟨(R (R Z1788 u33 33) u39 39),Z5842,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2528 49),(R Z7382 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3096⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1146 u94 94),(R (R Z5046 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6374,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2747,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2747,Z2747⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1407,(R (R Z5192 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2225,Z6588,Z2225,Z2225⟩,(R u104 Z2880 104)⟩,⟨⟨(R Z536 u12 12),(R (R Z4745 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1567 29),Z5531,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),(R Z6855 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3033⟩,⟨⟨(R Z960 u17 17),(R (R Z4957 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1827,Z6008,Z1827,Z1827⟩,⟨Z2575,Z7515,Z2575,Z2575⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R (R Z5070 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6440,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,Z7752,Z2777,Z2777⟩⟩,⟨⟨Z332,Z3774,Z332,Z332⟩,⟨Z1431,Z5327,Z1431,Z1431⟩,⟨Z2248,Z6664,Z2248,Z2248⟩,Z2958⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4861,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5620,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7036 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3052⟩,⟨⟨Z991,(R (R Z4978 u12 12) u76 76),Z991,Z991⟩,⟨(R u104 Z1855 104),Z6092,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2613 113),(R Z7560 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3242⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨Z1337,(R (R Z5095 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2164,(R (R Z6480 u24 24) u88 88),Z2164,Z2164⟩,(R Z2810 u39 39)⟩,⟨⟨Z380,Z3843,Z380,Z380⟩,⟨(R Z1464 u76 76),Z5353,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2292 u76 76),Z6796,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z2984⟩,⟨⟨(R u80 Z823 80),(R (R (R (R Z4918 u12 12) u14 14) u76 76) u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1750,Z5770,Z1750,Z1750⟩,⟨(R u49 Z2492 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3080⟩,⟨⟨Z1029,(R (R Z4998 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6188 u24 24) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2654,(R Z7604 u64 64),Z2654,Z2654⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨Z1114,(R (R Z5023 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6276,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2680,(R (R Z7657 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R (R Z5156 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R u29 Z1504 29),Z5436,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3009⟩,⟨⟨Z927,(R (R Z4941 u12 12) u76 76),Z927,Z927⟩,⟨(R u103 Z1797 103),Z5956,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z7491,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3100⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1172 u24 24),(R (R Z5052 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z6402 u24 24) u88 88),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2754,(R Z7704 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z296,Z3739,Z296,Z296⟩,⟨Z1411,Z5206,Z1411,Z1411⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,(R u49 Z2895 49)⟩,⟨⟨Z554,(R (R Z4750 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1581 93),Z5598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z6877 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3038⟩,⟨⟨Z969,(R (R Z4962 u12 12) u76 76),Z969,Z969⟩,⟨Z1834,Z6024,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z7522,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R (R Z5074 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,(R Z7767 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z340,Z3797,Z340,Z340⟩,⟨Z1440,Z5337,Z1440,Z1440⟩,⟨Z2263,Z6692,Z2263,Z2263⟩,Z2967⟩,⟨⟨Z742,(R (R (R (R Z4905 u12 12) u14 14) u76 76) u78 78),Z742,Z742⟩,⟨Z1639,Z5668,Z1639,Z1639⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7083 u24 24) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3060⟩,⟨⟨Z998,(R (R Z4982 u12 12) u76 76),Z998,Z998⟩,⟨Z1859,(R (R Z6122 u24 24) u88 88),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3260⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3585,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1347,(R (R Z5103 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2171,(R (R Z6488 u24 24) u88 88),Z2171,Z2171⟩,Z2818⟩,⟨⟨(R u104 Z386 104),Z3850,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u29 Z1476 29),Z5375,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),(R Z6805 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2988⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4922 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1755,Z5776,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z7157 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3084⟩,⟨⟨(R Z1036 u88 88),(R (R Z5002 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1945 u40 40),Z6208,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2663,(R Z7631 u64 64),Z2663,Z2663⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),(R (R Z5036 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2016 103),(R Z6292 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2714 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z3647,Z244,Z244⟩,⟨Z1395,(R (R Z5164 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,Z2867⟩,⟨⟨Z505,(R (R Z4734 u12 12) u76 76),Z505,Z505⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6836,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3018⟩,⟨⟨(R Z931 u81 81),(R (R Z4946 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u103 Z1809 103),Z5976,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),(R Z7500 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,(R (R Z5056 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u104 Z2069 104),Z6412,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2768,(R Z7731 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨Z1415,Z5302,Z1415,Z1415⟩,⟨Z2239,Z6644,Z2239,Z2239⟩,(R u113 Z2933 113)⟩,⟨⟨Z558,(R (R Z4764 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1591 93),Z5610,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R (R Z6972 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3044⟩,⟨⟨Z979,(R (R Z4966 u12 12) u76 76),Z979,Z979⟩,⟨Z1847,Z6036,Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R Z7530 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R (R Z5081 u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z2133 u97 97),(R (R Z6460 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2785,(R Z7790 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z344 103),Z3818,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1446,Z5341,Z1446,Z1446⟩,⟨Z2269,(R Z6708 u64 64),Z2269,Z2269⟩,Z2972⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z5695,Z1712,Z1712⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7095 u24 24) u88 88),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3067⟩,⟨⟨Z1005,(R (R Z4989 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1864,Z6152,Z1864,Z1864⟩,⟨Z2644,(R (R Z7573 u24 24) u88 88),Z2644,Z2644⟩,Z3292⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3613,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1354 u94 94),(R (R Z5117 u14 14) u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2176,Z6500,Z2176,Z2176⟩,Z2822⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3860,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u93 Z1490 93),Z5379,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6809,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2992⟩,⟨⟨Z901,(R (R Z4926 u12 12) u76 76),Z901,Z901⟩,⟨(R Z1759 u97 97),Z5783,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2515 113),(R Z7319 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3088⟩,⟨⟨(R Z1040 u88 88),(R (R Z5007 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1962 104),Z6224,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2668,(R (R Z7637 u24 24) u88 88),Z2668,Z2668⟩,Z3310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30444 ok30444)
