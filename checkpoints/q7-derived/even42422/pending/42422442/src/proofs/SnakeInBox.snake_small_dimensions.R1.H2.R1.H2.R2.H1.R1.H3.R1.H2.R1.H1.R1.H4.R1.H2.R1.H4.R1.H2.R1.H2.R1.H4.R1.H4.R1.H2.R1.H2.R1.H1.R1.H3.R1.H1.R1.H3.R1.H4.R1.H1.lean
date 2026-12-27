import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s41703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (node (lf 31337759285257) (lf 7527046288075924013086) (lf 31337759285257) (lf 31337759285257)) (node (lf 21475295280) (lf 16845553686) (lf 21475295280) (lf 21475295280)) (node (lf 15906676933) (lf 108861718052886) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1071946881670430756) (lf 119310502125705) (lf 119310502125705)) (node (lf 1067481769849749676) (lf 135254426697816) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603750407) (lf 98965710602256) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015240155303) (lf 7896125307828606435400) (lf 105015240155303) (lf 105015240155303)) (node (lf 7718215763) (lf 1071964473856475204) (lf 7718215763) (lf 7718215763)) (lf 16577781943)) (node (node (lf 83418980732527781374738436) (lf 7527172385566955733016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 1130531059214909452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 78074720927756) (lf 5973286937) (lf 5973286937)) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 7969822186296669536392) (lf 100066161770526) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 954875284611965060) (lf 1130533258909286422) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6912794663) (lf 108862657576996) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609028) (lf 6420151563962208682000) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3020251147) (lf 7896107278036934131756) (lf 3020251147) (lf 3020251147)) (node (lf 8560262142083443769480) (lf 972868789379727398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1958065) (lf 8560262117887677497380) (lf 1958065) (lf 1958065))) (node (node (lf 1187857) (lf 6420169582758764707864) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 16845438984) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530437) (lf 1130537660177088582) (lf 119311307530437) (lf 119311307530437)) (lf 16443580601)) (node (node (lf 117110136348821) (lf 94568469331996) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 747682759824424974) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 7305649320498383061004) (lf 1810635) (lf 1810635)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3260777) (lf 11074183301) (lf 11074183301)) (node (lf 103914386137229) (lf 1409068) (lf 103914386137229) (lf 103914386137229)) (node (lf 126457260597382) (lf 13288824902) (lf 126457260597382) (lf 126457260597382)) (node (lf 1621353597059760200) (lf 114361021104176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143965709) (lf 7822122127965194256400) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 7896026214343152943150) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 936845489918836784) (lf 59928820162573) (lf 59928820162573)) (lf 7986896947)) (node (node (lf 114908697059465) (lf 94568200896536) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308936883) (lf 1130531058946473992) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1130537661385048152) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 47830836371463) (lf 7527055294175667142684) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107974297) (lf 1071941932995690510) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510263619740) (lf 108861181181966) (lf 121510263619740) (lf 121510263619740)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 747687708499165220) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 114362497499206) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 7896107282434980642868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1130522266074546232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134706483601589)) (node (node (lf 82814444134824463330082835) (lf 6641611576436974796824) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 1130493675819008012) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 78074452492296) (lf 135804653068487) (lf 135804653068487)) (lf 3326217)) (node (node (lf 118208171532423) (lf 112160655638556) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 882790749048438804) (lf 1466523) (lf 1466523)) (node (lf 133056612319460) (lf 90169885884436) (lf 133056612319460) (lf 133056612319460)) (lf 3506497)))) (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 84122774184073) (lf 6641611579735509680158) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953868503918762827780) (lf 1130494776001740822) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15369543845) (lf 6125057705276382412822) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (node (lf 1324114368627269638) (lf 7379508371979579588652) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912455598217) (lf 1107975678689460260) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648378493627318318) (lf 135255903092846) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 96216999387275) (lf 7822239221555506102288) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 117661435084876) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 1107993270875504708) (lf 14295916691) (lf 14295916691)) (lf 16577896681)) (node (node (lf 117108257235091) (lf 7822338305145354944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796951) (lf 1130534357749841932) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441764505) (lf 90169349013516) (lf 119311441764505) (lf 119311441764505)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 237595) (lf 7822320294045380313118) (lf 237595) (lf 237595)) (node (lf 1630279) (lf 1130537656955863062) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 134151425392676) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 7526956208386795044880) (lf 2885804043) (lf 2885804043)) (node (lf 11745468587) (lf 116559775957036) (lf 11745468587) (lf 11745468587)) (node (lf 1486246156249423882) (lf 1130533259983028262) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 15906709681) (lf 8781623047872106397734) (lf 15906709681) (lf 15906709681))) (node (node (lf 26939175854089) (lf 85772107743256) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524526737) (lf 1130494775062216712) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704738771141) (lf 1044949473161969744) (lf 134704738771141) (lf 134704738771141)) (lf 1777849)) (node (node (lf 7822230220957885309074) (lf 109961632350236) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 1130504671069667342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 8781388846397831544844) (lf 1827019) (lf 1827019)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 990895282651873420) (lf 109962840309806) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453701) (lf 14496784472) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 130853695766576) (lf 15638257865) (lf 15638257865))) (node (node (lf 80999653353768227677749252) (lf 6641539514444890226704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 7896107279136445759534) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886871749) (lf 1044931880975925296) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 114910844559501) (lf 109961363914776) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 1098963530357309448) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1130534363923857512) (lf 65426915254343) (lf 65426915254343)) (lf 3285391)) (node (node (lf 100615582834835) (lf 7379508363183486566428) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040857240) (lf 698140415546802196) (lf 101717040857240) (lf 101717040857240)) (node (lf 2883672) (lf 135249460641806) (lf 2883672) (lf 2883672)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 1315106069726666756) (lf 1638472) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57730333810761) (lf 828752501791981604) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930564993069) (lf 130855172161606) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112711552835717) (lf 7379472327789397770256) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 116560312827956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1130534360702631992) (lf 1712209) (lf 1712209)) (lf 134705544077493)) (node (node (lf 14161207443) (lf 95667712540696) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1130500272888872972) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 107761266884616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 94568603549726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056347) (lf 936833944576983060) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 114359142055956) (lf 7047258181) (lf 7047258181)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 119307280507017) (lf 7822203200455068467230) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747322053) (lf 1130511268676403222) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 7969732112650693017622) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875364007) (lf 7379517379178834346028) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668971721) (lf 1130500274633703462) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960233) (lf 8560118002699601379364) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938911371) (lf 7896107262643771342864) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 698134917183275016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 972886381565771846) (lf 1744981) (lf 1744981)) (lf 2023641)) (node (node (lf 86321931657349) (lf 86871887822876) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 1130538755796418572) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368585) (lf 114358605185036) (lf 14564368585) (lf 14564368585)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1286299) (lf 116558836432926) (lf 1286299) (lf 1286299)) (node (lf 12027736550504451858438) (lf 11141341222) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 7379508373079091216430) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1130537658029604902) (lf 1679437) (lf 1679437)) (node (lf 1908945) (lf 7969930296323065118788) (lf 1908945) (lf 1908945))) (node (node (lf 44531361882121) (lf 6346391613663047041048) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318457409680) (lf 882790748243132424) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 1130534362313244752) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1130512367651176462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 7969930265536739541004) (lf 2056403) (lf 2056403)) (lf 3375405))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 157232243359758) (lf 117659421818926) (lf 157232243359758) (lf 157232243359758)) (node (lf 48933703852103) (lf 15838961772) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908937) (lf 114361557975096) (lf 1908937) (lf 1908937))) (node (node (lf 95117487743115) (lf 7822131135164449013776) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 116559910174766) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1130534360165761072) (lf 114912724033677) (lf 114912724033677)) (lf 7852679253)) (node (node (lf 7674638247921714299016) (lf 117657945423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 29140480991253) (lf 698136016963354636) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1130537662727225452) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 118208171548823) (lf 7527091322972686172188) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 738675560972320788) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 7305649321597894688782) (lf 876647) (lf 876647)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3228023) (lf 13356032135) (lf 13356032135)) (node (lf 125906229502117) (lf 116561923440716) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 891802896575283236) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429720636300764741676) (lf 127557308317776) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046280383705464964) (lf 6715398548333900709904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 112162400469046) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513254010118275088) (lf 1130512371275055172) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 7986896951)) (node (node (lf 29139004465171) (lf 7527082313574408159256) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025301) (lf 1130511268005314572) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 127552476479496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457297)) (node (node (lf 7896026205551422750854) (lf 109961766567966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 1044920335634071572) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 6789140490831622602772) (lf 7315693605) (lf 7315693605)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 119309428007049) (lf 98966650126366) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111478853765) (lf 1130517865746268182) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 91270471270436) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 5756068777307456864272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 126455515504774) (lf 7896026213243641315372) (lf 126455515504774) (lf 126455515504774)) (node (lf 8560262142083443769540) (lf 891803996086911014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958121) (lf 8560172045895129923620) (lf 1958121) (lf 1958121))) (node (node (lf 783705509597364358) (lf 117657408552976) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 698139315229851656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1130533262130511942) (lf 48933972254741) (lf 48933972254741)) (lf 2007273)) (node (node (lf 117108257235077) (lf 7379409283991684235292) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512781245968695318) (lf 10403037198) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 977398781112287384) (lf 130851279847436) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 12349300792) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 130853024677926) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 6715317483540607893520) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 7379517380278345973806) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710789) (lf 882802294390292528) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071986469257216176) (lf 8560262136579375169606) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 79724190736521) (lf 7526983234382605828120) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 936833943771676680) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406036) (lf 1130531064315183192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3129462)) (node (node (lf 47830836387863) (lf 7822194192156302082076) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 1130522263255973902) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 6051207674188580175886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 999886538786652302) (lf 1474612) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933166964745) (lf 16846323828) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 114362363281476) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 100067638165556) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1130511270958104632) (lf 130305886822541) (lf 130305886822541)) (lf 7852433461)) (node (node (lf 1204243) (lf 7527046284777389129752) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 1130485979237498892) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 1130538762775740532) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 100615985488019) (lf 7527172387765978988572) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 792718756500865044) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 9076536752677232869390) (lf 1892581) (lf 1892581)) (lf 3350935))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 40133315338247) (lf 40133315338247)) (node (lf 125356406571173) (lf 117661971955796) (lf 125356406571173) (lf 125356406571173)) (node (lf 119311039013063) (lf 1044925283906158628) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676941) (lf 135253889826896) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 7822203192758487072784) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 117659958689846) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 1130522266879852612) (lf 14027399313) (lf 14027399313)) (lf 13798700558169410289718)) (node (node (lf 46732801155093) (lf 7527091320773662916632) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 1130517865075179532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 7969876220142187741192) (lf 5973401673) (lf 5973401673)) (lf 3326229)) (node (node (lf 48929945346069) (lf 117658348077086) (lf 48929945346069) (lf 48929945346069)) (node (lf 21475295280) (lf 1130534358286712852) (lf 21475295280) (lf 21475295280)) (node (lf 16443580645) (lf 9076536755975767752724) (lf 16443580645) (lf 16443580645)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 48929945329673) (lf 94568603549726) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 738675561106538518) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 114359276273686) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239724199943) (lf 7822203208151649861676) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147913) (lf 1130534359360454692) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 130857453863016) (lf 1957999) (lf 1957999))) (node (node (lf 9961376916589078724614) (lf 7822230214356251344912) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524477583) (lf 116561655005256) (lf 97318524477583) (lf 97318524477583)) (node (lf 12470512451469814947858) (lf 1130534361507938372) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577650871)) (node (node (lf 83418980840614172431630340) (lf 109961363914776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 1062934733606715404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691760790363645214744) (lf 6051171644292049518604) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850667656) (lf 7822239229252087496734) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1026932878649892996) (lf 1071941933532561430) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040927463) (lf 114360215797796) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 6641512492847125954576) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 112161729380396) (lf 7181017131) (lf 7181017131)) (node (lf 8560262142083443753096) (lf 1130522264866586662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040730801) (lf 9076770951952484466724) (lf 16040730801) (lf 16040730801))) (node (node (lf 9346855575561) (lf 6715317487938654404632) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719377) (lf 738675560167014408) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319301) (lf 1130538759688732742) (lf 134704470319301) (lf 134704470319301)) (lf 16443449529)) (node (node (lf 117110136283269) (lf 95667980976156) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 1130494775464869902) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 7674584201973245181964) (lf 2056413) (lf 2056413)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 846763051944411276) (lf 116559775957036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575462789254) (lf 16845946950) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 197919140266056) (lf 118759067680816) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 42334217707533) (lf 86871082516496) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 7527172397661583638574) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 1130517867491098672) (lf 59928551661581) (lf 59928551661581)) (lf 13651122103080490516530)) (node (node (lf 114910844559503) (lf 95667712540696) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282388627) (lf 1130533257969762312) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 1130538760896692312) (lf 48934106587207) (lf 48934106587207)) (lf 3219847)) (node (node (lf 47832447049751) (lf 95667980976156) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 1130534357884059662) (lf 12416639157) (lf 12416639157)) (node (lf 14967038111) (lf 114358739402766) (lf 14967038111) (lf 14967038111)) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 29140078338053) (lf 1490998) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745221) (lf 1130494776941264932) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 118760544075846) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 117657408552976) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 112162266251316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 1130531062167699512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443547861)) (node (node (lf 10134659219) (lf 6715398552731947221016) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 747682759690207244) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 7969633025762309292040) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 1130511268542185492) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 96766955749396) (lf 1876069) (lf 1876069)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 101715094462613) (lf 6715398556030482104350) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953940561512800755716) (lf 792718756635082774) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041038983332) (lf 6789140491931134230550) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 1324114369164140550) (lf 7527082324569524437036) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128107668906181) (lf 1130538757407031332) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 135256305746036) (lf 16040943791) (lf 16040943791))) (node (node (lf 87420906365063) (lf 7527172381168909221904) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 7896161338824648720460) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 1130538759554515012) (lf 16309215443) (lf 16309215443)) (lf 16577896665)) (node (node (lf 99516339626131) (lf 7896125281440327368728) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508531) (lf 1098963530625744908) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564384969) (lf 96766418878476) (lf 14564384969) (lf 14564384969)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 253979) (lf 112160789856286) (lf 253979) (lf 253979)) (node (lf 1468229559387750471) (lf 1130538756467507222) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16577847527) (lf 135250937036836) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 83572547584016) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1071947981182058534) (lf 15772262603) (lf 15772262603)) (node (lf 1941713) (lf 7969930285327948841008) (lf 1941713) (lf 1941713))) (node (node (lf 44531361898505) (lf 7822122132363240767512) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702701) (lf 1130500272620437512) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 1130531063778312272) (lf 119311307415701) (lf 119311307415701)) (lf 15638143161)) (node (node (lf 7822230218758660702340) (lf 112160655638556) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 882790748645785614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 7969786150348663422988) (lf 2056415) (lf 2056415)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 8117414155484147122316) (lf 112161863598126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964805) (lf 16846094424) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 134152230699056) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000833945388945089052676) (lf 6715326490739862650896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 112161863598126) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 1130531061630828592) (lf 112713566560397) (lf 112713566560397)) (lf 16577880275)) (node (node (lf 114910844559497) (lf 112160387203096) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638579237) (lf 1130537656016338952) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1130537662458789992) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (node (lf 172626681348122) (lf 1130485979774369812) (lf 172626681348122) (lf 172626681348122)) (node (lf 2883664) (lf 6125057700878335901710) (lf 2883664) (lf 2883664)) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 1315106070263537668) (lf 116561655005256) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48933703852041) (lf 1130504672546062372) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 134153707094086) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552966797) (lf 7527046280379342618640) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1130537659237564472) (lf 5436448841) (lf 5436448841)) (lf 1103514964915290292)) (node (node (lf 7748434236364146507923) (lf 7822203197156533583896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 828747552983023628) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 108860778528776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 7896026205551489900690) (lf 95668115193886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9224227824150015983770) (lf 1130517865612050452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 118757188632596) (lf 7047258149) (lf 7047258149)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 101715094446217) (lf 7895990176750040891422) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840344261) (lf 891797948437413910) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 8560027923010472411158) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3441023) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005338427527) (lf 7527091331768779194412) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013001) (lf 1130504672680280102) (lf 119311039013001) (lf 119311039013001)) (node (lf 1958125) (lf 9076626836764408348708) (lf 1958125) (lf 1958125))) (node (node (lf 96217938911367) (lf 112159850332176) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 1130480481410842632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 1130522267014070342) (lf 48933972369477) (lf 48933972369477)) (lf 2023609)) (node (node (lf 99516339658901) (lf 6346391615862070296604) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 698139315632504846) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307448473) (lf 118756651761676) (lf 119311307448473) (lf 119311307448473)) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 1302683) (lf 117658348077086) (lf 1302683) (lf 1302683)) (node (lf 1468229559387742214) (lf 16845684774) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 6346382602065745772560) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7527082325669036064814) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1107976778201088038) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908913) (lf 8560262135479863541828) (lf 1908913) (lf 1908913))) (node (node (lf 44533509398541) (lf 6420178589958019465240) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1130537660848177232) (lf 134704470204565) (lf 134704470204565)) (lf 25502318700)) (node (node (lf 17044108140563) (lf 6420241642551826022428) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 936833944174329870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 8707836057283482812428) (lf 1728667) (lf 1728667)) (lf 3391789))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 105014031999119) (lf 100067638165556) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874311) (lf 16846258284) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 118759604551736) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787531) (lf 94567664025616) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511141) (lf 117659421818926) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1130537658700693552) (lf 130306155323533) (lf 130306155323533)) (lf 7852679221)) (node (node (lf 936845489248256140) (lf 6420241640352802766872) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64324987412501) (lf 698139315498287116) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 1130537662861443182) (lf 119311441748167) (lf 119311441748167)) (lf 3416479)) (node (node (lf 100615582834823) (lf 100066027552796) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 1130493676355878932) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 7969732108252646506510) (lf 942183) (lf 942183)) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692565637) (lf 117661435084876) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125765) (lf 1130512369127571492) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726093) (lf 129756331606096) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 7379481334988652527632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026184060967) (lf 7822338321638029361206) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432137) (lf 936856485035114564) (lf 14027432137) (lf 14027432137)) (lf 7986798679)) (node (node (lf 46731190509587) (lf 98966247473176) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915996881045) (lf 891797947766325260) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 135249057988616) (lf 1777753) (lf 1777753)) (lf 3490067)) (node (node (lf 1253401) (lf 112160789856286) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 1130531059751780372) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 7231862348601457147924) (lf 7852564549) (lf 7852564549)) (lf 3162439)))) (node (node (node (node (lf 80273610948740) (lf 3293529) (lf 80273610948740) (lf 80273610948740)) (node (lf 828746454143238280) (lf 7822230222052832739358) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377247941) (lf 1130522263792844822) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 96768029491236) (lf 7449927719) (lf 7449927719))) (node (node (lf 900799099506311300) (lf 5829855753602429288464) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 126456052375686) (lf 7527172396562072010796) (lf 126456052375686) (lf 126456052375686)) (node (lf 7969930299079227113608) (lf 1130512369261789222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927441) (lf 9076680879959936892964) (lf 16040927441) (lf 16040927441))) (node (node (lf 783713206245908618) (lf 5829873772398985314328) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959233624260750) (lf 1130484879457419272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 1071965573368102982) (lf 64327403610133) (lf 64327403610133)) (lf 2007257)) (node (node (lf 117110136316053) (lf 7526983236581629083676) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 16845488142) (lf 101717107957927) (lf 101717107957927)) (node (lf 190221015138330) (lf 135249326424076) (lf 190221015138330) (lf 190221015138330)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 156132597514260) (lf 100067101294636) (lf 156132597514260) (lf 156132597514260)) (node (lf 127008023044231) (lf 16845832248) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621353597059760200) (lf 135251071254566) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957888523) (lf 7379400270195359711248) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964965) (lf 7527091332868290822190) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 1130511270421233712) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 8560262142076933308496) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316511015053) (lf 86871619387416) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920813158069854226) (lf 1130517864806744072) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9002984002601856041108) (lf 1130533263338471512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3129454)) (node (node (lf 47832447000599) (lf 7895981168451274506268) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 1044920335231418382) (lf 3825655833) (lf 3825655833)) (node (lf 14832804045) (lf 90169483231246) (lf 14832804045) (lf 14832804045)) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3309935) (lf 4764917767) (lf 4764917767)) (node (lf 999903581552459926) (lf 116560312827956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259986953) (lf 16509747227) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 118760409858116) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743109) (lf 109960827043856) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 7527172400960118521908) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 891813891691561016) (lf 130306960629901) (lf 130306960629901)) (lf 13724904574675183108148)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 10403020812) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 76974940848136) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 118208171532435) (lf 109961632350236) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 1130500273425743892) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 7969786151448175050766) (lf 1990885) (lf 1990885)) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 125355869642884) (lf 6715398563727063498796) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 1130531060825522212) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 127557845188696) (lf 15906676909) (lf 15906676909))) (node (node (lf 17043571204107) (lf 6715425569931664982032) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142049619144025096206) (lf 7896161326730020814902) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 114912656949392) (lf 1044942876092203076) (lf 114912656949392) (lf 114912656949392)) (lf 16577880279)) (node (node (lf 29139004465157) (lf 100065759117336) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 972862741059141644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 7969885227341442498568) (lf 5973401625) (lf 5973401625)) (lf 3162391)) (node (node (lf 31337759301641) (lf 6420241643651337650206) (lf 31337759301641) (lf 31337759301641)) (node (lf 21475295280) (lf 1130537656821645332) (lf 21475295280) (lf 21475295280)) (node (lf 15638241477) (lf 90170020102166) (lf 15638241477) (lf 15638241477)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 48932092846101) (lf 7822194193255813709854) (lf 48932092846101) (lf 48932092846101)) (node (lf 46734412161093) (lf 1130493676490096662) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 127553416003606) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143287027277830) (lf 3441021) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 7895990184446622285868) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013061) (lf 1098968479434702884) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960495) (lf 135255500439656) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961448974183116652550) (lf 7527091316375616405520) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 117661166649416) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 1098986071620747332) (lf 14430150867) (lf 14430150867)) (lf 1112522164304265398)) (node (node (lf 86321931657363) (lf 7822320290746845429784) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 1130533258238197772) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 7969633027961332547596) (lf 119311441764553) (lf 119311441764553)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 972878684850651272) (lf 7527172388865490616350) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1026937276696404100) (lf 1130534358420930582) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577798375) (lf 118758262374436) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 6715299469142098378768) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 7822338316140471222316) (lf 7181033515) (lf 7181033515)) (node (lf 7181279307) (lf 1044926383417786406) (lf 7181279307) (lf 7181279307)) (node (lf 1941737) (lf 9076843009546522525732) (lf 1941737) (lf 1941737))) (node (node (lf 26939175854093) (lf 7379400274593406222360) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 1130493675550572552) (lf 3288702993) (lf 3288702993)) (node (lf 117112149942421) (lf 972891879123910736) (lf 117112149942421) (lf 117112149942421)) (lf 1908953)) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 792718756098211854) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 7969732107153134878732) (lf 1810587) (lf 1810587)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 990878240020267148) (lf 98967723868206) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200121478) (lf 13959913552) (lf 126458200121478) (lf 126458200121478)) (node (lf 197919140249672) (lf 127555160834096) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 24740957888517) (lf 6346391609265000529936) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403915789) (lf 109962840309806) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 972874286937866288) (lf 114912724082885) (lf 114912724082885)) (lf 16577896691)) (node (node (lf 97316510998665) (lf 98966247473176) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308953267) (lf 1071941932593037320) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254355) (lf 1130533264412213352) (lf 65426915254355) (lf 65426915254355)) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 7822203199355556839452) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 1107970730014720014) (lf 12416639129) (lf 12416639129)) (node (lf 23623041104) (lf 118756785979406) (lf 23623041104) (lf 23623041104)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 1315079681447600132) (lf 117659958689846) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 48933166948361) (lf 792723704772952100) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 127556637229126) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 6641602564839673528336) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 7822338320538517733428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1130533261190987832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829)) (node (node (lf 12013707411) (lf 7379481339386699038744) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1130494775330652172) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 82472499068936) (lf 135804116066455) (lf 135804116066455)) (lf 3195149)) (node (node (lf 118209782145159) (lf 117658213859356) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 891797948303196180) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (lf 3547567)))) (node (node (node (node (lf 1161938600137375748) (lf 3244369) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 119307280507029) (lf 7527055295275178770462) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940565910847266820) (lf 1130500273559961622) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 7231862349700968775702) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 10847144912193109417990) (lf 98967589650476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502109321) (lf 792724797103849499) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 7231952429390097743908) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387271) (lf 109960827043856) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 117661971955796) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 936857584546742342) (lf 14430134419) (lf 14430134419)) (lf 16577896633)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 1130537656284774412) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441666201) (lf 101164465455116) (lf 119311441666201) (lf 119311441666201)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 221203) (lf 7822338308443889827870) (lf 221203) (lf 221203)) (node (lf 1468220762355195910) (lf 11007123492) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040911047) (lf 96768163708966) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 7822104113566684741648) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 7896161321232462676012) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130534359494672422) (lf 13758980235) (lf 13758980235)) (node (lf 1941681) (lf 7969930289725995352120) (lf 1941681) (lf 1941681))) (node (node (lf 44533509398543) (lf 7895909108658213191704) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702673) (lf 828747552714588168) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771093) (lf 1130533262801600592) (lf 134704738771093) (lf 134704738771093)) (lf 1108019664322756792)) (node (node (lf 7822230220957683957892) (lf 1277980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 1130511268139532302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 7231952416195958210572) (lf 1826971) (lf 1826971)) (lf 3162411))) (node (node (node (lf 1543577607) (lf 3260781) (lf 1543577607) (lf 1543577607)) (node (lf 1302559) (lf 1425454) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 15570526312) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908965) (lf 135251742343216) (lf 1908965) (lf 1908965))) (node (node (lf 81000834017446539126980612) (lf 7526983229984559317008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 7822338317239982850094) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1130533260654116912) (lf 121510062301381) (lf 121510062301381)) (lf 9224480056519836713138)) (node (node (lf 792713258540826760) (lf 1245208) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638579221) (lf 1107970729612066824) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 1130538761970434152) (lf 65426915254295) (lf 65426915254295)) (lf 3318163)) (node (node (lf 87421443301511) (lf 7822230220953321111580) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 10403086356) (lf 1564861) (lf 1564861)) (node (lf 23623041104) (lf 6789140487533087719438) (lf 23623041104) (lf 23623041104)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3162487) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927599370608644) (lf 117661166649416) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729796874249) (lf 882795697320525860) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 135253218738246) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 94567664025616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189349391) (lf 7527172402059630149686) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436448785) (lf 1130538758749208632) (lf 5436448785) (lf 5436448785)) (lf 2023543)) (node (node (lf 1220629) (lf 7895990173451506008088) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1130504670935449612) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 114358336749576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 7896026202252887867526) (lf 98966650126366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 972862741596012564) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 119307280490633) (lf 7379508364282998194206) (lf 119307280490633) (lf 119307280490633)) (node (lf 112713432342661) (lf 1130512368188047382) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9076536757075279380502) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 100067236438150) (lf 100067101294636) (lf 100067236438150) (lf 100067236438150)) (node (lf 128107132035209) (lf 882796796832153638) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960209) (lf 7305793448880598712356) (lf 16040960209) (lf 16040960209))) (node (node (lf 6420178585566483398790) (lf 7822338300747308433424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 698136016694919176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327403610195) (lf 1044943975603830854) (lf 64327403610195) (lf 64327403610195)) (lf 16577798361)) (node (node (lf 117108525703317) (lf 6420178592157042720796) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 698140415144149006) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 127552744914956) (lf 14564368537) (lf 14564368537)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 1269907) (lf 7896161313535881281566) (lf 1269907) (lf 1269907)) (node (lf 127008023060679) (lf 11812429872) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 6420169578360718196752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 98967723868206) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 1130538757541249062) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638077617) (lf 8707836088069808390212) (lf 15638077617) (lf 15638077617))) (node (node (lf 44533509398537) (lf 6715326495137909162008) (lf 44533509398537) (lf 44533509398537)) (node (lf 3691421747) (lf 891797947497889800) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1130538760359821392) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3113076)) (node (node (lf 30238247673875) (lf 6715389547731715719196) (lf 30238247673875) (lf 30238247673875)) (node (lf 1515577) (lf 1130517865209397262) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 6051198666989325418510) (lf 2056395) (lf 2056395)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 122606218043535) (lf 109963242962996) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535120453641) (lf 15973179502) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 135252279214136) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 95667175669776) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390243469) (lf 7896161322331974303790) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 1130538758212337712) (lf 130306960629957) (lf 130306960629957)) (lf 7852564565)) (node (node (lf 936845489248256136) (lf 6715389545532692463640) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638464533) (lf 1130484879725854732) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1108016360619688046) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 118207768879239) (lf 7822239228152575868956) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 747682760227078164) (lf 2056381) (lf 2056381)) (node (lf 942187) (lf 8560027918612425900046) (lf 942187) (lf 942187)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3277175) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 1736788) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 972867689868099620) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726061) (lf 130855843250256) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 7527055287578597376016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 7896125297933001785398) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724066449) (lf 1130517868833275972) (lf 114912724066449) (lf 114912724066449)) (lf 7986798647)) (node (node (lf 29139004497941) (lf 7822230218754297856024) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 1130512367516958732) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401685) (lf 7969786148149640167432) (lf 5973401685) (lf 5973401685)) (lf 3195157)) (node (node (lf 13745439023113) (lf 1294366) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 1130533258775068692) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 7969732111551181389844) (lf 7852564517) (lf 7852564517)) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 972861642219094152) (lf 7379517371482252951582) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 1044920335768289302) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 101166076067876) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803497552822404) (lf 83572547584016) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560226109437932765320) (lf 936839992360697894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927409) (lf 7969885242734605287460) (lf 16040927409) (lf 16040927409))) (node (node (lf 783713206245908614) (lf 85772107743256) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1450033) (lf 1130485978969063432) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 1130534361642156102) (lf 64327135043605) (lf 64327135043605)) (lf 2007225)) (node (node (lf 99516339626117) (lf 86871887822876) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 738675560569667598) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 6125057699778824273932) (lf 1827037) (lf 1827037)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 156132597514252) (lf 109962706092076) (lf 156132597514252) (lf 156132597514252)) (node (lf 126458200129735) (lf 13154607172) (lf 126458200129735) (lf 126458200129735)) (node (lf 197919140266084) (lf 107763951239216) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 42333143932939) (lf 7526974222785304559632) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 100067235512366) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 891809493645049904) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 8707836094666878156880) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059469) (lf 7822131139562495524888) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405043) (lf 1130522262853320712) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1071975468972752984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 30238650327059) (lf 6715398554930970476572) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639449) (lf 1130531059349127182) (lf 3825639449) (lf 3825639449)) (node (lf 14832803997) (lf 91268994875406) (lf 14832803997) (lf 14832803997)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 999903581552459918) (lf 117659824472116) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933703852101) (lf 16510050422) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 127556503011396) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 112159850332176) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 109963242962996) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1130512370469748792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662549)) (node (node (lf 3422724115) (lf 7822194189957278826520) (lf 3422724115) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 16845471756) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804116164807) (lf 7969624018563054534664) (lf 135804116164807) (lf 135804116164807)) (lf 3227913)) (node (node (lf 118209782145171) (lf 7822320292945868685340) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 828747553519894548) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 7969930266636251168782) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125356406513796) (lf 7379481350381815316524) (lf 125356406513796) (lf 125356406513796)) (node (lf 114912455614601) (lf 1062939682415673380) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906480301) (lf 129756868477016) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603766799) (lf 7379508356586416799760) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328842871013457934) (lf 112163608428616) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728595) (lf 1130531062973005892) (lf 1728595) (lf 1728595)) (lf 16577880247)) (node (node (lf 46731190509573) (lf 7822239225953552613400) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 1130522263121756172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 7969930263337716285448) (lf 5973385289) (lf 5973385289)) (lf 3211543)) (node (node (lf 48929945346057) (lf 6641602572536254922782) (lf 48929945346057) (lf 48929945346057)) (node (lf 2621496) (lf 1130538756333289492) (lf 2621496) (lf 2621496)) (node (lf 15638241445) (lf 91269531746326) (lf 15638241445) (lf 15638241445)) (lf 3342663))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 90119) (lf 90119)) (node (lf 48932092846089) (lf 7895981169550786134046) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953940565911115726917) (lf 747682760361295894) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443547813) (lf 135249997512726) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205143287027277828) (lf 3473789) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1324087980348203014) (lf 6715425585324827770924) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 128107132035269) (lf 1130537657895387172) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927727) (lf 135255768875116) (lf 7449927727) (lf 7449927727))) (node (node (lf 87420906365067) (lf 100065222246416) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 116561923440716) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309199059) (lf 1130537660042870852) (lf 16309199059) (lf 16309199059)) (lf 2023669)) (node (node (lf 99516071190675) (lf 112160387203096) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 1071941932861472780) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 81373255860236) (lf 14564384981) (lf 14564384981)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 1269787) (lf 109961766567966) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839556) (lf 1098963531296833558) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257863) (lf 127554355527716) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 7379382255796850196496) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783114616842) (lf 7896125292435443646508) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5167996939) (lf 1130531060959739942) (lf 5167996939) (lf 5167996939)) (node (lf 15906709713) (lf 7969930279830390702118) (lf 15906709713) (lf 15906709713))) (node (node (lf 44531361898509) (lf 7526974227183351070744) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369121227842879504) (lf 747682759421771784) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237829) (lf 1130522267685158992) (lf 121510599237829) (lf 121510599237829)) (lf 1908921)) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 1130500273023090702) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 8560027917512914272268) (lf 1827027) (lf 1827027)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 990895282651873428) (lf 100067235512366) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1646665) (lf 16846028880) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 129754184122416) (lf 1908967) (lf 1908967))) (node (node (lf 42334217805837) (lf 6420178585559972954128) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 7822320302841473335342) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 1130522265537675312) (lf 114912724082829) (lf 114912724082829)) (lf 16443662547)) (node (node (lf 114908697043081) (lf 100065759117336) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 1130534357481406472) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587159) (lf 1071984265065775208) (lf 48934106587159) (lf 48934106587159)) (lf 3260675)) (node (node (lf 87421443301523) (lf 7895990175650529263644) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 1130538755930636302) (lf 12416622745) (lf 12416622745)) (node (lf 23623041104) (lf 130851414065166) (lf 23623041104) (lf 23623041104)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3228021) (lf 10134610055) (lf 10134610055)) (node (lf 1315106070263595045) (lf 112163608428616) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 57729259970569) (lf 1130500274499485732) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 129755660517446) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 6715389541134645952528) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 7896125296833490157620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1071957876786708536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443416757)) (node (node (lf 12013723795) (lf 7527055291976643887128) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 792718755963994124) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 96766150443016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 7896161312436369653788) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 1130512368053829652) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 108861583835156) (lf 7852597349) (lf 7852597349)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1106053) (lf 1106053)) (node (lf 101715094462601) (lf 95668115193886) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940565911115702276) (lf 882790749182656534) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449944167) (lf 7305649325995941199894) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059360903) (lf 7822230229749414133804) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 792724804284579878) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877742) (lf 7969822192339821985828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938927759) (lf 7822320286348798918672) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 137999849668635) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1130517868967493702) (lf 16309182611) (lf 16309182611)) (lf 2023657)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 1107970729880502284) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384921) (lf 108861046964236) (lf 14564384921) (lf 14564384921)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 221195) (lf 7896125284738862252062) (lf 221195) (lf 221195)) (node (lf 1468229558448218118) (lf 16845668388) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040911015) (lf 107763280150566) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 7895891089861657165840) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 6715425586424339398702) (lf 11745452171) (lf 11745452171)) (node (lf 128656552321162) (lf 1098969578946330662) (lf 128656552321162) (lf 128656552321162)) (node (lf 15906513073) (lf 7969885260326791331908) (lf 15906513073) (lf 15906513073))) (node (node (lf 26939175837705) (lf 86871619387416) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686289) (lf 1130504670667014152) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 1071971070926241872) (lf 134705007206597) (lf 134705007206597)) (lf 2056435)) (node (node (lf 7822230220957885309060) (lf 116558702215196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 891797947900542990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 7969876222341210996748) (lf 1728715) (lf 1728715)) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 157232243359766) (lf 116559910174766) (lf 157232243359766) (lf 157232243359766)) (node (lf 40136939708425) (lf 16846225512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 108863999754296) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321394720907) (lf 86871082516496) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119232770189) (lf 7896125293534955274286) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1071953478740197424) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 936828446616682632) (lf 116558433779736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864371) (lf 1130538755527983112) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 1130534364192292972) (lf 65426781003799) (lf 65426781003799)) (lf 3326211)) (node (node (lf 100615985504407) (lf 7896017197248293535772) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 16845537300) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 7231862345302922264590) (lf 843877) (lf 843877)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 3211639) (lf 13355901063) (lf 13355901063)) (node (lf 99517413499013) (lf 1671244) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1130511269615927332) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 118761215164496) (lf 7315497005) (lf 7315497005))) (node (node (lf 7526974222789667537028) (lf 7822194185559232315408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026184060971) (lf 109963377180726) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436416017) (lf 891820488761327684) (lf 5436416017) (lf 5436416017)) (lf 7986896983)) (node (node (lf 15944596496403) (lf 7379508360984463310872) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025317) (lf 882790748511567884) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 118756383326216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223)) (node (node (lf 7896026205551489900678) (lf 100066161770526) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 1130522263658627092) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 135249863294996) (lf 7315693637) (lf 7315693637)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 119309428007061) (lf 7527082316872943042590) (lf 119309428007061) (lf 119309428007061)) (node (lf 125908377215173) (lf 936833944711200790) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986864231) (lf 7969930271034297679894) (lf 7986864231) (lf 7986864231))) (node (node (lf 684626317392527492) (lf 3539327) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 126456052433063) (lf 7822239236948668891180) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107668906121) (lf 1130511269750145062) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960177) (lf 7969876235535350530084) (lf 16040960177) (lf 16040960177))) (node (node (lf 711647915559436422) (lf 116557896908816) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715651726) (lf 1130481580922486792) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 1130531063107223622) (lf 64327403610181) (lf 64327403610181)) (lf 16577667257)) (node (node (lf 99516071190661) (lf 6641539521041959993372) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512781245968695334) (lf 1130485979371716622) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14564270233) (lf 129751768203276) (lf 14564270233) (lf 14564270233)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 1269899) (lf 95669054717996) (lf 1269899) (lf 1269899)) (node (lf 118210990497927) (lf 16845766704) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 129753513033766) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 6641530507245635469328) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 7822230230848925761582) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1130504673351368752) (lf 44535388921869) (lf 44535388921869)) (node (lf 1712305) (lf 7969930297422576746566) (lf 1712305) (lf 1712305))) (node (node (lf 10035244958226898321416) (lf 7379409281792660979736) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3557187603) (lf 1130512367248523272) (lf 3557187603) (lf 3557187603)) (node (lf 8117540287063797563540) (lf 1044953871208480856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3113068)) (node (node (lf 30238650343447) (lf 94568469331996) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 972862741193359374) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 82472901722126) (lf 1663131) (lf 1663131)) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3260783) (lf 4764852231) (lf 4764852231)) (node (lf 855771350710796430) (lf 112162266251316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333745223) (lf 16846274670) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742795) (lf 108864805060676) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093899) (lf 98965710602256) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577765) (lf 7527091336166825705524) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 882806692436803640) (lf 121509793800333) (lf 121509793800333)) (lf 7852564533)) (node (node (lf 936845489248239752) (lf 7379472332187444281368) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864357) (lf 698140415009931276) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 1130538762373087342) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 118209782161559) (lf 7896026204447548293148) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 1130494775867523092) (lf 1564851) (lf 1564851)) (node (lf 1594336947366314084) (lf 9002749776382260445198) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3522875))) (node (node (node (lf 13745036271623) (lf 3342711) (lf 13745036271623) (lf 13745036271623)) (node (lf 98967590576260) (lf 1753174) (lf 98967590576260) (lf 98967590576260)) (node (lf 110514274869385) (lf 1130522264732368932) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 134154378182736) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980976582788) (lf 95667175669776) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 116560447045686) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432081) (lf 972885282054144068) (lf 14027432081) (lf 14027432081)) (lf 7986667575)) (node (node (lf 46731190542357) (lf 7379517368183718068248) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 936833944040112140) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 8560081958509419560968) (lf 48934106603545) (lf 48934106603545)) (lf 3277077)) (node (node (lf 31337759301653) (lf 116558836432926) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226783) (lf 1071941933398343700) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 8560027921910960783380) (lf 6778560549) (lf 6778560549)) (lf 3227975)))) (node (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 972878684850667668) (lf 7527091324072197799966) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1026937276964864197) (lf 1130531059885998102) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986798631) (lf 107763145932836) (lf 7986798631) (lf 7986798631))) (node (node (lf 900803498022609030) (lf 6346364587667236257808) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154485291) (lf 7822320301741961707564) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 1130517866820010022) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1958097) (lf 8560181053094384680996) (lf 1958097) (lf 1958097))) (node (node (lf 783713206178758790) (lf 6346382606463792283672) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719405) (lf 10402988040) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 1098987171132375110) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16443580633)) (node (node (lf 117108525670533) (lf 7822131141761518780444) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1130493675953225742) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 7231862344203410636812) (lf 1810643) (lf 1810643)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 1279038238836817932) (lf 112161729380396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117661167575174) (lf 16845930564) (lf 117661167575174) (lf 117661167575174)) (node (lf 1621353597059760200) (lf 108863462883376) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 7822239238048180518958) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130512369932877872) (lf 44535388872717) (lf 44535388872717)) (lf 7986896979)) (node (node (lf 97316511015049) (lf 7895918115857467949080) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170899) (lf 1044920334828765192) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 1130534362850115672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 47830836371475) (lf 7379481341585722294300) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405154423445291032) (lf 1130533258372415502) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832738461) (lf 96766553096206) (lf 14832738461) (lf 14832738461)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 109963377180726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 16846340214) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 135253084520516) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 1179664) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 7822320306140008218676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 1130517868027969592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662517)) (node (node (lf 3422740499) (lf 7895981166252251250712) (lf 3422740499) (lf 3422740499)) (node (lf 11363716797751741530132) (lf 738675560435449868) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 9076428662987640897544) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 100615985488007) (lf 7896107269240841109532) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 1130504671472320532) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 6051207677487115059220) (lf 1990887) (lf 1990887)) (lf 3473729))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1026919682631049348) (lf 7527055302971760164908) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107668906183) (lf 1130533259848810532) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307497500845) (lf 130856380121176) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750411) (lf 7527082309176361648144) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510375) (lf 7822338331533634011208) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 1130533261996294212) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 46732801187861) (lf 7896026202248525037592) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1044920335097200652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385241) (lf 8560262102494514708488) (lf 5973385241) (lf 5973385241)) (lf 3277079)) (node (node (lf 48932092846103) (lf 6715389548831227346974) (lf 48932092846103) (lf 48932092846103)) (node (lf 2621488) (lf 10403102742) (lf 2621488) (lf 2621488)) (node (lf 16443613413) (lf 96767089967126) (lf 16443613413) (lf 16443613413)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p41703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ac39c8ecd049d3c960388f249fd707442e1856a9fd306542de85389fcf155c21e41ef8066025c00a80f083d707bc00b81ea9fcb00f413b4fe382c606927f0c01901ae3ba27efc0c31c7a19bc1658887910e1ed642f87b49fbb184c3204fdb8c1209fa7ecc5250b713f5e05680ec9fab0fd41fb829c9fa70fcc1d44fd182c607a27e7c7d910893f363208fcb907621ec3f9842e9f9300a416282689f8f02b408c4fc5815a04527e1c0ad01e13f060c68fc08fcb18cc14e47d787961f943eb43998732224c3e3c8790f8d3f062de8ec2849308c41244fbf815a03ba7dec237046203ba7ddc5070d99219643e88649f7302b408b4fb78556006a7c9c0511f253ed61c7828a9f6718842174fb180ba10c2434c85910d13ebe19e83ea9f5b0f4c1f282de9f57010c0d34fa98c5e17827d3c28b1f4b3b7c3ac4fa38c5e018c14c4d5f826604d46af4fa181021e5e3cb8f9f90fa1d6a7cec83f0f7f21cc3df4f9b8c7e3e661448f979dbe20ea7cac87b0f753e4e2178f9181023e3e3f9887b0eb13e362368453166d3e2e675835517f5204643c88109f1312347c3c03908491b2e2f0872f0d9616e2440c00d0f2a21ec39e475391021d4c7c2c8290b913e0e3ca8f8190f61fca7bfc38f14bd3df603080988d8f1cbc3634f7b8bd2117c2054f798ece1e62363c6c70b713dde1aa85eb005a09aa7bac5e908c619027b9c3bf0f4221ec3e44f29855202c408a4ee59dca04cc0928dc29dcb36040968d909c97058c0d340f783a2170c12f40f381e6004407b4e4987ea3b9271ace350b91391e2dd841109bd38fe11581b7049d38f633787369c73172c71ac3ff04b720ac41687e0847708cc12d41af8452172428d823a835306a400981ae9c5f00dc716c60701430dbc13e409f8142003c04f4dff808610826fec019002e170c08b47438eb61d0600687430e81371e32f84ae898f02bc26380f0860f01bc1834dbd8b9636de39d8bff911a209a183c5651e6504762fd841e80f3183c3214077809a013c028804b024201dc09780791b82380471f8e3100920c0c08e8294830317ac134411d823a073c4a64079825e0484026804f0096012403c8bff1b6e37f46ff83030c6a04742228f2f0b860fd412d4079825e04c4090804f009601240c080791c82370c71983071c7901e60c0812f00f20484027804b009238b41838dbd1c7218b471a844108e238ba6dec0491c7a1a8c6e343079c8e36f41838e389c8f0c141818dc69c5b36fc7168e49061e38f20c0c12f0262013c0258049030239046e18e330606391631a82989c7b3cbc31a811d03c611120c0c6b703011e7e1cf829a830304bc03b8079009e012471686351ea63d5422284411c8a390c2a084710c1e38f43cf8f291e96060470d84c30a2e378c7238e4b0082180c7b8c37704f914be291852f0b713dbe31482989e9700047a54f6d868a0faa7b5c5bb09c53da6373872c9ecf0cf41d54f65808606aa788cf570f95206643d883a8e931d2440c85829c6f058c0f647cd90b21f3271ac0491ea638d478884450c6238da788c0491ea638d42b28e379c763c4426186af1c6d3d8e022801a9ec314142dc4f499e92160a7afc5110b053c4e23a8f5090d73d74320400980120004789477590fa1dd2428c87b10a11d363a6886a97832f0c5e085b89ebb3d5c41e4f5b8c1201142114f59904a1fba0c0c519001200040c04f1383063c4c2c14f5790fa1e5a7aac55908f210fa7a9c47b1ea3189c2204f4f8ab211e42214f4d80820ddc0d5479f8c1e17a40008f290c82030c42282690ea31d443cf47798ea21de2180c01b016b08dc05a42ff86020bfc1f54f4b8bd2190478bcf0b081906062c18f17102a21f4060877503013d264208f4790b220627a2c62d1e7318d418947939e122e923abc7930b961d5c417478b9e721e2a7a1c683062d3c463088f109e8318d42204f3f8c660a6a79ec16303cd3cee1f882469e73223c4134f37833e063400d41998312066400d42478b7a091a79ac5bb0a6d3cce31884449e6318d42224f2f8c6a0a72796c5050a793cae3f5876790e61d9a794c60f1e211fb60c187ed0eef21643bb484b90e6212a789cf130ee93c9e43e87e89e4b18d414d4f23800217bc3388f2188163c7e42588730fd53c763c288288f67220c3d94f1b9da620a278cc7ef104a1e7278bc00108123c562c187e91e2721f440a4ec58b7e3b12788c0010bd23c3e2058f0d8c823c2e3f4887d10793c261198237022d3b262eb8ec9108d3c1e3e2887911093c1615483129e071d544444f01816e3bfe3318ef89dfb068c20e853e9df7223443f4ef985520b9277bceed07f93bd63ee878591061e123d6ceed07f51cfe39f87ad054d0976089825c9de705b436785389de30cf4777c2a907da0faa776ced30fb93bae1f781931d853ba6124824507de06aa773c19b04493b9611981cf04b53b8e30284249dc31e5476fc87b0f41046e08d801502393b7644b8edb87f61f8e3ab87e290631cfc41885d68f73217c3dc47b7911e1eda76cc16300353b5e119825c9dab141429c4ed391062202768c7db1d9f223c3c54ecd912a1e464168790911b223c4464ecb816e0b92764c87b10613b1e446888f0fb53b1611880eb07e209223c4c229063e0ffc05f87e1047a1d563aa8788848f08c40ca82469d8708c41234ec1845208ea75fc22b049d) (ReplayFast.packedGroup 6 0x58641681608fb320b4415474f8fb21d3a3b7c7d90edd1d863ec87608a07209428147af904a1eba3a5c8250e952036412881a8ff720943fd4769904a1da23b8c85f0ee11f1643c87c48fab220c3ea474791061d1a2cdc88f0b35201e42c88748fa721cc3e9480590e620323e8c87d0fa10cee43e833a854f21f4153476590fa1d923e1c87b0f851cf643d873c8d87218436145d79072175a401c8370bad200641a85d68b37207c2cd47ff9046166a3eac8210b35140e40785028953201c25447d3900612a23e8c80109511f0e3ff84a88f5f201425443cb8faa0f2a3b9c7d307951d1e3e883ca86771f0c19d42a78f5e0a9a0b0c77302c100363a3800c8e8b1d14006473d8e7a00323a5c74b00191d3e3a7800ca0e308c4838505580ae41527f6c2191fd9410602e9040a0a711648294fbb8e5e3eea7e4c5f11f913ece02e8fb281ef08cc07b4f5580de3d523cfc06d0f3d3d3e0378f4e82d708d40b546cd8e5e1b32121c231048509161188244849708c412546618e62198212cc23304b1097e119825e84af08cc12b4f3f80da3cfa857c631215d40fe036903ea0bb01a482e4f2f80e23cba88dc05700ba372a88cc4d10845445e1ef83d90755445630990190855444e0e3801aa223051404b510f820e006a43bc46310ed443630a90e9051540960b1902485d320f43ba818285c70b8c1e882e8a2171c0c396510982da087a883c4810881441623b8440a20704fc04b50f580ca11127f8c59b079643d441147a780b242c43d38ff0a1bb118c86e5101827e40c287fc0a5020943f601790dca1f7019487cc62d088143de30890e920110ec6240855707612066813842e8f43184c3d088191fb9415e30090569de30fcc77850f5905a1f523f9c34903551eae3ec87aa8f431e843f9828b08620e142a081eca1e7085401a90ec87370e6c1f54f9980f20bcc7cc50f185e63e6a877c039091a3ffa43bc02f1eea3c2c86e47818df221dc3c050ed80c60272875c08721d33e5c32050e78022046279fc3a71e7d43967ea8256a1c71d043fa50e185360a641cd82fe9fc316fc7f04fe78c623f9a86fc349030543762f4900ca1b7152453650d9809e190485a90c8a1af3bd41fc50d580de3cc27ecc0711e6114c62988fd8a1a7185483450d18c2610ba867d05505f240e2866c6132035432e09180808fcb01b41d387e4a19300841018082a18f152c21850c5873e3c92861c6152075430605785b8a17f01ac22250bd8bd242ee307863ea17304bc04050b78bce3f72825c63320953f3e3b08fcf0c7d42d67e78760a1671fa404150b182b607e40e25079842641e22b0cfa500f915762b0855c9fef01bc7fb50af80de159422150ad8caa20ce34485d710a621f44194fef80b23fba855c5bb0a7142a60058104a14f189c852c0650881215e43a885910ad428e30b90a18caa427e37c87ef10dd212643e8848a13b00e42fd8f890b2a027284dc5f30a3a1b6a84cc38f1ee6021a3b5c87b0ed521564398854a12f0b0c2f784c320c542567ca8326a127085483c50918d121eac3ec885ca07b17ec81e508f8586130c066503d8a5640f23e7c88f0f9e0f2a846c2030a36160a845d07320a94226843807ea0ef152c83b50878ec21f643fe842ca0ef188483b9085871a4102841c215006a0262840c6270906110283fc703075d14fe104809c8a7714ec2cf853ea0cb0174832507d8212006a83dc15b0a3207142c187810fb2207283cc035013941de8118430a0eb10bc839c1050eda1fda838c5bd048941be1ef83109f2b3e543d0506d805e14640ad840d038a1f9c3bdc87b0ef541ae2e79069871a0a2a82bc03f20ad419e1b5836307d5419681a9023010d411e02890470105418e32a8670a0c30dc40d4505f82b607127fbc62708fe3fda82ec3031edd416e1758118a0b30e5480390412047408c3fd505789b2108a2aec55d0b71415630c842ea0a7014481a48778fb221da3f7c87d1066175a3a6c74d0fdd21b643d886ca0a31fec344882510b5413e056813b0231413600c80f49f6b013c043c61f1f6902160428001010d412e1d0829aa093009420650478ec21f643fe8fb29c6f082c71b4f9f85620faa3f4cf9f0fd1411612081aca08700947c3503d808640f2820c621051540fe314879ea07b122c2124fa783f60e347d38084a0770bc414450398ff6408c14450378076392a81ac61d0a9210c2819c3051edd40c610c809ea05f1aec37c4845908a1eaa816c38d06b23dcc7f8502b801e18142948424a05318541c68ff11f2e4072813cf270fe940961b881aaa04720943d450218b52137280fc2d909b203c280ec5e50c81406e3b087d90ffa10ba80cc641202f3e0441d501585e60a227c3c5f30a2e10322b7c4771f0d15b62b685a70add3d060388f40a0271624808c5050ad5403e36286050bc1403628c840ca01718142948f88800b01340e28005010540261ca8ff0908b1f64422863c9b47008c00f8da2a00f18742a88430a00b3f74028900390864006041875f904a1d7a7ffc21100c202721d8c63100ca110a1d7c3af07ae0ec27fec03302723f0a7fdc38f05163e5c3214ff98f4a1db6439876c9fef15642214ff58026003c0f34ff385123e940414ff18c2a01641454fef82b607dc1c6828b038a1e9e3d3877f90b21dfa7f6c497013d0e0e035844086ff0e0c1e7837e849f)) (q (ReplayFast.packedGroup 6 0x187c1808e231b52126470c84471c421ca40818e271f661ff43d58e9f1c3a01546f090d31c19040e7d987f70eda1ff402a8061042220dc897810303d636726f0c5e90c8220f441d8f271be236d40308211106e36726d4c48d1c49287650e8dba9b4f3d1c3fc4a1d9c32187c74f8a1d1b51040e03088371b4e0294081824d03d23f440ac8df7004e1d3a50ece230602111c6f98de10ae60c042238e21228637ec7d987f9100e2872704c7851d812876389871d1c5628747144de180c220dc8978e211f661fd43fb876d00aa36240528103049a07a47e88159220637826fcc3d1049137ce180820f042601542b984471c4237848a18dfb1f661fe43bf90b1072a1c4c7154da99c4e187c6d44df180aa3b7c7c090d31f66383a6d4c301088e388470e8fb31f02419441d8e2b105a1c1c714461f9c32187c6dd4da580b2434a3d3cdb5097e1fac40284f08c3f0c0423b80650902111c711861f0f4e20dc6d48ea11d2e369430a909c9b53019441b8e1f1c4e015403286151eea20f441d8f271dbe36d414482f91b52377e31684448f4f0c0423b80650902111c10782130f4e3a8474b8e111c123ccc75147a780aa111c79987a71d323a94709914d1bee0e547fd47a78c2a1e9c2f48877221a377c1ca8df88f4f383474d8df3072a15343d3461f86021204712861f1be138262f490f69be325342bd8a768c3f0c040328f3300aa11dc223861f1d263a9474d861522b621dc89a82091bf1187e23b84470c3e38241d783950a9a299230fc61f00aa11dc2408447041237c41c78e1f22b6389a88ed11d218536866d090c2a2cb07fc1c8854d12fd458e8af87e6a2c320ec8afcf811f65368676f86449b3f184c21785e9203136766d08d9d1b3e3ecc2f48f8122bb20ec7ee41eb80aa02940938fb320461fdc1c2876d03d60934081515b8bd244328accf27107a3dd288fc38503d940be0c7816a9d2b179c3204db58056447a50ec395205d0c061808e951b6a28746fd4e8f8be6103250ece8f130506ee0dd81b914393a3e58281bb03722bbc7478a26a2af3c2c2035155837610c28a7c52b08493a46278863f09623a428a6cea10a9a3a9287ec94914da06e44f850cf8f9a00323a2c745020936d687e8db50e56433a89ec0390bf6108a867ce1d21fa45046da83011d2a37ec711914d201640f4714837f1bc207dc8674e9f8c2a188474f4301860229a2748c5e308453a3e1fa82569d1b0e348114df19d1a37c474888771d1d44ee19f816a8603388c180914ea2572b4c878c1c315793856031809a86030c04019913a9baf0d0c0b54db5a28243c2180ce951c4644f470a82150432453c8a083011b06373c6dc8db51b9a37448958dd50e3e375c1bf83590a3a165456f51538b7e0912895c05b22550c066c48e231d2a44f470a8215229e44bc8a08e1f1bf6029401584bf00a62c14486808f01120c0451381bf1c421cf43a787e70ffa44828a8c51d15fd453e8a0914d9c42112470f47458eda1d128a3c5bb228b14dc2d784dea25700ac88f861310313a7603190849c2b4504711913d1d3a4512705c8050fd538267098e0b1c1a385470485e900aa21e274ece9d00ca41648958e9708be3a8289ed13d228e085410c900b06fe2b748a68e1c860309642d38300a29b37841ac8e28a297108c21086050a71191641d86438c8a173c321514982b6009c0528740a28f450489e91459d2a2c148a1ce211c4a152c6fd4ee38a663b8a8a0c065087d44fe0329058a27b00e489dd0fd0bf610942ca913b00ca43c2180c25704b20f5c1ec85a902d60c0289dd0fd10be43f482c90f1a1e2388a87ece232276019487e513b9c4610fc87e5139895a02d289bcc7118e616e289ac38d071e3852899c74b0f5144c625f840aa243102c2e7842e9d2b44c40309121002607b40f483f51d2a00cc01c9134a2633a5489080332262388a74ac0611d2a416489080350072004c7118e9d042207a40f683f51dae169c2ce85990e3e14f274ad13300c2448400981ed03d20fd4711803900663a5489ace231dae16742d484df15fa387c25f8d88a267388c890803900663a54898c08f121a44be6dd81271b113a560308e94a25b3c2c893511d9f2e449a74ac43f223a3a7c22f8e94a25711a422e8e989e2f449c2f4802f1e2d430e02a90c2a253185414451278bd218fa892c62d088544867ff9120a0473ecc8119040a24344847115123856e0d343a3512180c210fc8788a68a23f12fc7bd511d88a6112474c437586ea14d2872c05721c940e681c8fb2a223179c3225103804e1d0287ece2708a63882878ce2508a23882875c0cf003543967d9862105e240e2867c35912e5427625f802b0bd23c347bd5099870a1c127fcc1051ff20a22842c30520f718bc14c4e9da0f63a742248e96a0f711742288e94a0ef1ddc006506d90aa1a22835c635088541663138442a00b07e48364ffb83f241ea7f9c05f08813bf630a8ffa9dd3013c7f9488f88b64012441c2311dd121f630a90f090f718547cc48798c2a43aa43ac23321c921ce30c90ce90c31864344485f8916427242cc04f213120e602e9076906f00cc888483580be440a416c457216d20ae02590c2904b013c81d482380b241aa410c05d20b1207e02e9084903716ec77e42518456094211ec229047908fe114823e84bb0fdc12e480f88c643f23ffc82d0ffd) (q (ReplayFast.packedGroup 6 0x14142b452578d9e0df292ac0df0485494e0cd837ca4a301a400d524f80be047a926c8890fb21712925c36d2493010413e48878cfa038c17242c9910e0b22923c7391d9a0942783c1751d810d7e783835ea48b068476152438dee1ce2920c10f062d48fe01b809ca47b037c124523b808209da91cc1b10dda0eb291bc5fd04f148d600782988f1f01bc21f47718ee21e3a919c04f08b218840418f8f086148c62fb9192a45f08247e84f15840a14640178f15081948b62fe922b806e09ea914d13f0906075c04e513f890644fa913d1b706ae3c42912c04b025201f2911c20123221e5c0425221806246dc78c8f869db3019c76c521f826a021290ec6210511486e8c9812f1f4148663af8084a42f1d7c90ac8431d2938460348e108a5b14b47a652138bd6008c3ad87591eae3b7c0c0826b22520a7c3b947b9804604bc7d091ec80ef020c03b80848ee71854027912905160cd417ec2fd0f721dca908c6151c51483e03590f8a167009410390b31f0d483601090c90fd24372747c51d1d1d482e3048485223138360348e0ca41318543205207869209aa3d8c6151ee90bde01d90eb03590b2e2f580230c2a012c3ad87591eae3b7c0c0826b105644a4145833505ee1f3c3d882ca89af00fc26b8422a40b0084232900ca40700f413d520188da190a132c35504c9476630491d8a3ff17d41ad807d23fb1e5c13551bd808246f23f9c5f70fe547ee0aa80f2a3f300ec299801b084e035c0d651f78f9a0efa822c03b208947d63048045226947ce020837304ee0fc47f14f718082181c7b851f1807e10828a7c473229d47be2b18444a3db17ac8c951eb8c1201142134dc7815e371a8f4d1730109479e04091738ebe45ca8f2c61308b6008c8f1c5eb23a9478600f8f92a3bf009404151dd8bd6183c4359192a197007c02590caa3b71564239906aa3b3011421251d7803e183c09891d59f9e02028e9c4c5099a154e2aa85530b711dde3bb826aa3a30c0c82751cf8ebe210c03c51cd85f244a28e5c207010947262389118a38f183c7e651c58bee102c13484b105663f0a8e1c5fb090e44628e0c04522853b8e0218ee2a23300fc88c51a38bf6468a80ac61b202946fe15f80cca37b17f41b6827ca37701c478951b786ae46da8dcc5f70815469e31391a6a357186c00f8123235546de2fa826aa26317dc89851b58c32007c0988f928cc312ac33051b3867a0eb2788cf11077d1dde3bb8182a29b14648a651b18c360a228d7c3af071a297a8d6c61b009e04ac8d5c2f9235302047d28288a34f11ec1c151a582860462870c06d22850bfe16990e10bb209f413d8361059a0bfc1f5839d05290b4e169836904ed468e23a8422a3430b341f5519f803e048c8cec04b20aa466e7c7807ea333114c31f4f7d84223df28cbc4bf14cd465602f8139015a38728c9c029057e09a28c8c02f06aa09aa8c7c497006e3ffa834c05920d146362ac914083d700c422681eb04d5462e795883c9b9b373404d5189867a0fcc1d64f9d864e3e7432151878b3a15aa8c2c5d90881460e2ec827aa3030fb477c517f839605aa8bec2f1149145ee030820f013945e601b8063228545de2fe827a83d73d5c0f551758c6a44128b9c8430c8545c601885f7201a0d548b7c7f10ea209aa8b6c6e70a7545ae231914ca2d3082404b516780c2026a8adc54b08a210c28a6c5f704d23c6420651438c5217f489ac29b053209f4778827aa25f182413e512183661cf288fc31f113d447601c84890135446e304827aa2070b5413d50f79b76152c3a4c7490ff1434e0ad80a5004e434a871c061041e025a869d0e31b75431e01b8276a0f73ddc81cc5eb10d53fee01c809a9e671d3c3fe84329e63018c04b4f2b9eae09aa752c0650906026a751c06521011dde3bb879a9d4300e4247809a9d3f0ed410f4a65876a0ebc1c68a649d3711f404d4e9980be025a74bc1931d270fbc2df8ec29d2300c42f5863f107a3c9c7ab840b04d212c41598ffc9c5317ac32047f38062103413585110fe5389e30a911c89cf013c86444e189c216842734e219dbe38748208019223d387e310805d05e640e26c1c02f1b053876310805d1dbe416c1444e198cfa1ae2709c61308a610bc3fb8f81100a20ec7484e11861e18bc14e4e0f82c6443c7e84e0d861e41ea705c3f5075937ee3098fca9b4f369c2154dbb80b6431a081c1031b7537c601584bf1be137ce2e487d5105137c6278880b10123c9c7c091209bc3015c82a82f520e537660b18f649bab0cf41bc4dd38c660a62403c6f9100e2102158c2b10bc1374678586429b9f05ac00d4645907a18ea180c2f50d11040e322810300ae0c042238e25092e12347138d9f1c3d37362cb80969b9714cc2134645820610a418085730c8a100c32884988c8b19141808e1f091e389a322c1030602111c02b8613085e187e7c086448207388408180631e61040e6dd8e190602111c30f90e50206386a6dcce0b1b6936a62f780a500560b0c0668f2b0815187e70c83010c3e040c18084471c3636847134d9d897a3dea081c6b30205360e28c8408943b0b640f7483786920f2230fc4831c41040e1808e230c3e28740818dcb1baa374c6e88e9f223612346e784470b2e17a46ce8db51b0618ec41d8edf1f0210c441b80611b72434c2a88dcd0e2e37626cecf2703d720f47ee4103943a) (ReplayFast.packedGroup 6 0x1140218c7917e23f243ca87990f3a1cf43b3875f019205bc03e52e3825e113c61150358bca116c3098fcf21951ef600e9035025e0b0c68a92e30eb61e8c3de832705d64bec0218be525d62ebc8619225193207d4100862f053a304c1cf8cdaa5f716dc2d284e519de130c23388eb09f22a6a971c5e50b6e08d42d685a50b6608dc7938f571f9244dc7b18cef0986119c2055035825e16dc2d2862d0882111c23884e525c640d41618bab098613e447552e3825e308c67d92d1a2e6432a967cf23025e0b0c03a92d5003a0f4c1f282e50b6e169427192d109824b8c69480451c4647b43ca87990f3a1efc3af832705d64bac0a88bb300964b3c91252d18b6e1694271812f058601d41e983e505ca4b4297cc79d0ebe01da968c15711d54b3e00e823111d622cc26092e3017a010c39e816f17d1423e3f480809e471a6413c4da9846e08cc187811e9847130c6d447c18a3a0d6c547427987ca0f6c13c831705d64b541e982e5046e08cc3e08c23003a3c8c8478b11007200dc5b78b8316be17bc193826921233d5c3de508f85860c9c3de88491eae425c7e4908f008a00e4591508f966200dc6364f238b6e16945c38b45058600e484847c187ca0f6c13c8313062e0bac96a801d0f822e0c97c85f104d21e643df832707ca0f6c96783168f830f941ed827906260c5c96a83d305ca16dc11a85a5046e08cc7b184e50f82308e09081168f83010411b82351ec60bac00e823318463c8c84792d105860c9c3de87c110921d7c84b807d17c207cc0fa8201181e335c978c39f1fe94b465b7844f25fd423e11b82351ec602043ad875d1e4e1efc19382c316de2d4c2f792051d1e2dec5c592d10e3e2dfa791cb871a02339e16192f0984708dc11a8f63000e4bec61180850eb61d7479387650f7e339c5c3908f1a01339e026805119ce0c9c1618b6f16a62dcc2f792050c6a102c5bd8f4f25c5308e0268051046e08d47b1823303e6308c67381e903ce3c8c1cf8be50402336a791c04d19ce431479185590402081c5f64ce78caa2d5c6738c0e9e4719545b58cd719cf0b0c2618f22984701340288bf71a36308c10090c519cd4bee028844725fe4bf497d8d1aa5ff111c97d8b72a5fb0b0c19387bd1092425c67792fb8c6a0e0a97cc01d0b6e16b42d285b317062d7c640812f25f20c9c3de87c110921d7c84b8c6d00862f4497a807700fa111c02892faa5eb08d411981f3040207d46348c0318fb0e7c0f3427984f231f41e983e505ca31545c192f4a5f70e0c89b52f98c1a18d43148c7118f201442f2845b23a94bde85a8080a5eb08dc1198a3705ea047c5ce4c7d98fa09e462a8b831f921e643df92ef046e08cc08f8b9898fb09e462a8b8318f94bce0279014a0bf15041c2804d03ea417a63ec3d307ca0b9411b823318fa28da977c2f5024a0c9a848c4e525e2340213ccc550b4a16dc11b82351ec6139496a803707a60f94172865525de2dbc58885ef21222d8c14c860d0c5209e45bf52ef85864bbc978c4c315454bbe1618b31025e4bbc64a82990c6a18a46778cfb00a2116c2f291d7147a234c27c8cf2a5df0bcc51b4f9585e6186c02783271f2a0a22969c55707594246179861b009e42441444c7d85ea047c5a84b8398fa4b4c5c14c7d857e0b0c63e52eda5da0bd41788caaa5db16dc2d685a50b662e841798bc0a5d708dc119811ea5d332541788baaa5cf08dc119811f1e120bac09091a8a5cb3e9404052e3a5c6130425e8b6ea5c72ddc2618cf2a5c3014430992df8bd2475296ec86b03014b6e0c092d99eae4b5e41e863ca5ab08d411b801aa5a70b045af52d1846e08d4307827900354b3e0908f0884f308dc11a8f6316de007401b804116222d4c2338f170c7e14744218b8b0ebe181c966820104f22daa966c237046602149128121022e2d4281ac4f91e111d262a48749206947d631a807123e909e61b78278a597031c11e52c98d1a1102339c6730cf2178277bcef70e6d4b1e2e1870303c615aa32fc7310cbe16e2962c5bd016602b42dc83d5049145b60d1916ca58713cc20a84a2a583076c0f0801aa57f08a43ea52bd8a0a161429b431986ee0c6295dc2af062d4ae61fa85c303c608ea95bc4a30936189c22252b587ea073c12b52b38b86074412c52b18b86074411d52af87ea077c12b52ada53a4aae78e85caa553192421a8498a54f039c12552a58b5e16a42b552a384a24a863c585c8a53f1624949529d817e08f294dc0b701f2054a94cc19306fd0c66303827e862b0c641ec8314a52f0654838528787de4a1a94ad24d1c794a4e0ca8536a523445c189528f9d8e1ce2946c0e104894a2e3db82fa9fbf0a7c1908fdea51314340b5488580d20a5228fc51f11094a1e0c98242a50b180c13d525782da495a941c39f00da3cf27a1c0f91e854a063018278902305b4121451f9022147a7e9c28f1fa51d2e3a588028ceb19ec33a85e0a4ff1b3c39a527d8db21cd292fc3f101be090c0c28191247a1684044801b1f6e497c09f80b4a21306c4884527b81b6034400d5279867a0df293bc5a909c549d625684e309be49ce3008424a4e31ffc444526f8f5a1cd2936c6ed03620eba935ceed0e6d49a629c92678b5e138a932c19b0a710d7e1af8734a4c714240b55261821a0c4292fc0df04860b9416f81910c0609f292ec6630e6d496e0c9837ca4b3)))) (q (q (ReplayFast.packedGroup 6 0x2a6c00d804104de2fc456d817502fe01fc3f48408a63b4c6c0288455003e08dc11991b50102486c6a3875b0b9e1d9413c8bbb25ce047c1878ca4a637014422a801f046a08dc25f8cfb1ec631e490d85cf1f252fb65888c4d0ca23d425eecbed040e2f72988c0811f4a40522b0c04f0ac24052966c691019144860a688d49ef32c4462686a70191368e18992ea968b2d7c6408c71025e2ce630c8f92966b3de40664b3187860df2591c023003e2d7a18cc04106312c662a08b26962303245a2869516212c5622390f9162a11bc233845b25992c5659a844d16612c460648b450cba2c642238c3507ca08d41e98237263218047b182df1b462c445918b39057e00a48f684530f322cd43b3920f162a09e425886809b470f4c1f28237046a2c6498c8f6305be2d142238c35046611bc236845b18fa34945bb8da31c46343415f91ed241e44943ca879d02a22ecc2ac875f118a02940258c17224248925a2cb19046a08dc9888b451ec64c6698c846708da33ca98ccb3908be2cc25a2d311163230d411b823326322c445a28b2316720afc8f681330f321efc9778327162a0bac0ab8114a63308d411b846f08ce11b422d8c7d19e634945bb8da31a5e388c68682bf23da1e643ce87bf0ebe0c9c1798c9d23b6006c60b80430f822fa298bc5b70b5a16942d991371a3617ac8f6860f25b14c4635580c89e730f941ed82370466047c79c8382a5c3012c0268bb71e9e2e52966ccf719ce33ba8e7c75f1086449a7c8cf91164d34f624284cf0a52107a61cd30b181d2cb69078150963330d458f8b19019230e463e91cf003e2cb469e8d550b6e16b42d285b3226e1ee48ee804f0096346c64c8e0d175d4796677906118d934f600f8c7d0c7216dc11a85a5046e3d8c26f849d1a7a33bc6aac6131f2534f600f919725c23432596cb1f019230d458c8c39239e007c31c85b7046a08c42d285b3046e2cb46928d3d18ea3d8c00d8cf709be128c0208db5097e14dc5f687f113b22bfc0bb876100ed34f63dc91dd009e012c69e8ca11b522eda596c0c9186a2c6458f8c39239e31f48f28c2d1872032461a8b1f1632473c9668c7d23ca08d411b8f63003601045968d0117c201e400f883d10863c9c3af80770f8207cc9859310965b007c596883d10863c9c3af93171b6a01dc3e081f32616305a596d0bd224e18343088b2d1aa94b3663e917325994c5e11a82371ec6006c0208be91b6a2f82988c235046e300c60b8f631b6a303a966c01f00ee432c04081f3009e01349858c071b522e528f2c01f057e47b43dc87990f3a012c02687bf0ebe0c9c03b82eb03e64c2c9758b94a39f31f45bd91cf23ca2d7c0119173259a02040f9804d262147968e78235046e180c7b1801b16de00740208b5323ca4b343e081f326234c2c5ab51e58eb61d7c79388431d1e42f48938b8b170e184430a865d171e2d8c3628fa8a39f08d411b8b7320ea184c0288f6316de009496f4c7d826a04bc5bb4c39963e30d461c8c7d025e2d6a63ec0c90d2a30d42db85ad0b4a16cc63e9075239e44dc8ee8d1aa39f007c02890610102473c640507596be2dcc830c05123c931f60648695046a08dc7b18c7d16de2e1c5b98025217a014497b4c7d846e08d47b190611a02346c3098c7ca0c308dc11a8f630c1e30f463ec01f224e210c3af8c69810201446204c39963231240648695186a11e411983e507b608dc22086350626047c9768ac4984f017443e4b4d814a04946f04b4980ae41d2596c55708892c6661a8235046e2c645a48b1116623d8c5968b22969330f461a8235046208dc7b18b4916be17ac0118643107a210c7ab875f04d64b341a481f303fa080c5ab8b5300863f8a5a4cb2d025e08dc11a8f6322e6007c11a823300ee02040f9820703fa013c6348c0318fa3182596d1ed1eae4c4a58ccb1918692c9e0288430963345cc58c93111ba200942f4880f081a3e1c2888c39165a04bc03b808103e62c9c0278231195e41845ea4b27964e2cb61188b5317160dc40d481f30416020c0268b56964f08c4119812f00ee02040f981fd00a22c9c94181a906e2309a593cbe5218a2f2258cd31116222cb458c86110c2a2d348258b26963300ac2f482350462190443b883d16323c9c7ab840d1f0e48c42888b4916460dc402081aca62b0ddc0d65311a6224c4e41e8642a62308d411b8f271eae203c32188430ebe4c445888b1924622c8c020801aa6230094103807725994c3e32e8fa8a61b1804980530b846a08cc2ac81e8a61317a42f58cb9008a3192983c6110c814c1613782dea42f485c04053038c021214980c4cf08454bfe02892fd840e020a97dc2f915954be61aa92e3871e294a967d2f91f91032661a80c918a1339e23c90f88f8301340fa807c84f3029409280cc81930f4c1f282e525aa09e40648b1f0f8200e461e85a50b6e00e42728ce6970731042268c4c8f8300745888039006e00d45b78b8316be2d4c9678b7f0e322d4c5af8b6f07a616941f085b317160e0429e87c0a59f17bc0c0879d1eae3d6441e8d9d21ba2ddc5bd849321f22dcc791c44d1fb91ef6223864281932d6c13c92d5003a0f4c1f282e5025e3c8c96787bd00a2032481a8bbb25d60bac1878ca50c420a2497387a3089e3d5c67d8fc9008a31e281ac0510bca116c30991d48193014409782c3003a029481a92e319f6) (q (ReplayFast.packedGroup 6 0x3c67d8b4d1a8e197408b8c4500ea06c4039862f1a5234de175868e9a5331440078cfb0092007c04087590ed643fa5a2c0c9001e412c5a2845b19f733ec22a8d28968b34545b9846d1a1a1a5498b4b2396463eb462280c9001e045c03a8c511fe64d149a78b4519f64c9c5204cfb88b611642278d37260633ea5a2c117188a2c8c9a2934f1f5a2c8c5208b45057e368a9a7d04b197a3324667860f1f254d1603a8ff322431a546284ff3822e4d12622c117019201d40359345019201c489083db00d60f941888049001e314434a91ab188a32946308c8f16c63fcc64a51ab88e24c32622c0c9009231146678d4719022e1c6808ff388ce1ee2622cb231f5a03240248117269e1ea43af808123560be451b9351188a119c7f953519992119c65c534f8c364054144934d85f22e929a5cca5195642f464a534988e24d1a8d5cbbb08ce2eaa5add0cb16b54486064806b022e01d48908cc923564d160a888dea3572d9c064806b174a01c4647804918a24d248d59345199d4d262238467268e32e2890c0c907b601ac1f280710622045c03a934525da44829a3c4cf1eb54d163498c50a68732741788bb2a67f00f499f534180824cd291bc045266942a616b92369ebf21a436d4c03a15207123fcc60118ea11bc2db82350b5a16942d9823700864bac00d913700da184c60181fd0a9636ec3fc8f471ebe49cc21384cf0941426e01d814e8e9b1d3484d533f8c060b7413d533d89a63ef299dc139027e032299cc54b072a2be2895c2f92256283a99bc037266b0b5c94253158a664c52999c203111d1dde2fa835b0eed4cc6395837c850f0bc40fd838d244a3e9414353298ece1d72990c7971eed4c7e7708268a63b00fc2688fbca637113c2175301828e00cc04d52eb846a08dc038801aa5d317dc0188fa19f4209a296fc1fb01094b362c884a08143028413e91d786da14e27fcc2f90c363fe286ec46d0c2a478a84ac06b25d5424698c92df19e541de76883fca0eb055c08d504b9992116c65e503988ce11bc67b4e4580e239121fcc7dd07f11f7e23685eb23ad1ed63da87de9be3412c2b54db9a5da23da6d1d07516fd31f68f69091064d31e685a901c97e311548da4bed85e6425480a4bcd87520e345234b11a0ee060a1f0c1fd0a9648ca08bc0c9186a2d6c092812f1732017c58f40c981922c4408b8b8307c12d4e01885f716a648c25afcbcd16be11342318d10979b33bc67d845719ed2d7e5af8d149707180401c848926010f861e983e516224b5401b82df006a00741f08bf1022e30d45f68b5b187a2f3415f91ed0f321e743df8f5921ba31242498a3d170643e479c8c5525de2e625f6c03718592dbe5c18c3c96bf112c69b43e197e2313208bc0c9022e0f845af86911a512d7e5888235046e31f41f08b77186a368c08b8e0d17660494317829905d62c4471191ed0f321efc5f64b539e32102a59fd03923d90f86588931f167e2d4c1f087a788a6117c67743e1846e08d400d8c35167e16dc2d28b11263e137c1f0813307ca0f4c01b82df0f4e2d7a5a9cc35167e368c2db85a516224c7c26f81170c5e0a641f0813307ca08d41e98237003600dc16f8b5316be36d43f8875123da30b25afc037046231149908a3c96a7111c9644b3f819216dc2d28b11263e137c08b8691186a0f841f2823507a608dc67d84bf003600dc16f8c79057e28fa1f0c11701920f843488b7e87c330d46d181171c1a2c4411a823718fa4c7c5b7845f16a204b411a823700364c7c5b7803516a60f848258b8f0c223c5c28e851917161c8c5bd43e1806a2d4c5af83d307c22dac1bc835514aa024446b4117962208d411b8c7d186a2c4408b8b3f07ca0f4c16f8a40967f2cfc6f8931f188a36e422f8ff396fe0afc63c4db9a63e311411a82371b724c9c00d801d006a3fcc15f8c791902183c84e4ff384622d7c5bf8b8716a617dc3078f17217a146441e8b7b1eae1204135817f135136e698f8c45046a08dc6dc8b5f16fe2e1c2fb8a69238e006c02b80911e122d426dcc133057e12fc63c8db909e1045e5888c35022e0acc91692cc9be32ddc15f8e22988b4c6c5b7411787ca0f6c6d1862916220a6418b931f046e08cc6f88117024231145ad8c41187a001e25f80069be3120c7f94da3a5d237c46d152cda63a2d6a6f8cb11263e37c28cbc477241d37c661a8b11188a37c41e983e505be4b342db85a509be2d6c61e8c4d08be465a993c5b70b5a16942d98b73057e44da974cdf1188a2c4461a80c9264e4ca49768691265a4cbc8f6879d1eb24c7c6da92e8a65f2eec1788ca4a65b31841788b9ca65731848618c78a6530f6c1f2831114994c9e1ed83e5062230d45b18b51264b0bc4526532385e22a028cbc13304624b54990919718794c8604888b111ba031c469531f80724b5298ec2bf1859368e1f283db1b454c6e15f8c6c9ef3184c229909c9be308dc11a8b1118fb00dc00d4bed864e0afc7118b3f806e4b52003c449005613c46f8880b000e1d940664b11986a2c447bc8bed167e2fc635280c8967f16dc11a82310b4a08dc5bf8b3f1a52345400f8c7d08aa014498d931d057e31e47b184df093a33ec4ec80bb003601045f884090eb60202204cf270e8205cc204531d96fe2cfc6948d1518fa4c6c0288455003e16dc11a82310b4a08dc98e8c791ec6137c24e8cfb13b2) (ReplayFast.packedGroup 6 0x4bc460746c5801e00fc410803d007631445a88c6d17c22eac2f5804b01021d6c3af8f57108609ac31f835b0c22183c6828d090d8a34025a8c00f104200f401d84e900ea31441188b5b1ef612c40aa80f305662d8c3ad875f1eae210c0c090bd224e2f443088e8f16a12d8e040804b17312d6e11987f11e4e1d8441e8081010a449c025804d03e618445ca8bc5074e3fd25abc17904d52d466408c89190a1b1632e86c50bfe3ea2410c233024204d40958fb917491e4e3a8800f1042048409a812b0f25208638687510076003c3fc81e910420204042804f009a07cc5ea8c072616080c65048218e1a1d4401e803b007e1fe40f4875f108620845a8804f21b92d463af88430eb63c9c6288c9526962f5432e862d1d1e449c65786110bfe32cc36285e0904331b463088198bd248223a8c7f903d21c346288235046e4bac3a884b109b22d4440c882101021d6c3ac8f271dbe2d9c7bd8c951056006c0358b62904308d411b80490035206638687f90ea22d440f492eb104220625a8cc51046208dc090813501da2d6c78c8b669043314426c84b10eb61d7c79388431ef6484464a475183d24bac3fc870d046208dc07a8fbd056604843a881810f3a1d7c40cc081009e30c23a8cfbd0242314411b823101ea0b749758c6518c2013c30a80810eb21d7c76f8843105644a489387508ff307a43868c51046208dc00e802500462d449758135061e136407a82b305ba31846d08f9d0ea32d8c1759094861f4cfc63641e98e1a01d46288821103207a400e8025004600845ab830f09d21d4426c8c3c8ea308c411b80f505ba31b45e8860120ae109c29584a0861f01d46288231046e2dac5c380f505ba388c6368bd10c02109c981853318ea1fe4642932b1f2e20b20f4cc51046208dc0f4830f17160484077933d01da2f9415982dd0fe21d447114b8b861e07a46aa8b8a97cb12c460e8b6a9717314411882371a1a134c99e813d01ea2ebc15982dd009631c4040879703010c3e0f48135061e1d6c634430f826a31442db82310b5a16942d982371e4e3d5c1878c3d1ef612c407a82b305ba06046aa9136861f04d4274807518a216dc11885ad0b4a16cc11b860109b2415c21380f5094214a415982dd030244dc64280510c26179c04090b5233107a6628800f007e00ec01e830f171612c406e81e91e4e30746778b6b18da2eee09a9060861f00f401d800f0566036c0f48f57030230b20f4c30f046a08cc3ad87f50102020c09481f31882184c21885411e1207a45c981f517290c3e11b823300a2013c0258c99175e0c3c08a4b8b807a00ec01f8231046603cc0908b8b0eb602040428051009e01340f98cef17ca31c464c8c130bd2488c9788cda9717479479385e91aaa2f9463892231d1e203c66d8d1f0e46344240ccc51046208dc65e805110322d44040875b0ebe3c9c7ab884316b62d9c07a93091fb92d9e25884d309b233047bd8cb896b7314415982dd030231925a8c231046e2d4240cc05118a208c411b81211032007401280ef09b232e240cc12118a208c411b881901de4cf407684b109b2330415982dd19723dec63287f10ea31d440c048198242184c118803d18ca2d9c01f8cb92612184c2588819081520863868c51104204845ad8cbd199e01445c58b8f846208dc077867d01d92e2e98491c696cf03cc1598b8a96b7048462885b70b5a16942d98129026a2d6c5b38bc11a5e4cf40078f08971706047c1842e96cf184c628823116ce2dac7de80f3003a00fc01e82b318da17ac96e4b678c2601447e590bc96b731441188d1b1a1a134c99e931d01e6007401e8cef056631c485e8f5d030120863868235046208cc4108b5b16ce355468d860f171642f42f4883d10863c9c3af840d010202142888049009a07cc60981e7073e336c100903717c92e2e6288235046e33bc01f801b16ae01248f14b8796d608c411b8b6301de03d409e8b7f85ba388a5b5c4d309b233ca5b3cc51046a08dc00e8003004a008c5b38b571bc249445b14b578b6e08c42d685a50b6608dc89b8b5719dd2d9e11882371a022d5c6404b63846208dc5d58b5717392d6e3868c51046208dc9a78b51803a2d6a5a2c13d1e1120863868c51046208dc410804f0c2a2d1465e8ccf10e62e945a88f9316b700940118cb918ca2d5e26c82dd01e92d46027800f003a4b9a5a2c82118aa2c8e30a804f1f3120863868c511932418499f8c608e1b31440648117001e01246228b2300d2019c5a88b4516b61c345b18c99180e32ac00f8613236a020464e87590ebe3e044218dbb26964c0c650470d81922c8c0348b5118a231145a28b5b00ce012408b861516fe007c5b38b7316ae20845c38c271f4e179c5b5870d17152dfe30a80c90092045c04087591dbe44a45bf82f31f2632f25bfc615022e3e4c68d4b5b8192012408b8cc916fe32946a3801f26212d16064800f168a2d6c67d8d1496b7116c5ad4b5181922c8c5a8810d022e237a410cb7f16ae2d8c5c7845b10412d465918c510d2a01d41199074964731146288b2316a234545d78b7325a22d6e2368d0d088e119c9a38cee96a3032402481171776116c30991e10c26116c5a8901b16b534a62588c1d8bd2102a5ddc0c90092003c08b8c5119922dfc5dd801f19f602043ac8edf1a5230740368ca51b4718844124d2998a233245dd8b7f0192))) (q (ReplayFast.packedGroup 6 0x2c9a5c7c635088a170c7ea823a9717008c2f5888e970f00ec120904d20892dfe027912896ef17a4786904296e711f49804b6f9e4e3d5c3f94b6b8086372a5b3c48f214d217e031885e96bf00c42fb840c96b713dc70a4b5780c2058c10481ec963f08d411b822690570d6c13548258c0234f23d3c05d238d1e4e17c88208b670e3488645ad80ce07c20f4c5e908c621f208bc1e9163e045c2d6805f267516b61ed83e50f4e2d5c03183110b5a33145db9325194116b662887a7022e1e4c5ab806300c2019409085ad170620922d6c5ad0b661e9c2b483db07ca0c442238c511056415c5af8d0d16b6305c2a58a5096bf0124628845108d22ebc5b98c991a2a02943488ff91a3520ae4158d111a1a1174677482b905633dc2288cf29057112c2248d24904b30f4624844b18811e4e08b87a716ae0f942d683db0b6608cc032808b00c6018404483110ad2292487e8b5e822f31445c58117171e032208bc82b088e2e2c3d38c510b5a16cc0328063011a017c030856916ce045c4128fbd170e13643c9810296cf0f6c1f283110466235444e88c311c606e45afcb6b181520ae3d38c5107ca16b41ed85b316ce032408b806500c6017c03083110ad220ac46a8b6f199232f46058cc516be152c4884b6f8f4e2d9c064811707b6018c1f2805f06222354415806518a24cbc5af88da96d7301c1788b9496bf2d7c5c18b5b08a611a4688482b96ce0324628869116d60f6c03183e500be0c444158c8e96d7032402f83db00c60f9418881171b711e4e11b823101da0acc7de84b118a22e1c3c98b7f0ea317dc3a84b6797162e3c6284b518bee00c45b547a796a21e9c0328b5797164b523d3c1e9163e2e2c96a8b5717162e4c5b38c5100c6017c5b78b77193234345d790c305e204b43d28a690f7e1e9c193860120ae0acc13d932696ef017c5cc8b6717262d5c5b7806300c201245348c51089a114c6798c9d182e18047c49057218614ac5bb87a322922fa25b7ccbd1982114c5344b5797162d9c3928c5107ca0f6c5c18b570192018c02f8311173a2dbc61a4b9d80be2e625b7c06316de45f46184b938e4a31325c5c00f006603225c3c231046e0b740764b7f99de32548728baa8ea300c43a8479398ca32e4018879290e701744394b6b9d1e0d6c8b74b6783d22c7c5b380c9022e022c46f4b6798a208d411b8033171e2d8e045801a96b74d0c6604b57828e4cf25a8c1e9163d2c5601885f704d120ae667805f174a0be4526482582424cf408b4821872a2af20f4c1e90d4a31423c9cc51046208dc07780ed09620acc16e8c650bee1d462058f1904d11c36243930c8b4b169410090010f391b162fb92228b4b17dc8c8430f861e228c0bb88b6861f05fc0bc889885971e543bd81c483d301d462883e504620f6c38681e9088e415c9a88c4d08b611b4233931920722dac67782cb001e007401d803d162a2f846368d011e720c5c2f58bab009604a417a89a3061e01f42b0875b0eb232547ab877b0c6a41ac797826b1e9e15041c28171038a303a187c1f303ea30e2165cc51046208dc975933d01ea325409e82b305ba18545d58c6d104a008c7708180844f00f400d41e9989a1c346288231046e07a43628227003a00940118b6b061e03d43a88b7e844f1b140f4870d18a2169411382cb16ae3144975803f0d2a33ca165c70d03d21b142d2822705964bac01f803b007a32e45a8812102523c245d542cb8e1a07a436285a5044e314411a823705963d8c3a88e231a5e330464e85eb0ff10b2e64a8793009e32e45d58129059602023a8c60123910b2e65c92ed1041089e6288b6b016e089c1188237001e0124038806b01ea3ef441582dd024246ac6368081192a0b2c5d545a58d8a07a43868c51046208dc20187510b4a003c024806b1056134c34a933d01ea048415982dd01024ba4632932d104120ae660882b193916963a886c518a216945abc695193a013c5ab861522424b9c415cbb302524b944154b5798a21a5466045a58ea217a420186c503d21c341f283db062616946478cc1199e013c96a803b17b2483466284791e724d3452445a58f264bb42d2804b10422d16094808090431d643af8edf108644a49a545a5974216943fcc04f10f91e4e03a80f91e121694090813d0c1e327402790908ea31b140f4870d00e24bac01d87f9024230d409487511e122e4a3a8c82102424bac01e863500e217a409485a50f26183c41e88431e2e3d5c3af851916ae020c784875090434bac01e803b00e236a44108b45198204a45d94b458242314411884d319ce03cc1598b45009604a49068cc4968b2e748a68bb690432f640948b928ff31c340f492eb007a00ec2f486c518a22d6c3fc8be9217a1a545fb47f983d24bac386803b007a17a45ad80710d8a01d462882310ff21d6c7938f5717ca20846d491211c46060415991fa904301c41f283db10420c5c722482181f21e4a3fcd2eb007600f42f48b5b0c6a01c404080850096080c3a88da90f2742f42d2475180964b845d945a58b6e16b42d285b317822d1469746c583d21c343fc8751001e00fc01d803d0f2620843628da916a217a43218b5b801e08cc41e88431e4e3d5c3af840d0102021402681f316ae2f24978930b17b92d5e5ab92f496a308cc6368be10bd63404307863f107a210c7ab875f1eee02143e08cd703e6) (q (ReplayFast.packedGroup 6 0x18bc14d4f618b763d829bec00f02314dee9978033002a03b28e6c5bf07de473297ec3f525f91dc637385bd0ee1480e9bc920306f148e6767888d24714de61bc860706f94dde03781ec9d1f0cf4747477183423b523a5c37b0c06440a09bc771026d0a0e14282830e95079e03381e6a6eb0a7c1634ed58b0e3b529b9c5c304bd4dc67768734a6df12f4638536d8b7613729b5c5c303c6097a9b4c75511291d0e3a18082a45f48bc1d653678b62168c29b53659dea0ff29b1c84b107d4d8602f806306214d7e0e98fd2a6bb0f7c1b382e0a6b7109c8f5803f05bd4bfe1f6826f25fd4d662d480d501694d5e28586fb0dbe4482932d2650e754d562c7856ca6a70cf41d4531b816e4c6a9a8c23b00ce3b5a9a7c3ed033a0394121534d812e4cbc01a8242a69721fc9a2c88d24854d0e2d3823aa67b0bcc744533b9f8e095a997c033012d3ca67948fc505c94cb60198098a45f18cc917532ba486070c932532786ca0faa98ec16d04414c6e3aa823ca63301840f64ecd85520c4478280f90d063b34128531785220c4a988c317062218bc986c063053536ae6d58d750246376a985c03506fd3b36766873aa613146c39a4eef87ee3bba692c67b1a494bfe07282dea5fb1c0c0f183ac9fc316f47f052f589821cda973c33d243a3bc439792e6a5e30eec1fe52698b7649a2976c33f02c60de2974c6ed0e714b9e19e8ef107e61cc46cf52e598720dfa970c6e703360dfa96ac62b0e094b4632884a0a59f19f417152c5a2fa2e72953c28101f20bea94fc03f0a6d4a4e02f806704394a2e7d38896a5073c942b6527783aa10dc2b652659d9a3afa91cc73924723afa92fc59f0b5e139292dc5970441495e3c2832524a31f741ff4f438e763d0c12852459e0608f291ec59d24ed48be0348298a4471cc415683eaa43b0fb413886e506f5484634186b8a41b21fc44591ff97ca3e9a87fc65121fd444e0e69112a3f7088487ac05f013503ae07590f4a3f345f476051ef838e498a8f2ced11d7d478e2c485051fd147867698736a3b708d419f8eeea38f471c7605131822644c28e8c26f032e0dfa8e6c19d254d471e7818734a37313cc70c51b584de3efa8d0ced7015a40e28ccc3ff053e4a2c3ed4f1f9e3e19c28c8c18b033a006a8becef507fd45be20884e0a2d730e429d515b9da209428a7c0b7047945360368298a293104c806513d87be0f441bd51318222006a894c187003544861a086cc8e9b1d34632511b80420804447510386f60df4020827aa1ff165c39650fd867e006a6dcc5bb082236e429a50f58b7e092a84ac313212a0c5a86ec03f0945427601e9176a12b01a414d509184923b0c01d8fc2a1170c947864ee59dca362c72081271b7d41d60988d8aa0d70d041f5504d81fa0942825c4170dd2182a822c84b0f31410e13882e2a07741dc71f503984763b5c0338118a06f0fb41b091a0a05b00fc213501f803207b2806c4a321ea1262803c0630529400620884dc9ff309bc1714ff586c20faa7f9c8630db53f860d0824a9fb70fb42df80eb04960db41714fbd86460ffa607c5bd181d3eb615686609b4316446d04fa78fc60ff27ccc6cf0a753ce62c992929e330fc407582e49e1b38f4784c88b0fc60ffa747c3f507d5389e0d8821e9c1700f48814c4d87de31326e5c1c31d7d36e62d784dc9b53066c29d4da1882214ea6cfc5e11a8e0a441d54d558da21fba6a3c6fd0e02178269ec33d1c1534be1f78ec29a4b0fb4195827105520b8268fc68b0d1a178268dcbd924bd345601691fe9a2311246fd4d0d8c0a47e2605c5bd18152e4e2268b9296ef11bc5bb4b5b892a2d6a3d3c4530f4d342602a8ff8850f013c1434d058c2a4072680c231258933ee02792fc99ef116497f4cf380524b3a677c4632419336e018916a99af015c8454ccf88a6471a0f5c5f703d533263099198998b117c84e4cc188be389a65ec44d1b3d32e60088fe096631b9c5984b8f80e22e3a659c60f203932be2f39306905717d44154cab80a24c6a652c505253d1f0601087c0984704946114ca187de496a03bc01f00ed221e197888689cf11bc2734265805a099264ec05b22b5326602791cc992b00a48984c8f805e4032644c03f203d321602a903a82c308b40b04c8183ee40b25dbc595176d31d603491d096e701945b94c71806246e2636c05d243931a6232904298cb00bc7474c618c5a47ba105c20b25053156030922e98a30fc491e4c4d8b7a4912624c043229d311603791da9883016c8034c3d8c320bd432a868884bb08cc12e4b998c062e625b5c60516d530e6022911a986b123c89e4c3180e241aa616c0451fb5309e767888d0e723afc37681b10ad5305e1fe8ef52595304e7ad905705bd303e7618249015a3cda605d33f0c0609f4603c19f04952cc619e81a116612ffe43f888b1d9e22343f182510e760bd41ff4bf78f0a3b4c76092570e692fa60bb8ec097cb3b3c4468be19d7e2f761c8873897b3037c9434bd5904e17225bec0e1252d2dee5be8b7b0b712f461f78246962302940138b10979306e475f4bc58b922f065ff8738976f16742d38bb38dce49925d7c25b0b952eae0e783f507512e961898317015a49425d0c5bf04912e76060823c973300f416e827e89ab132426a85b8972b17fc9874b93804a17a444786130bd23f74012883d10763c9c7c0840d0aee) (ReplayFast.packedGroup 6 0x51dc29c54b9a96e16042bf8a6aa96f253c2be8948a96b3b8c1bc54b3a41a38f2970c3c725c152c600a800f01e94d969b2823ca2ff061c8bf54af8a564db2a3dc52906f93c0e7818e3ca8bf1e1411e80b707da0b941ef8bf69d972fdc11e83df1d95508e17a82509d5720a42e54dab96d644f26c2c06f0885360631a85e09ac31e0c3c28ecf1052094409685ca9ab7508c6ad8d61025e36026bdc03f0845358e6bd8eaa9abb36ac6ae8d63025e3612816c46d11b5244626c902c915f22bc453857b12213abe2c0857d09d626226e1cf3f0acd36fe6df947b1ac204d46e14ddda8be35ec09a8d629aff35fc535857514d935fe2be857914f135eea2f8ddc9af33abc6bc8d7b1afd52b62ec84429abb04940948d5ca95716bc2d08538a953083472554a79782172aa52c1930449528e0278efca36b0fb417091b505c952862cb84a0a93f4e047df48af8b0222ba058c0b107d552761ef833d21293f861f78fe0a8f311b48ee502f8a1240ba9aec34128f13a3e1198e8ea3a3081c4a44eb9a3223b0a759c3ed04de47449ae83789d5f3abc759844f1d7135ee2268d7a9d5f116c2338eaea8cb5194461549b8c061a02a4cd1d909c13e5e7cb8b7ea92f15fc57f5495a7023f0aa49c1b10ad922be2bc88aea2ff14348bf5491864a0c8c4d9548f8c6a19caa46c8851ba646caa45ce3d118917e62fc85fd06f552262fd8424a6bb0fb49ae4d67a8d2359aa43c3ef21fa46441be548583624a82a41c0c11325520606e801aa05f0cfc817522b8c0648aa8bfc33f22fd51fe1ef83d1275551f661c853ca8f736fc094812d1ad951e63708fbaa8ef063c00d519991b60c8c5245129807644a275dc31f23313ade75b8ebb08b635f220fc601083d40b6300902ca8eb00d4894809ca8e700d41c05471876a0ff26adc129024a356a720ce4128e236440918d6ca8e3049c0958d5aa8df01949e3c037013539066e18d81026235826dfcdbf278e3902950d2a11d7d51b606180bf13353fd61b48ff4a8d701642d95469a8d236440978d6ca8d304cc09a8d5aa0eb0f7c1e883809acf390483a8d66a8cf0ed4111535380ce01a49a95465864a27a2a31c8f5063e23aaa30d0fd07d5517e094812d1af93aa617a82f11d5150fea1f9440a8bb019c02f82209e133c2439a545b91860c8c4f54ba181c22e82a2cced31c79231e46389fb06462312463c31f064a231aa2bc5cb0f160942a2ac0ad006603c2a29c9f328a313b4461544fa0ee0942a26c61b1fdd2b0e27784ed1585512e2cf816aa8930c7c4a1544793d60c7c4f4544587762362a21c32312855106a1c88d4a87f0c941918a36a87b19bc77b543b86460c944a9501f802a407aa1cc31f11a53d0e4468ecf05520ca41f98f42a86f16f46285435802e003c0d653cd8dba4f32a19d17d259550c661c92811fca13829ffc7851da608f439b80b727fd50be77d8736a85b074c14783aea85706541254ca58b7a32922d2c0250b4950a6041879704d1509e2de82488b5b01b414e427f985a09fc30184dc822b04542d641e7822a079aa12c0e50322090aa11cd8b1ace048c6df537d80224df2a10c20f0475507e9e79318a83b00dc04b41158032005c08a541b852a401c036821aa81f16fc0c8940e9dbb3b749215419876e1eb493e54178dce494aa0ac033043503ae1f880eaa7db198c9f64c078b7a0fc40728c06a827170c808541187e64f8aa07c0e7048950360e7821ea8171bec37f8674a8130bbc3e746cb8c621b2aa03c29f0e8d3c6633e8f18a1af0ef486b8f06a80b4f5c3c653d3a7a63b02a01c019002e0462a00c41d008d4ffe33182e2a7fb4f5c1fe53fb88fa0262287c50f0d994fe69b5873aa7ef3b3c4468f4286673b0439a816d06654fd68978f0324f94fce1de93651e0d4fc69b18670a6d7224444b8fa7a7ae3e9a774c4590c423ba2899c6270bc10d461fa936a858f0d441634bab80ba44cc63643338d9e3b5217dc29f05f61d1c140833317550e6637b839924851d3e0b8817b0e9d48be95a81cf245e2eaa9f7c28f06214fb61548ef927d70b8401e93e98bfa09f29f3c6dd1f754f9601b827ca7c73b3c446923907be3d0a9f0cecf111a4f7e75f93dd8a9a1ce29edc70303ae41fc7229354a2df13cc8b753d9a73a16bc72353d78f0a3b4c9eacec106b21cd29e9c35b0e6944be0bf8ec09e031e14769823d1e021cda3e2c88d25d11e1e022912e86bb1e1c3e2835ca7a3017c08c53cf8026005c04b53cd8dc617829e5c03d00760de29e4c5a91dad4f1e0958d66a78b0a4c2f053c3801e069a9e0ce4b27214efe1be804106f54ef618b831300d23ee29ddc015001e03c29dccbe50f054ede0198e149e6b10740d18f34a69b0fdc9a653b58b7613942d7853ca7674dec04b93b1807213829d7c59709454d369a6811300c2095a9d6c71b27014eae9c8803706f14ea62d3825ea74f0abc06b9138a74b1bb487f53a3987213829d0c68301f20c529cfc5850a0a4e762088f349fa7077c7e9539b833a4e6613a837ea72f4a2c39d5395851e3f4c0338314a7270fbc7f081a124054e461bc937904f54b462cb92d0a71f4da439d538d867a1b9436f8d9e9f3f1cc47cf538b8a0a16142dd84110a694e2627486b8a70f077c0ec801aa70b4dfc0368310a70716ec76a43938e720e4c75f506b8e5e41aa9c0c03b007a0dfa9bfc3170622))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6ca7651858f0e476437395489fdf1e4c899844716822ccc3c391d91fde179c3738b4a9fdf1e4c59986091b022ca4a7f862d168e16ac2d187310b6a0fa43658b4f0c1a1e1c1a4844723b201148998b41230a2cec9a48fef1686213442586550f9a200435d8b4b1ee238b4597852916360e3c1df82051679461622391d90a2253fc3068787069211a459e852916961aec36d886525ad3fbea7f862d168e3d6c2588c3905664d248318b428f271cc41f385b50e5e0fa42d583dd0b460f8cab58467230a360436585e10c5a3fbc037806b00ca2c741d9831b162e2ca45a78793168d3fbeab58467230a3604223846308be3fbc594872f0e62178431685ab0b4616d41f486cb169e2cec59e83dd07c63d5458e83b3072a1adcab3cb4716520f9c1ee83132ace2caa7f7c72f0e621784316860d1b020f9c2da83e30b6200dca37809d04f60accab88fff212608640b5801b24f602d40a09141193e30645f58cdf0a823fbaab8c1211a4e34fc0a0814b1772331c651805517d955be849821906f94616ab5845f08c6119c201844707ba0f8c30387ab1676546c699803700ca02747ff9093043230645f592d319be320464f47ab8c0e180c2ec85e907ba0f8c1c19185009201bc0388065163a2ca459e8b4316962c5c30a9541168e195417c87ab169e1c5c1d495268f571aec1ca85d7051b1eac146556d87ce16d41ea946f16e602740a580b505ca006c8bf8276aad744cc6275569869202740f983e70b6a0f8c2d88141028e2ef45c080b500aa006ca3a815902d62fcc5888fff0a3234e2899c5fd2265559e1798a46aa831a8caa055278e5e18c4a9352d39e4a4b4c6185565809a07ec8ef55639e163192ab0c9810cde255aaafc0251b393606398872f1b0155766728e871aa2190c41e88431e4e1d7c63492df1a76156c610555b8a9210aa2adc55b2aa551ee8ec852b28f53f2e0288fcaaab33c8caabcf0b2a9955561bb8b98aaa71cbc31983a70e09554659d84691679553e31e92012a9155362f484672091552e66190c3202a34c4687920f176955262f285e71aa234cc9a48d20aa8f1cc4a8141b5836a1d0285ac63f216a53328e4cca7009e332c6a490150f521d7c85c8b810ff618248e48fb31a2d55166538ccb0e620f9c1ee8311177a1a3c87295438c5a345aaa0c73107ce0f74316920f06221a3aa9fc2b329fe18240278ccb0c5a3524a9f8b81239234ac09a8becaa7f53fc3168d490566013c665812f17d944ce398872f226554f601e82d52a7704ec7e155398bca223aa9bc01f00422d5298ac045262947de8fb8840aa6b32a47438d3b009e11bc77e4fb5908a3ed2a99c01f02620202a98c6151d2954bea3d91d8aa5b130c205552b8b2a4762a94cc9f192e326c9a48ca890f3013c43c51df88ce477a2d9c04f0e621cbca7f85e10bc6181ca94952d0b661c142ab952a8b6716cc615552b8c2a013c2d98641182230a460d952b107954b6a94872f183e353467e8d4b03f61c1401280830aae1d6c69c952b9e4e31a2a94c72f2a52353467e870508ca155c69c55298e5e11bc2338d0b19f2549e2ab8704aa4b116c2338cf0aa47179431e55219a72116c59e5519872a1544a8c551baa3633e422f8d26aa3f338422b8cdcaa3b15ac8a0551b88c611a467a551985e62b02a8bcc4b08d2311aa8ac6091891544e2ac878eaa231bfc2b3550f9886115c625550daa1a114c22f8cf0aa1b343c2268cf4aa17542c226845719f1542e689846319e154265c18d50aa0f310c02e8c32aa0b327c02e8d0eaa0718b4347518d89024632a80c62b0d1d53fe398872f0c121782a7ec5ed0a2e12f420351118e621cbc88885e10c1a18b489380791a0553ee6a790bd19fd4446301860729f618548888cb0a9f7407474a8d50a9f3184c30a8c9aa9ef34645c18d0ea9eb34ec5c18d26a9e730cc61b90c3173553c66518cc721862ee2a77cd1719fa113c5a054ed8bd2179c6834ee18c4232147708b14a9d70b0413454e9908a430aa73c05505e23e6aa72c05721a14f1e03193c69e4717a479154e38caa0b143384f9b8c2a3e6a84dc0352135096e2e4825b07f953863ee87e129bf1e1476987d929bb06bc39a54db804a17bc206426d805a17d413654d989264c02a14c2c12851532e87b854b0ba6160c36d8865102914fe03080350a7d1e5e3cb91b68f930e341df87c929963b7c41154cb8f961f244328edf2995535e2e986daa9ab321413c87670f493dce7b99040a9a7038427050b9803e42e2a68c0230101533e16a8c38a99b013c040509d85aa42727d8c6211f613c86261802b1e42425aa65c6db0ba641a2a64c5750b91531e3aa8ec0a51f4a3c1ff54c58296026aa61c16d0a7553062d785a10a6952fe2dd8534a787234c03d8940a76f005c9e141b7836e4a82929c5cb104e20a4417888d1da61f8c39c873507fa1bb436783b50e5947be19e83c124a53ce632584988a3f49f436c851e90df21bc37c4cf78b7a3ce265cc02319ed31861188cb8966305149db482b831247ba287c3ef16610f96016882a868f0d1c28743d380de318208bc3e5022e198c1e982e4a037017480d47a180ba1e827f8c22b1fe138860338e20a38b00c48e250d380ae434a532c1b114c9383e0338e0e87030fbc8c890fd070152f648e857b136152ee5ff8e3c9b6f36dc2e44d858ab23612a3bc6e70832) (q (ReplayFast.packedGroup 6 0xb9242cc06300c2305464d83dd07c608647b98cdc904315443c3803727d2201c02f806100c61e4c2238859104235340a3809f187e0f741f38311089a112c6658bbd194e34e41788219179920863c985510f0e00dc9f48859100e0184031814b104211346274821888e0f741f18cfd192e3044a8590311ee633622a8c3dd100e017c2d5806104be018c3c9844707ce0f8c2d88ba70aa2208460f8fef10b21c5434e83b30ae20c6c6718449176a327c60c912b1a61338e1f383dd063616ac12f8c97175a30448958d02983f4fc47ad4859aa1a2162410cba70f2620842fe86092a1a345a410c7930aa24cdc5d38037088e16d42d1827b05aa138c7ad8fef2a1a1c9468b4551900e017c3c98ba700c2018c1f383dd07c60c442a88fef2a1a307c5d88c9b182a32fc68b82f10e2a208260fc793174e1544a8687310e5e21645dcc5fd1753191c2f04551974e111c1ea83e318723d6c8ec8ba9013e066c60f855119861144663821923ad15464038063174e100c2238c3929fe3d6c5d4809f183e2ee48ec805f00c2338c2a84bb9993e114465182192a091546223809f07ba0f9c18885ab04be0f8c5cb8bb508a2114c5dc8c4f04321c542c4862307521542671c80707ba0f9c02f806306224c9260fc4470f26201c5d38c391eb62ea41ee83e700be018c1888d0f1762326c65f82f1178704b447b4ba987ce0f544434ba78f26111c1f383d519c6027c0a3814b18862e9c2268c3f18722e0c1724ba78f26201c02f806300c2338c223809f028e052c62183dd07ce0c44398872f07aa16ac2d88ba7183e303491685fd05ca17845c186250c4630442b8844b17521cac60d4ba79866310c1ee83e706221cc439785ab07c616c48c28bbd174e17f42f086250c460ecc2b88bc72a322f0a8c2c3dd07ce0c441ee85ab04be1cc439783e30b62313c2fe85e10c4a188c1d985712256315a671c3dd100e017c03080630f261cc41f3872f07c6338c5d88c9b182a461468b85fd0d6a17841888cbf0c4a0bc4410c3b31042348a8c2c80700c21e4c60a806319360f741f18f7319ba08648c24f73876a0e341d48a6299c7201c0f9834900c2018c6718457089a506c1da95051ee60f541f18c1b291a3042a82c3d507c6328c64b948d842a475a7b9c38d1ee5506e1ea83e3230a086410a8cd923af402c1be51858f26111c2d185b12a16547c8ec8e2f23ad338e67186b5189d338e40383dd00be16ac030825f00c61e4c1f383e30b620c448c28c4f0c4a188c1d98571078e2ea46688ba7192244ac6064ba987ba0f8c1d985ab04be15446049325172d15462a88ba31752338c5e34551a836324c65a8cad0aa20e4417a8ac0a83744ac6748d5719c715445324bcd983e329c1ee83e3179a338a8c2c3dd07ce201c02f806306220224398872f0bc217f4138943f19953aa668b885999fa11246954807888e00dc04d809d07ce16d41ea83e3100e2eac754956b10b21e1a754c5b507ce111c01b809b100e2eac00c809d0f260f541f18fef21260864754927b240609da754c037088e02743c985b507ce026c4038bab1fde08648498fff2a1a0484398872f07aa0f741f180b5027e04246a6948d27564de415985e11d5230fc2248c429d5334ac6618c9f2a0a188c5f68d3097574c040a080b4900f00dc223809d03e6026c3c9873107ce16d439783d50b560f742d183e30b62006c0ac8807230a55ac98081411a9a0d24a3a816b041e07249d5937926fe0b942f0941b1706542cab78d131a72331c5bd8cf91772328c3118ea9005602945d5556faade326c5ba8bb119e22f9c02a8519162155be2258b71175a325c65d8be3004e02941788baaaad7111c01b809d0f26168c2d88fef0f0e2ecc8ec554988d2114468b553f9a2634e422994f4a30b1e4c22385b50b464cdc0a5814509c63d6c7f7cfef230a344c2248d26a30b11742258d0e9fdf33c467a845119f135361f383d504ee09f430182e4900f3ffc849816a8f271e4c61f8447100e3fbca3783e707aa30e44438f5a90b3402cab748078f2644cc22387310b6a0fa42d585a3100e33f430487871eb647646c086cb194e3534a94923727e235148c285ed1a9614a442c8d38aa5344cc3048d81194e54fc61c53f18b6a168c91b94cf09c5461640391330f2633f4a7f862d1a9216ac2d187310b6a0fa430486cb1a9a3604653860d088e47643c393491a8a19548c28d3910b24fc46a5485986923dc41b78bf319c6080c42c53f18a220d248365185900e44cc3c98cfd0c12111ca7f862d1a924d246a286550b56168c39885b507d21b2c6a691d90a2218343c383490a52352c836c6bb1ebf1b6c4188862900f1e4c223846d08de461440348718df219548368870909b213435d8f5ea5af01c4673480788521cc42da83e90b56168c4038c390c121e1ca7f8f5b23b20acc6c086cb0692183431684b10a224b5c9f88d311a7e355c2948d530d761b6c4318edf20123d5461253f1a9fe183431e804f1eb612c461c82b3107a20ec4248edf20c610a49f88d2d246e552a9f8c5ab0b461cc42da83e90c121b2c9a48e871a7640247aa8c20a5af54a4656865527e2548a403ccf519f21c6c68392d7192e3c940388c31070a43e42a085571a06342c307863d0d76201a96bc615009e18f441d8edf05160e147aa952718220e5468551858f2610a4223918519f2) (ReplayFast.packedGroup 6 0x1cbc2d185b10a7a34cc3c98f748c3b10bc0dd802f02da15dc67185510b4616c430e86070a7a189430987eb1a66147478b47eb9b3a3c2c5ac46259a56352c25e851d14e1187621785ef037600bc2bb85510c3a184c31f8f17107a146428e8f271b3a189230ec42f0bde198c0dd802f0aee338c21485510e620f9c39783d51a5612f4533840b093a1f9c3f58037109609ec15990631a921a847d482e52a8a4654653442f837615dc2a8842f1a5a180c30e8d2b0c263c5c28c851d0c4b349c38d8d328c3b1cc43978ba8885f06ec0b6857708521544398872f085e4d9c31286071ab23de428c861d14d53de6398872f175234e26acc5b50b56168c2d8861310ee3de43e6cd3b267e2dea312c1bb02da10bc9b38577085215443128639093229ac28c851d1a8118960dd816d085e4d9c2bb8ce3085215443128bf30a3a29ac24c8f391ab110be0dd857719c61544217871b0f9a18945f9851d14d63ce46ac8d449e731cc4397933f0c061e4c5c0462582da0f542d180b7097e092c53889ab0a3a05fc0bb8d4b14ae252c1e386248f9b06ec38d85511ef23c8cab18bf2885f15442c88a68837715dc67185510b4616c42178f710f9a14d479c81bb097e42620ddcf39085e3dc42d885a30f9a14d42bb8ce30aa242dc0dd4b598c26449a0ddcf7117e606ec2888fef0b222d627f7cfef168655646a24fef8aa24cfc5898fef17012fce6a8933f171906ee2888f71008210a49f4819b22ae06ec5f9908f267e17cc6a841bba37a15442d583dd07c616c424b918f2126252438a857100be0eb4536825f14be06ec37b8c2aa11f17f42a88bf3267e382c5a18ccd00a200948248135211d455e2a890b7897a42662c88a6683df0b540a281ee9fdf555c85b4f7594d6145c3928d268f9b1f3479c4f4b87aa168c1b6821323ae06a40a282489e7315dc6234beb805654b23e6c42f17d612f425f87cd0d4a35662fe85510e621cbc5c28e0b199a178431486231952344670f8d4e97e715445898b85004a4cd45b48691026a2ce45c447cd897e12f43e68b591e962e0458980511a223c8a5acc53f16b11f3625e84bf17e601042bb84290932127410a8d590f9a392c5accf4b16b2016c79c47cd897e12f402087cd012e012479c8f4ba67e314a79cccbd17011f367b880410f99356602085a3247606a40d58c51279d2fce7b8857708521544925836d0c0648ec6a88b85264a126424e821723ae037c0d44beb8aee338c53747cd87aa168c0459487019e0922312cceb0e621cbc1ee83e30bfa17843148625075632c46ac838f14c110be2bb8ce3085215445f58bf914ce1f342178a710e522fbc24d85171c5e2fea3e6c57717d6168c2d885110a7a4d9c38f87cd17e52fe625e84bf17972fd499f8b548f9b184c3e68cc516a91f362f48551267e2fd425e8749a2ae4072217c57719c62fac3a4842f17de1c6c2bb8beb08521544398872f07aa0f8c5fd837d264a09f401b803d0bc22c6c24e8b5517e2188c5fc474987aa168c1f185b10c06181c9bc8bf517f614f425e8a710db2295a217c577085215441ea83e30ae64d9c21786070bfa4de45fd8499264910be2b984290e621cbc2d585b1085e159c5fe854914da187679c85e0885f18742a5842f1796188479f8bd68c3b15cc21487310e5e16ac2d8861d0ad23cfc5eb87491f622fcc3fd88430f611d26398872f0c4a178230eca6d0bc2189424c442f8e5e15042a58bcb1e7e2f5c02e842f20461fec1c288430e0a1ec43128bf28aef154430e8fef0c2615dc7b88c3f1eea21dc41d8f811b762f2c3a48bfd1e7e3ecc5eb47498c26556a2bbcfef0c2618742b986b10852154439785a30b6214d4a768f4b1a0e190441d88411dbe3e043e68dbb18221d2428d8be32a4a127c599932520a62c9c1a4836d1a1615042bb8cd926620efc2ec90988e93341c2b985b10b4614d42a883d507c629ac24f80372a4a2f8ca79874919b153ce1f383dd2a32438c0a0814b29e53d2e7f7861d172615cc2d885a30a6a184c2a88f4b0a2e14645a58bfb2a4a3dd4614883b1f0236ea7a5cfef0aa2184c7a58cbc8e930df41ac8a5a801308142a480090e915496030803707aa168c104941d1c96051c124551980c6438c1cf814102964dfc80350f783fe43daa82c3850a822d5a5e0c83b1f02541230ec61d09d22f042e255058c2632aaa46c0510042506e1008082a6633e04398872f0bc218cc7d98c96a64b29ac36c8a54a3af00dc1b68213279e06aa895c83d196518766258fef23ae18742a8912710763e04620932522561aac998941aa25744ac600541b8aa2449c41e85e91686461438d8b4aa6631874893883b1f0232aa992c69f18ad475e3588cfd19f218742a886ab0d3e33fc68185e5203a20f48c2871b1a0d461632a86bb0fdd3dfe1d58f7ea25700dc2498ffe9fdf1ac46274f8d8d5e314a7b9c14b013d35366a98f7117f12e9e5fa8f711aa121661f383d5174d1e4e32585e08aa321646a68787088e47642a88793179a40f46218b2108b2312a6a6c5510f26310c590844f187d338e2da85a309be4cfc26e4bcd87aa168c1f185b10dce4cc429c485990b2313a5dad525166e113459948598f261544410cc4308b62c82403cf8d1676116c68745518f26111c1f383d5006e201c2a893e904ee1e1c13e86031042345ca86950b10b2027c5d3c1470296))) (q (ReplayFast.packedGroup 6 0x314c99f8b5c897307bc00284e919c61cc41f3872f07ba351467e933f0c060b5c5c08d810bc2332c25f8ca70c5a352418983a185e6292a0f7c1ef0742313c61f803707ba0f8c25c8f250c3a21e60328481076202747ff82190759187625c80651b02181c7928635088a442c2d585b1218a37c225cc005097a198c2748ce30aa21cc439785a30b6212e435c862d0bc2181c30e8cb1161e21e46514b0f996201942d185b10902424c5eb853d22a11fae10c809c8e933534a7e461d8c2a18b42f287310c7e20f47938d9d000234dc7cd44b98d42315a1d0c1ef000a13a467185510e621cbc5a08b471666179431684bd0bc2181c5a583a1203a20f441d8f2710da3674a7e840700022cf46aa85d509722ca47cd82eb2a8d12e63168f2500e20e1422285410aae1be45a743a1968218445a78a670e22128a0f7c0050aa207bc5a08b330c1e0e8459584b9162635346da44b9800a2ccc25e868309d2338c2a883e707ba382ca9e85d90c0e2c5c5a584b915fa2cf42c5844500e22ca418d92fa874300143418663074107be3f585d9214a30fc2a880050fd6181c587861d0c1e12046948551000a1d2425c85b10b4614d425e85e5006e13a467183e310923c9c8318db5101e0acc5c68bfb04ee07bc0a28f4b194203ca25cc4b929f91d2600284bd0c1e17942a88d410e92183c2f286550aa232cc6aa883c961f1a0c33193888fd7187401b80050d06198c274827b0fd60b5435c47eb806e09ec15985e5000a15443f58b71098232cc9b190628fd700dc13d82b30c1e17940028551097a418c4248d288c3b00dc00286550cc6154467e85ef097a18746658b0f04f6382c15987eb17012c3e03285d90c0e441c6a5800519fa12f42748ce30b4616c469c88798a6a145c538461d8d0600141d0c4e904e30c7435c4005800a0024138861d1a2d09c68998c4f000b311c00282710d3e340a138c005188e09c41d045b380c245a21d0c00918860e8434f8b46874311f487d8c5684e30014623827100121a7c68e4271800a311c13885e50b66315c398862d0d1e0bac1d08551186621660278f9a8b67001462382710bca216423c87ab08f218e42a883dd07c633a443c8f4f25a60ea46128cad14be0e442d948798c6a18c465688791aad21660028c470aa22c3c30a86111ab23c9c32188430ebe21646708ca31a86559479f8c1a9ab315449894b0f84e215445878d4d9e4e34a641e901c961f09c42f285510c7e210c3af88590d3e34fa42cc551004a31a44078d2919f62c3c62c4005988e001442c4b0f8c0e3dc45874d2999b23384675880f1ee22f7a42cc6b7186d21061758b7e89733c9c8954005988e09c43318bb9000a00dc032847d28de050442c956d295a09ea002cc4717720c7430782710d0617942a883e707ba12e4599863f107621044218edf0ef63d1c3af8c19192e391431a8f2500e236041d08385088211143038cd908f215046838cf9211a081c5f18077000a01045b88c1102c62e9260cc2f316fd0e862d585b10c6a3c9403890c50742110422284790ad512e625c8551217a20ec428883d1e4e311c5dc860f04e21954a6d8c188973154485e883b10a2311c5dc860f04e2195425c8c198d12140617582f31c8a2ca225cc551188e09c485e883d1e4e009460e8bb9097220ec30786550bca1402587cd8117ad1406428868910620bac17985cb0a0239144148b0f0fa92ee60048c4284e3002413886ab1a312d663f494cc84e31544398872f226609c467e8d45267e180c3578b811b021784665802b194e18343168d4905e621ec5a0803700ca11f4a37956904f921ee097804f235109c634f82708f573d04aa042719f1a09c23a6d1591f0d09ce23e814b28dd09c643d827104e633343a68f0b16b109ce2a882731a9e4cfc915864517122d1c27984f7025e236a139c5510c1e42f441e88431e4e1d7c5ac8273004a00ac5a18b73170909ce5ac85e90aa21034139827b04ee17643038d5118ca3e1c5fa8d3b06da11e47a78ce50f562e9eab28c2084e715441ea85a3006e010401e827316862fd41258b8508f201dc0bb89a896b315449428645003a34a243dc55107ce0f7467f8d031976180c6c08c9706260bcc43d8a49009e11f459942718aa209c4a7d86031b0244423a6c5e90aa242ec668427184e21aac666427190763b7c41e8f270aa21cc42da83e90b56168c1388d4f267e180c5c48d810d9600ac6568d57201230947aa8d3f101e3e1c6a642739a762d0c4078b77174d09c6307883d1e4e17a42a8873107ce16d439783e907aa16ac2d182730c621b2c33a860704e20b946a88b7316862ddc8248d3b0a2211e4992427390763b7c3a683e70e5e0f542d583dd0b62391431a8f2500e2360433a82731e8211141728ba508f207742b5474d87ce0f5435582e519522dcc1798b7f16851916398949a8ba717a4632874d1e4e174c32247eb9e3e2faa3c9c139265d1876398872f17710b5e398860305ae1a022bbc68f1a0500260048c3e885f3e0476f90410dee3ec2004c57719c61544398872f085e18742fe80090c4b12f40ddc79314cd002630e85fd085e17bc0dd802f02da15dc2a88625001214449b3840d0e461f9c3f88cdf1f021d843f58b3b006e125c7ff87151832310469a47eb80a2506a004c72f0dd61c7c38487210692349c69a8cdf0a320022312c16d0e62) (q (ReplayFast.packedGroup 6 0x9dca6642d78c7200143048551004206ec99f8e8717ea3bf49258ce484ef15448b941bb800a18242a8801f2a6e492c31240d1800a53fc31587870aa22ca45a7805d1dfa2cbc1b78b4b22c232ba004c4e9000a53fc331800903761f340688277166e00140dd855129fe00243e680d116821794306842907662ca416b862b0c7e2d3c217883a87671f340028663037613a430487310e5e3ea435c40d18f9a001461c866307ce0f540dd82e529fe154443c8a4b0c5e203c0688bb11a2e32fc64d85e529cd034600294ff149618ac3178c390cc60f9c1ea81bb05ca21e43e68787008a15442d185b1101e0ecc07180d11eb647ac246808b28ed0ece1d990e30ab50ece1ee83e7062216ac1f185b104be15c41d98645091a299c5318b0f178604b417888cf1232070c6044b0f97462e5c1ca8bc694cf0f741f183b3198e324466a93391819292e33181bb0f9a4e22407c0050f0e01141f185b1101d21e60028c3908ee51bc0718f5a901f017c09c80ad1f72025c7b191130ff344a40b547cd800a30e433183e707aa06ec172800929fe18343c385512266188c31482d7091e30d48ec80e3013e066c5e64645960a2bbc9958a2685af2cdc5958b471652195417990511f6506ee00484e9000a18242a887310e5e307ca6793f105ae123c58984c103750b5e00284e927e247aca678c1f0f0e0f9c2da85a30b620b5c3228591094204fc04580b528ed191616b80050f0e13a49f891eb183e53fc022855107aa0f8c2c880a10942505c7b487010dfe3cc4a0f8c3b1802313c8148c328aef3da43c342d7800a13a49f891eb183e1e1c30487310b6a0fa42d585a30d9611cc2bb40098cc613a400294ff0f0e182439885b507d216ac2d1807500120b5c60f93f10c9247ac25080a10d963da2312cb8116ca2e44a518b6c85af13a400294ff05ae0014a7f864700ea13a42a884a114d1174e92590aa8aef3da4050c0050c1201142d185b101410ec6925853880130014a7f83b10c5618bc004847309161544394855b9876541c6198c5f1dfa313a1d8c005001211cc245807509d20ec49f88557a59a47aa1d8c005001213a424586630d71002633184e9000a53fc60f800905af44cc13bc62d0d710026002866309d2307ca7f8551001209dc31486b884ef315c6218c331c3e30da004c00529fe18bc31191d90b6a198c2748f5b295e307c2a88c4f18662f3c61b85e5004212e2002c00509d2002403a8bb9226609dc31a80711e8211142c584a284ef09dc5dc9133001200142a882d7076217942ab8cbb192e013c42c887d05d6551c6814557800a09dc2a88009177244cc16b83b12abe3c9c41e8d0518650ec667e8ccb194e00942f784bd026a0e865ac840a85af09dc5dc9133001200142a882d719fa329c01285ef097a013c20587f10ec202045dc9133001200142748ce3025604c45de953d17010b5e13b8009000a13a467185510e62179416b8c970c2a013c682885910760bac76f828b074213045b88e0b2a7a17645d68c990aed0e861c28bb92266002403a800509d2338c2a88a670946549c68586f70b1629ca16bc00504ee00242a8955f1e4e20f4682901d0c1e1a846564277977244cc004800509d2338c2a887310e5e0e8416b8cff1a8a009425f85e9170a09dc6a7862d0bc2181c6a883b11952185402784b9199a54f45df812b242d12e630a813521690ec616b872f0e622ee413b8d4f0c5a17843038d51001233fc01291331a8a00142a88071210a38346668bbf026a012c040875b0ebe3c9c4218c69195e34ec74387172ab909de16b8bb92266001427486830d720b5c67f8005177244cc6a2860f00120ec46548d810c0e35445bb8d3b00e23c9431a8e45074212fc5c2803d0aa20b5413b8445069215642ab918906da174a1d8c2d7000a0e8467f84bf170a2ee48998d450bd2002401284e919c6154402791ad10fa2efca9e8ccc85af0e845dc9133001200142748ce30aa21cbc99f860305ae191433a8d810c5a0ec425f8b8117122da45b285e90ff10ec65dc86031b0200142748ce305ae44cc004855119fa0ec465d8b23192d0e865dc800509d2338c1f383dd097233fc1d8860305ae1a0c6c08cbb06260e8464b44b989722ee48998009000a13a467185510e5e00942ad8d450c060b5c32286751e723604665860d0c5a329c6a4861d85e621ea2adc009004a01d45dc9133000a13a425c84a30aa217a47bd87f11e4e1d8441e855b217618722adc5e90aa2156c9048ca88ab72ee400485511b02181c6a88caf1d0e1c5c2ad8ba719c912e600284e919c6154453341e99e8232a2004c00509d2338c00485510e621cbc0f485fd226633c435286251a3107a60f48bb883df1ca468941e9800a07bc25c81e916862ccc99f861d1626183c66241e983d20ec430e8c528ba7174c5fc461d800a1cc4397933f0c061784306862d198a2e221d8c7310e5e33fc68186030c5a17820f4c00509d2338c2a881e919fe4cfc30182d70c8a2dc46c08cbb0566325c09982f31f3907a630780050aa217a41d8863b107a3c9c6da861d101e07a45f98f71179518762da85ab0b4616c43e641e98aa2183c00285e90c7620f47938db509d2338c7c3800118a64cfc30182d71b022da40f48b64876300dc00284e919c615441ee83e309020ec443c861d1ffe3c9425f8c0115da30cc1ca8c5e8c3b) (ReplayFast.packedGroup 6 0x217642e876f8ede04125d1c5f129d52e5e1608b1496ef0fdc9584b718b3a3b0a5b6c58f1fd52d661fb8ed696a70fb48f74b2b9e064b2a591c32b23012c3e3938e5094cf1b3c8e34a5b8f0a3b4c97a823c94971b3c0b691c6910b02dc440d2450e6d14762d7936c881f14742074865806643721cec5f128510e6e1ce839a8bab20f442488650ce2175436d4879865a3dba430ca5b134a05dc4a2483f80c641e2407c04b025611b404046cb809a1b2a3f6cedf1f02455414547cd80a2008c7d046cb804607ec0414625814a048c66b461d8a3a31941ac87ec8aef390c6b781291b8915c625f8b528ab717bc5f5442f885e39ec73784531cc5155e53685518aa238042a68e6c8aa3152c2a48e068a03056c44044e79eb6038c61c442f885e39c422b8e60885f11a42288e64876311248b1936e85af195443040a180621032004c045000a4bac8fa40058012311c16b80050f0e028426786e723d50b5e002878701421b3c61c83e707aa1b9c8f584d105ca0c7478440d1a2e6139a050c00501420344304924b0b4616c429c82d681a3001406882d7a3b213cc8f541bb8c661cb2068c6b7000a53fc0dd86330c56034424384890aa20b5c8e48b4085af0014068848929fe06ec319862b08e2154416b864310763b7c1d88c9b1a3a4bcc65f43b1800a53fc30685511f950b5e2ad8b368377001406884870f0e02847b440d1800a30e49a383e707aa182488c86b705c90286002878707aa0f8c39480a1090a51ea050c0d10012028469540d18e5200143c383d507c6122c81e952e8143002438d8d330bce1ca4004800529fe18343c386090aa20f541f186cf06fa54542958d0f1f122cec0288fcc801300143c38c39008a0f541f184e9014206ec004848d201614ac7ad8c1f06fa086404e809f00be038c0a9400980120b5c53b80d114c650bc92140d1800a53fc38080d085af0014a7f86ff01a30b5c0dd80d10c7215dc00242d78376028400286090b4616c471783b084ef0f0c7b441bb81a218e4274800518721824398872f23b247ac9f881bb1f5246e20ddc4e9000a47ac9f891d901a218e461c91b9000a47ac30480a11f12002461c81bb0cfa34ea0ddc0050c1202847c494ff0c5647ac0688639001230e453a81bb04ee3dc4925872c8377001430480a10ade47ac0048c390aa2146c0dd8e2f0cfa34646728ca920ca3a1a13bc67d17e906ee33e8d5081a3028400280d1091e313a068c0a1000a1e1c61c8f5b23b206ec1f383d504ee066c068427787aa0f8c373837c837700148ec8f5b0142182461c83e707aa16c4717924b21560864068c887013d028600480050c1203440dd924b04ee028416b91332a5248dc6a242d7800a53fc30685511a32345c5f3933f246e188c314802116ea32fc68e861d1935028613b80050c1206ec925878706de034400494ff0c1a30e415985510e621cbc0508d191a422f9c99f92370bce00845ba842f197e12e431e8c9b107e210c7d487bf0ebe347419392ef0f820bac5d88c15073e2212050c1bb09d2001416b8c1f27e211cc05091ea85af00143048d8118660014a7f878704ee18246c0842f0b56168c39885b507d21b2c0dd836f01a200243068551009e0b5c040875f1086553a13bc00501a2002461c82b329fe15445a18b37267e48dc899862d16262cac5a08b47026614047ce41bb81a20014a7f86090e6216d41f485ab07ba168c1f1827703762cdc5978d810d9618b459483ab07672d3c1c795668377034400294ff037618d462141bb84ee10bc068800518720acca7f81bb2a52345c65f8c9b0c46013c5f68d1c837709dc21780d100120014a7f860d0aa20ecc99f81bb16ea32fc66e8c9b003e21ec0278efd05e6348c3158d1c837718e4217800529fe183461c82b30c1201142a887310b6a0fa42d583dd0b460f8c365862d075618940dd8557196e33a430e8c928aaf155c6488cad0c863e7442182f50ebe2e8c03b92df03e60804a22820718122f5c65185591c1d155e0278efd19aa2fb46ab43b3800a30e415994ff1a323334654862d009e2fb46a7427781a2002427480050c121cc42da83e90b56168c60f92371a322d0c67291331b021b2c23995351a89034600484e9000a53fc21480d1183e533c9f8923723d62d0c5c2827717e2353a13bc6232599034621484e9000a53fc30487310e5e03443148fa904ee12840028c3909d238647ad427784ee10bc028800529fe0344398872f0c123ea431480090aa2155c1d98d4f267e2e24321801f25ed0ece2ab842f09d200142a883b316723dc4294953712221ae22abc0091a8a352499f8bf117010ece028800917e2333c2f38bf284ef10a4274800501a253fc31480091872155c5a140d180120014a7f855101a20ecc13b8ccd19964cfc3118b6917e2334213bc551000a53fc06883b3085200242748c3904ee188c6a285578cfa155c7ad427784ee00240028c390aa2387c6a78d490ca219f47ad43b387ce0f745958b291682188c1898b4705e6192456240d18aa203441d9855b96562ca470f8b46876700242a8805104ee45cc2178081003e0ecc99f8d11199910be00481350262333499f8b6887672da470f8b8884ef00246548cad267e2fc45b240d18c72002400294ff0aa218ac068805104ee32a4648933f026a06ec8f34277800a0144a7f862b00120b5c61b8551026a)))) (q (q (ReplayFast.packedGroup 6 0x2cb635b81e983d229a217cc2f900aa3e6a138c727189d07a639381e9165a332c3948d2b0b6a168c69c845d08d6552467e827116812cb65968bbc98af05148184bbd8b5616c4389872916c2546c693803908ae45eca8e8d0e965b07a459685b50b46114c234872916c2546c68982718072019404d90790d5a05141384b2d998611a45964b81800a17ac2f38c8696f34824320861119692d86aa8846d08de349a5aed4590fb92cb63948cc691d3543475441e983d2198c1da8ef68e9347b430a92d88ad7414462b8c4f23ba2d72138c4e30ad507a653487270e9207a4138905100ca0c74657872911d22902138c7270e9207a41388b2c91d30c7447482c12a9234ea596c039013a0864217456b8b4616c48a54271807216ac2d8917b013a086413891250e2615aa475c5ab07ba04e463741e9863a1d246578727000a07a421088eb165a388c63d8b2508da28f2596cb2d100e190c41e883b1eae3e040c080010046434459b4b3b8c2638a2596cd2b1a8a2d0468b81350be22c5e22a87cc91d7108418e8caf20ae1a4c4758d2b16822e0468b8bf11a9123ae4038a9c8843001421090570d2623ac7118b2518e62d845f88c8291d70afc5c08b7916262eec5ba4421863a001447488eb026a108463f8d4520c23462210c8eb026a34c401f8005058231ec63980511c2507a63a48727000a32b421088eb03d231ec1608d4491d7001459282c1168507a618e87270e9232b421088e9000a11b44758c7f0bd6008c25c81e891d70c74474846d000a17941608f4118c6539c35c920f173d23a666a8d2c8843001421088e91c462cec2f5802303023d5c41e863d0c224262474c31d195a23a490786b891d3108418e8caf195a23a47a08b17063a0f9c1ee831126462ca2474c31d08da04d447486b9241e0552210c8eb195a00143988c7b1a5635145a085f1026a008c134879910961efc19382eb084212c483195031a91108601f831d195e0f542108b2d177a01ac0568c0f01e92cb617582f11c8a329a475ccad063a32bc2da85a309c634c464f8d2b1a8a2d045c084c1026a23ac59686b8993f32b4698831d195e327c67a8f95162533d618e846d026a33d27cacd31063a04cc67a846d08d24192698c0051a623e8463f4d3185820afc5c24cf58d722cb44744c9f88520c740028e2316762de409791ed18fa1e541758edf19ea391464f4cf5809e552a656c31d195e0014398872f0c02415c3408693291e33d46568e2316762de46988c9f025e0bcc63e4cad863a0f9c1ee83131f2a00145948c63195a51e45b24f95800a18547ca8fc5164a320c5b0846d05e6007c43d4fc58bd60afc7e68b129f2b28f451b846d05e62d1a67ac00518f634ac5a08b811a92329c09a82bf1f2932be00283e707aa0b7c82b8c968e931c9c6278749000a1cc48468e2319ea00c43498d310c1e3f147e58caf09621a042ff8d330e9a423a7e2c0051c4633d4018831d07ce0f5415982df03021e647ab87bf107a42f4a86951b08ce2cec019806504323f1404c8c9f02420bcc19350998e2634d2847c7291a4d42363a48c3f0d26315c828860f08be17a43988caf1c5212c441e8f57162a0acc34085ff1f1a3162832c729167941460028c2e9f9b11b401184b89f8b00cc1f185b1107e018c70a917b02d649ea637c09928423f123a4c7270e9233f47e5800518de33fc16083e7063a0f541708a3c9f971ca4a8d47498b4616d426e831d0e4e00147e585ef0e3a182c7e690510e92388c66a803125b51d26828800508be3fbc64387490e5231da828c00507ce0c741ea82e10e621cbc63d8d2b058212f454d84490d72550c2f04fcd8e621cbc7e64fef8bde00c416092dc9f9734b46a2845f0e3a351400287310e5e182c6a88fcb1f9b18342f04fcb800a31fc018874d0e5234ea7d0c2c316c1353e5238a3b05e6001464182c11a9d3e360188f271eae028436c826a9eff18146c04f7b828e4cb27bcc12518f93dd61ab8a549eab0f741f186ed1efd3d3e11e87851ac24942768cfbd1da2413211bc3f305520cf477891db046e045c9e5801b26a64fba7a5c3df07a20de263ec2bf18f9335e0528cd69d7b034ca404eb581b243aa758d09b003636ce06781a494f3253c2bf857b14f1253e4a7857512a12c7e301930e81932c7c0644db19692000c7c94daf9b663ac46d884bd1b5d3ac626084c31d6136ce75e8db3097e3ad27a3c3c123113ce61da94109e430c941ff4f1f86761f3a785c3f5039e0f048d94f03855235c277ec10f25693bd627985989be338244144dc585520ca418b4bb99d9e223475f8bb90e7136a61de83fc9ae30fdc9204d598fc60fcc1fe83b527c535369518e3505ea36da6a5c5c316b134de32886b89a5338ec74482f91b91344606f82de99d317bc7904ce38ea61cda66ac0051c460b046614c9787ce325a668d14f02a532ee00282de996309f4170475185821d42657c5e900623c3a5acc10f16b132a6a17873a993302dc0a84c97800a0b82649cbb529dd3246161823c8b8f15ec2e38bc898a715ec0dc92a0984b13e404a8c1f865a05523c5c59d0a79171e3c585c6981b001489a4c0987ea073c8d94bf98dce16546d44bf389ca1abc26f4bed8b7e03841254bd78b7e4a325e6c44f1ae12f2e04a822497873bd47604bbf9e3a17325dcc1b10dda15b25d6c8291da649f25d3c4ed0b95) (q (ReplayFast.packedGroup 6 0x344c7ee883d1eae3ddc5f78ee3168d02863d583a90fd204545298cf91e82001463b80310bd61cbc68981eb1fba0d245c4883d1e4e3d5c0508b150a221bac2ff8d3b0582367466386b71a4d294e3d583a90fd2045458990510bd6294c66c8cf10c263f7441e883b10863d5c7c0875f1eee36ec65c8be3182214fc5994a53987617ac9108a53166e2e4c6908b3d006217ac3978f271eae028458a826b0a220d2437585ff1a320b046ce8cbf0d6e343a59bc5eb0e5e2cdc5a581eb1fba0d2441e8f271eae02846388b150a221bac2ff866f1685294e5298c42967b20f498387071a45294e8b892210bd61cbc30981eb1fba0d2441e883b1e4e3e040508dbb0a222d3c5fd8707167a1bac59885ff14a52d3e5948c00967b1cbc5fd8b550dd62fac2ff8bf49653058c104803516dd2c4e7a083a894a72fd45ed8bfd0c223fba3d5c3a90fd22cf408a87e907521eac36780050bce294c63b8b891e822c4a58ec60f17552c4e31c8d130c265484a9f92d91a26114c31c9521000a31dc2da85ab0b4616c47e4826716f62de45944a538f561b3c00285e708de115c2348f4118e62e4459b8d0f1706346434f8d1d0c1e548c41e8f571f92099c5ba82c1166232fa3d5c7ab19c2547c67584631b02181466c47ab9626294c58e845708d2118c3d58b4f16c22d946c094f72a152d9630285ff19fd2d8669995091a0d1eae231846908ae2d846c08b650c0a34cc3d58d5296cb546c3d58d0296c31cc4397950b1a4234743028fa8969f2c7422b80050c1e3d04a858d2118e63b8c5f395231eba3dda58ecd41163a2cf67a0950a96532cc46634b1d800a31dc2f587310e5e181477185e117de183458dd2d91eed2c4e237845b08ce35046898f7f19f1294e59e8b4b08ae118c59b8f7f16650ea63f48115000a0f9c1ea83e316e62d945b08a53163a0ea45a78b25167a2d2c2318b330c0a3b8c355911906f22c6c5a18b1305ce2ca25a7c00507ce16d41ea85ab0b460f8c2d8846f08ce31dc6a08cf90c0a3b8c355911906f22fbc69d82e716f62ca61aa82c514712c76670846f165d294e594846f19450ea600283e307aa1b3c1bd83dd16d22c9459e835708ae2d3c59b90af07522c741c68a5296d300141f183d50d9e0dec237845b18ee344c0118b89236e2da43ca90af1dbe369460d4ba9807647125b2c7e9022a00145b98c3b175231dc6518b651eaa2ec25d4c005164230cc617820717163d542f58c4318be42bc5d44b7396e61adc3f4951714d12dce3f48115000a0f541ee83e3178e2dcc29f83792a1e30bc6198c3b179e42bc1aa83ab25c6317a5b9c3dd07c60ea400283e707aa543ca8b8c01186e30cc61d8b730d560e3416f8d3114752f1e1ee811507c62f1c29f83a914be3004619838d18752f1e08a800507aa0f741f1837914aa15ac36787070e6a0eac4458a5f0fc62ef61db83fc97631c1c6a14bab9eae20f4a914ba9986651ac6004b919712115c5c24b8999c20d5c6a04a49949230ea5c2cd2106ae33725b4c3e307ba0eac6708ca325c6350a5a7cb4f165e0f741f18b2907564b8a5b2c00507c60f545a3c37b19c23dd46a04b41840e3ba23f4c7e9189d2cb61dd903a94930d5c62c48eb800a32dc633835719a51fa6398872f0c9a2ea22b5c0050ad631ac643835917a515ae7c5835706b62f7a138c0051a62319c5b482c51999083e0028c8b06aa2ff20f7cc950fd254ca0f4c8e915b90456138856b165a04540f4871d0e261ca45c0820f08de07bc6a18ca30f56184469f88451831083e39487130ad62cb408a81e9041e1eac5d5420f863a0f9c1ee8313041e29223a4c04f29a1083e18e83d5063e28f43558c96822b15ac59681e9022a1eac002871d0e262e044758b73041e2e4465a87491915083e5c080050c2218f441e820f1eae2d94631420f8c2201945c087ab107a20ec7ab8edf20121aac698820f168247b41348b89000240525a0c00519064614643420f800a308463f820f23da3dec5c248eb97022ca45a78b471696185435d863d107a1fbc355865516850456596856b063a07a408a8bbd0e3a1ca45c08b412a1653e4002803911d631cc64d863d107a20ec7ab8edf23da430c5ba8bb1028e13447e148ebaa1600e4a7c831d000a16d42d585a30b62115c63b8ca30c7a20f441d8f571dbe47b463694f116f60bac02f88ea96f3001463b82c116f12ef66578bbc96f353d4a854115965a15ac0f494f9000a16ac1ee85b10e3a1c4c3948b810ace2de441e883b1eae3b7c7c08c15169e32d46458d431a46430c636904123da36ec5e382eb070a2e4461581412342045260ac5b10b56159c62585b10b56159c0028b79107a20ec7ab8edf188231cc64d91ed218640245ba8bb1182a051c019805f041e0262620cf811dbe0c7462090db194653c460d8141041e38825b2d1ed16c9312e59b90db16792eae0028c2f18be310c62585eb20a6405c983456b8e522cb439381e90ad61c4c7a08b2103de16ac2d8856714da312c6218051000a2e4c2a4854b1916342c61587b90f3e2e442ec911896832d0459b41ef88de116c0f74b4188ae41922b5c713107e2d042b5809f0432317c6258bcf187e184443b456b863a018c9808b4107ce0f740a08bab1c8a3e8c2b58bbd8e52542a5d5c69f062d2cb65968c36968320fc03183e70b6a0f741f185b100724474a8c8bab1b9d) (ReplayFast.packedGroup 6 0x5667ad84ad098a132c2588c39056647643c381590a5606e4877902f1ec60124032805f1cc2363c6f38e011b82009c0ad80a5024e033439e8762837305647ad84c5099630e421082e9037239846c78d6b1cca04c423688db065e055a0dcd1d90a523d6c25584ad098a132c2d485af0f0e18247f39513224240bc2f08f63087601ac12c814f1c82227446d88c311c606e47018d6508da3812174d52b02b316bc7ad91d90f0e05641748ee703360dbc85542e98c120ba41f38e6302b235ac1d98f5b098a398423589488767080c1038de72496393a174c1591eb612b426291d90f0e1824174924b0336063c7b183b31cc635ac21791d11c9d0ece7ad84c5099601ac0a78e4111bd0ba68ec8f5b0b5e1e1c37390aa82b33d6c25584ad098a132426585af23b214443c38349008a18241f183b3013a006ca3a81f302b240bc8bf90ab0f1e1b846c78e67085e39946f385e1004e1834174901c8767018c03083b300ca38c47008e67085e40a473243e39eb6131426585af23b216ec022878716ce39846c783e300be15240938dc08a9300142db8b6722f238c42658d8f098a398c2d785bb0f0e182403083b300be38046e081ff014a3424734869d02a62ecc4554421a3b214a47ad84ab099216bc2888787069218241f387151cce39ac73691210bda1aec2f0860d0c4639a432a8f5e87cf3d6c25587870c12189c2f0935708790f8e5d9809c8767019472783ab9c5e174a1d4c14121e90c4e032910484e3179ca6b8e94841f04ac7c9411582c608342ac937700de3f441fa8c45022a0f0c7b341eb8082450a0f4c06d04a60e9479e41bb826a47a208ac52b041a376204cc52b1ec9021e04c8711010e29a408a87e90376026400283d507ba0f8c1d581e903d630cc107805f21260de45e78c2f18764be462f420f8c2a0014403920f041e11b466f8e231a6a17ac7da420f87c60f741d583b3165d07ae0dd8c33013204540dd87e914d2021c0f483e307ba0eac00283e707aa30ec61b8c5f071e1a7c355831305c2353a0f4c6b718661c6c61d8c590752311c035846d164204fc8c69083180232045e74087822a1fa40dd80990e362e043888c3318762e6c62f861500aa211404341bb822a07a40dd80990e3600141f183d506f215ac56e41e9822a026400283d507c643cc0f4871b06f507a608a87e9013207a4107871b1e8200146218c2f187e29240f5420f9e820f741f180430a5610942ec820f1eca005c0b1829d0e220eb2107c00503e6310c6178b8b164106ee0f481150fd202647a08639037620841ee83e300c6083c10890ef1ee623a20ddc005022a026438d81bb0842018c0f481150fd202647a0863907ba0f8c13888e921de083a138c0990e3600141f183d5022a0dec00283e707aa1aac1708063013253641388a38884307a408a87e901323d0431c800507aa0f8c4038c930e360dec2f18caf0ad623ac2958dff09ee50fa1d4cc4308a6311a0f4c1150fd202647a08639000a0f9c2da83d507c616c438d837b07520c0c21080631662424c05a856b0a921adc0f44549a1de00e46e7442187521fa47a086b70a910ea604c871b0fd23d04398872f0a960ea47d48421186d182e27f851e87531fa404c8711075204541ea871b170200141f1837b0c7a20f4793860b176a295462c8c3f0db255347c68b248c171fa431c811507ba0f5400283e301321c6c1bd871107ce168c2f1856b0a56010c6ff842524e6176435c909509a20eb412494a88bc71fa44108a548a970f7408a800507c6026438d87e90c721cc41f3872f0b62018c849854b062e178c877803902d641f46e645e387aa168c0318099212604542b5800507c60dec3f48f410c7216c429e85e30d5607a22f1c3d50b461fa431c800507ce16d417086b9260209c42728a8f15122a2c2028c3e8a971c6c3888fa90c5e4c341d690ef0d26182a210c639000a0f9c1ea86930d3e0b843058807084228f22a4c80714d10ea6308860f1aad083e6e983ad052902661d48f41013106ee5248c2e8143008c02680828133294c05087ab07521fa431c8115000a1cc42da872f0b56168c2d88099226e184c0dd820f0692152431985e1201e178c2b58fdd008620ec7c08dbb164e10c46028b250092015c3f283a702c608245cf91311e7915262d885b5000a16ac2d19137037631ac397872d0c0a3b8c3758bd30a2208146d38582841f0ea452980990b6216d400285ab0b4644dc0dd81150fd202843d5863907aa0f8c10786ed0ace2b84a5a872c841f0ea452980990b6216d400285ab0b4644dc0dd87e90f561cc43978c8b0c6617842f19114837700142a085490a96322caa98c048133045405087ab000a0f541f180991dc60de452a87e90bd604541d487ab0e5e1cc405080990c0a1784771863314a606ec10785492229083e66e835517cd06ee1078cec81331fa408a83a9014218e4398872f013218040dd85e0813304543f485eb0752294c3d586390132339468c8d510c263f741ab883d10763d5c7c0872d04d636ec0008c2108621504aa94099800a0f8c1ea811506f61fa42f583a914a602843d58b13170a15ac3098fdd008620f441d88431eae3e043af8fc91b7630ec1ab8cb9171a30a45a5806d02c6082400d8db301312c4e00283e307aa04541bd87ab14a9294e05087ab0fd2045400283d507c631dc67085eb1626))) (q (ReplayFast.packedGroup 6 0x1e543cc8edf0ece32146e4813900be366c15f80cd00161ddc0f9809c992f00542fd8ca7088e00e42128511192e39e42288e811efa3fb4805903d1c0e39547458def005a056c0fb8776992f005402e8c96994f321c00a4c979706470c7438d9b1f92325c3ca4ca39d0e1a447444c9f8d4e3a1a64bcedf202a322e34d8e88802b017474285eb193e00546b9802309722eac64b8e78802b3a1464f8c8b1cf200548f6915f0f29327e7428621088e116c229844d1ae639e472f8c7f002a00e404d91ed00be1e546e48edf190900567428d9b192e111c22d844d08ae35cc72f8e8118fe00cc268809b002a4eec8f885bd07e214ac7614c979b36188402e8c971ae6008c64d8edf1b462dfc6e482eb027a02b408c80671c0e1fb480d8082993717ac41d863e992f17ac8ae8c939dbe46548618dc8991718848728dc9190e3a142f58cc9167e20ec8ca8d9a990f387c34c8e8899071a447434c7f8c42051c0a08d9b1b920afc0148c8529aa3b843d184b11cbe3d5c61a81811d0931ee5a891711d161c7c7404c778c42017459487a30fea0a2ca828fb08aaf429c8b38e6d18ee3fb4740856d0aad31de7038e8d1ca931ce0328c6f88ee026a635c13518cf1d247d292f298c7183c09a846d1672475431f8e6d009a210c703875f0b6e02146f78c59840643542ac8e80989f04fc43bc6131e4621dc41d8def1f0216cc6dd8e06989707bc2d28c479b3616dc6f74c43840607f46f785b71c0d310637e8345075930fe1958ef88ad7096412b859d0ad514862118425099a131429085b89877154c2cc4c378a562442619c465216530a6009800f03d925160ad839103ee07123f4c03721d91f9626085f11f924114a71443ba4fa267a11ac23524f6045a077c3f306520aa4188828f18521f946e280ef0d0610ec1a892b518661fa49fc8944986752f46db47e9a7e629742bd8db6887727d411583f306520aa4188828f0fd230a43f28dc50d0630cc932873b247206c444888950fb621fc1d6879107fe1bb43818251136236f45e287370af210ea619c32907e60aa41888dc5051e1fa4341838524ca1cec91c889526d61e0c3ed8791047a3b041fe8251014a056c01381f7077e014c8674c2f85c630ae3c384e098530fcc19482a906223714397873117ce19ec7d447e987e60f3c1a1834524f61fa2077c3ed01dd30860b694c7111110ee21d87d58a8e1f5260dc7db0fba3b3c3c28ebf03f23b0260cc4f729a52f3e1e18bce968b16ec5a242d1800a0b4260ac00523e907ae00281ea982308cc777440f805e103a602c5e520c5117622e94fc9803013c85c4bfd8c1e548a5fdc00523812fe600290e097eb00148a14b85865e2e12597c3c5165d16ce01a85b28033004c00c4bef892e43ca1adc45329c909b61ad826c97d700148bc45fd8bfa4f925f3c3d5192d2f8e33b8fac97bf11f487d42fb863e0bea5edc04f24252f4e1f98d9e881300bc2044bcf87e64e32532c28114c92f1e0cb8eb297870fbc75c4bb587ae52725d9c005206d2ec61e192e6975700a490d42ff800a0bfa5cfc59517652e6e0028ff4972b0f1ca0b4b93868a1b32075c19501d52e46a0889a2971b0aa478c4b89a5c230e45fc4b8581c64b3a5c0c3f11a212cd612882f50e7509a60148b3504d1016602c90151d1240247414b7b9c720ffc093915a96f30f149ed46eb8af21722200c7e3063a1002357c3ff0dd63c22173c2e70d5e0b7a38bc31d07fd1c2e38b870b06fd1bae36787dd0dd60dfa5bac8530d112dce3c28f0696d32c946c482c11b152d9615f8cda96c34dc41fe4b5584a24e8439d4b4f87fa4d943ed87e1016e3b3c3ec82510b9603e45a5c4e902a12d1e2bf85c885df22343e782ef0e752d1627990009687117c7874b3d83620e6259bd27d16673bb46d44b2f83ae41fa1fcc74707f12c9e1aa8f77040a3c42592c2c50586386a3f2c3f305520c5c11883f107d60d0c1a287e516430354072801a963f0c5c9878310962744c418b40ef867a08dc3978005192e2e541bd4015802a003c0774b11a0ee3afa547cbf91eb64b82529c33d07820df2524c31f286528f62bc88eb89de1732474c4ed1c71238e1fb810f04ad0fee18f83fa8033006400b9486904315ec2e44807a4d60ffa05fc0bf24ae08f23f2c2a90fc91fa61548dc506521f961888ef9163e0b7a3d5c3c7043d1df642e86888e7b1f143ed471597860ff2388c7851da60cca375c16d1c111b867678ebe8d8f1e147698ec11de61cd2319c46103dd18461cf900685b7008c027931f05150b4616882db07d5178e011813508aa3e4217ec2fd18d9024e049808d0035177e38181d726a91776015840c8743009423083a08ba70b0c06645b7815a00ec76c45b588ca472a2d8ced70ad70f3412445638bba0f0c19e85df0bb2367a2a5c65d0d011526016863f1e2e20f40bc8f2a8a5f012c5a2443f80d610fa26ad0c31f4a4892264c6c70a5e1baa257ce791b9204ac6b9444182be0e2419d877d038910ee32b80ab025a12d427887c3101110867608b1104790e6e0e481d31d790a5e317830507360a5a20fc13d1f850f9e22a921e87c711849b743b98c2a013c2f5802307c60a2c1f380830772462c90443e78bd63f3a1f1c615076717ac87442d985b254ea1b7c441087e17742b1855f09aa108c20f8011095e14ba174c04f24261d220dcc32d0629) (q (ReplayFast.packedGroup 6 0x3724025807500e6381c037806d1cda38ec22c82e9095e466c7d942e9a3861a6c6cd919f1d1101ce6f78e810406008409d80750362087403a8e8105d201cc23a89490d6a11ac73c42e99b92012c03a80710d6a39b42a884af08b2422209dcdef0276019c02f806b00d2381c6b98e6d1c7600841f08264827704ec132c7251d0104ee7898e6d027638ac1328d7318ba2fec71d8def0406008422c904684cb31745fd8e3b008a2d9c2478141075239b47268e7908a22d9c6438e6c827737bc09d8e3b20ba39341748e792386469c2438d9b1cda0ecc740807d1ae600e41d4407d857e00b4097820300a2345403e8e8b0eb63d5c13287211ca90ece01683b285d337bc09d8e3b005a0ba474083b390be35cc314829b0e3e1cac1c28e8b1caa0ecc91342e99bde04ec71d82e920ba393431387671ff635ca3b3c13508d6236a313cdef20ba39340168447091e11d46b98e6d026a2ce41cece0d1d110ba682e8e4d005a04841748e810c4e111c24784751ae639b4101805116720e746514627a0ba0ba47408e4d04c2189c6b98b67027230d47368d9b170a114415f8a9c8c4f0484274802d00ea11ac1018157010a415c3ad8e871eae2e8a174c12109d23934245885f1ae6055c82b91bb1d0e39b42f882c1162d04ee0058e4d0c4e39b423a920f234e3a2473c82e90276366c3f286a98d523a1a313c00b1c9a00b426b85578d6a39e226bc00b1c9a05046b982e908aa048409d87491672366c3ad8e891eae1a447e48e8689a7002c72681411ae6008c2fd800f00ce01ac7038e6d07c23a04245903d205610946f78e8b0a2207d40ad877689973ecc73644039e2639b21d9c20704023a0481e8dee85d3002c72680551d0a05046b980230766122c74082e9009e100c3ac9533010610166218d9a8807002c72680551d0a05046b983b308ea39b4174915e87670154742800b1c9a05046b982e90046013c2fd8c5d18be236c0988d9b007e02b426b84250846006c26585090b7237f482c8e6d1c3a1d643ca808318863a0481e85291bde0f9474542e9888e11542358e6d1d02483c82c8ff7207a1cac74485411c0e37bca268e548283017c09f8ea080ab002c72680551b3600fc09d81411ae6017c174844701350ba602f800b1c9a04ec01f86150bd618fc41d919518de39b20a0c0551b36002c726813b015a322474385eb01f2316c011846d1a0a216441e883b05d63d5c76f818104d60aec3b987a71cda01ac7e3405581f2002c62d80551ae6013c23681310fbe0ba202ac0551cda01742f58ccf1d12002c3508e4c80ab00e40058e4d027e017c637401588ee162421f400b801639b400a8d7300aa397c5b38e85028237248cb8e8905e60ecc090813918fa366a1d9c0551cbe00546b9800b1cda00e46394141802a35cc0058e6d00aa397c5b38e85028239e423b82f121863de409687a51b361efc82b832707430b047434141802a35cc0058e6d00aa397c5b38e850c2a17ac0a094e91b91050600a8d73001639b402a8e5f007211dc1d44055802a35cc02a8dc9076639e40a083a0876701546e480151ae6002c73683b31d12483c22384830ae23a146cd86151d210ece02a8dc9002a35cc0058e6d0c360ecc2b88d9b006604e47488e850906155a1d9c00b1cda00546b98065088e117c7a88e84874301546e48031002a35cc0058e6d234e2f7c7428e89074206043ca8f571dbe20f402c90bd1c0e118c8c68e8087430acc16082bf1d0e366c269945480ab002c73680151ae601941d08d9b00660154090812d1d3639e202ac0151ae600c40058e6d00ca015473c8cc121023a1202ac0151ae60e846cd805505e203e4201800b1cda019418e828108fa2f7c7bd81471d120c5480a88f30f463d5c5d18b151d0e0acc26988f501e6101447c8ca522810e8602a85f7002a35cc0058e6d057e48c409280a50f2a09a476f84bf202a39e45ef8e88802b002c73680230766397c3138e850742118473c91a7002a37221d0c6271d0a0ecc72f85f70046002c73680151b92469c73c813518d60e8474484bd1905005609480148c4f0ecc72f85f70046013c30a84671fde21f425c85619d0e3a2434a8e788767008c027800b1cda0ecc74285eb0c2a158480a90c31d123724907844708e212e473c456180461e8c76f8f57193647b45d184471b36415c74343b38046013c0058e6d08ea0ecc2b08dc905e214bc3ad87591eae3b7c5d182891d0e173c82b91931b3515860058e6d234e483c73c8c6b1d110ece0058e6d08ea17ec313804f076637248d3920f1cf23a2409a846b202a3a043d48c491b0a1d7c6f787c11c0d0ece03a831d04c203e409483b31d0211ac73c91c31b36053415f86a705c6234a1d9c00b1cda11d431380231b0a381c143872b1ca90056178801517463a1c1d98e850d221a9c7448e7908c2319a1d9c61508ce0ecc5bf4015809e1e543ce8edf0ebe4054861852f1d123a14230869b1cf1002e00a8ca7001635cc0118455089e116473c8e5f1d02470c81e8d9b1bde04bc3958d731caa080434d85611d11002e6538447002a188402e800b1cbe00c4224844b1cf23a0463f8fed1caa1d9c3d18f57236e321638f8e8a8ecf0a24642906905d63724703805f21ce3df2005cca7088e00543108039186a17ec21284b10a22325c0908c7f1cf21144740900b207a3a2c6f7802d07ca) (ReplayFast.packedGroup 6 0xc742829b05e2122473c80151cda3a0422b861300fa38ac304804505e638bc13d8e8b0566179c31d883b1f02327470390e302423e74175861106d33ecc71d42f180060a6c03e8e2b0c1201148ec8f5b05e20eac179cf6904f90bc603e8e2b23b2144400a8e6d00063a1474084570012372414d805f0c1201142918e8b0bce1cb48bd827d013a381c1a481f32995005614d807d1c5618240048dc900063a146f7919708ee15bc7448f5b05e239e400a8e8108d2450474085110a8214141d58e55040a3d2403c40158c1215bc23b805f008a005404e42f188ee01141d4429b80fa38ac0048dc900063a146f78c5d18be35cc010829b05e239b4179844708da11bc8ec8f5b1cf23a0429384c50aa610fa179ce3b1ae63a141b4836f05e618b474443699ae638ec02783691d090bc66b9829b1c76013c0018e851bde008422d82f106d339e409a91e685e3000c742845b053638ec0278def004201f47158369073a3a1c6829035108604bc178439d9bde008402280031d0a4c0c9998e8086d3000c74280091b9201f47158def00420a6c71d82f31d12179434a8e8685e71854027804505e621f443d85e51b363a1c26c82dd083d0a6e0018e851bde008403e8e2b06d23a1c2f2839d1d12183c14d8e6d08b640d4028863f026a04bc4218e7905e3366c3af920b21923a0214dc0031d0a0e74744860f06d23a1c2f280091b9237bc31a82f106de18fc73c88430ebe0a6a1cec0091c1a37221b7c47107050da60048dc9073a000c742807d1c560da43af884306de480473c43af8a5247621b7c7bd268d0da60018e8500fa38ac0228def053639e49a49347260639b42238e8100a2432214dc02108da04d459c87c1010a39b462c8e0680fb00246e480031d0a37bc016800b0bd638ec03e8d7306de3a1c300829b107a3d5c8f681811b360acc01f84d9083e152c73c8c631d110a6e6b98e8506d20a6c7364369801638ec1b48e8486df35cc0058e3b1d0a00b45d18f57107a0a6c73683698c6a0bc4714860f07390bc622383828537116c59d407d801638ec742807d1eae20f414d82f11cd90a6e034917480fb47b40c08ba31b360acc74384d91ff900260018e85001238ac2f5807d053635cc23b84891cda39e41ad901719910a6e03e8447001238ac0018e851bde00b402581290a5e1ee414d875b0ebe366c7438f571086180426c81810566152c744860f1c5101f60048e2b001638ec6f7802d00fa3a1c5d18f57107a000c742813b05e317ac309863c8537000c74280091c5637bc0168ba30f3a1d7c0058e3b0a5e1f04830846f1c0e39b46228e8080fb0024715800b1c76000c7428def005a01f417a8e890c5e0bac2f5860120ae366c09280a5057e09a42589235084501f60058e3b1ef2366c03e813b9e8239b203ec6130bd6415c74392d91745002607c80031d0a37bc304807d0002009c0108d9b1ae6002471d82f121861ea476f87fb107604ec736835b1cf2122488c40098c12011407c831d18ba018c004933f181a39b4743862f1d1230f41b4885b088e1fec868407d8c12011407c831d00063a1462e807d1ae60a6c0318009181a39b431780571d120da422390d1169a1fdc6cd8855267e30f474343699eb64f1c27384f702a50a6e03e8d730c1203e40018e851c760bc486187a30f523b7c3b287fb107604ec736835b1cf212245c18f5b22323a1c2588d9b024a02942e9413b80063a1471d86150c12011418e8c5d18be15bc189806508ee18b47ad8e89062a04ec14d863d17fa179c743836f1d150a6e72a8e3b00063a146f78e07075e07dc1c68c8112c63a2c805821e827701948bd827b04fa51bc8178fb706d2221a03ec609008a000c7428def18ba317c0948073040207d41018e551c0e3a0403e8e3b21861ea43af880f299a39e4223845b0a4239b42aa878e80fb0e7c862806d052a0a6c73682eb0c1a116c6d8407380e6111c03e8e6d08e206ec73c407d80e6111c91287591f0204a481a919d06b61582039d2250eb23e0426a8e3b02523d6c7a08e6d206a0d6c74384cf1cf1000e6f7813b1b9201cc72680031cda11d45b38d73004204a48dd8e3b001638ac0228f1323b201bc2888e0703ea056c3e0875b0eea437c9f4400380e6393409d8dc90bf637bc0018e792386121c6cd8027091638ec22a8c3508463d6c6b9800f1c560ecc03e8e8088ab470c6cd80a5024a12c426784551d0d122e8e18d9b014a0494243800b1c564d1c7ad8e87096211562e9876310a21a6c61e8e8880071a6400144039096219a001c0731c9a04ec6e4812d1bde3a242018447091e122c6f08d731d02000c101919c880704ec03984e91c9a3724096840308aa00e461a885f1c2a054c70a80630c524c3404e83c50736087a22acdc91c9a04b42748d7302aa115448644039b92393474482f51c760c5400588f71c5605540a9848f09cd01ce392807285d34674744420f88aa083a039c13b1b9237bc74080731ae62d9c01c848f0d3a39b474480570c320b5c8e1814b1b36026c01380a500c2381c2a8815b1e650b5e6e48b671cda123c34e8e891cf2114482a87f710aa0b5c6cd812719ae2434694806310f10b5e744905716623a1c69482d680e73a0409d8def0042080c03986b51b9201d473c84af08d6100c025807f0eb23e047d9919d1c7640cc74440739bde3a0410180210276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6c052802912921fd40da902280131824925400380fa39b402281591c0e016c0c080211caa002472680031d0a37bc00a8e8b223632046b98e3b00723a7470a8e890296333c73c4015808a01f473680211caa00540018e851bde402c2948d7323b2116ca4693211c55011603e8e6d008a008472a801500063a146f78447091a35cca46875f10863a5438d8e8a82b305640c0c01500063a142f585e71c560ebc745415980fa39b40108e55002a000c7428def223643bc6b9407d8042395400a80031d0a37bc62e847300fa38ac60a91d91c7614a47458c810137544c703407d808a008472a80031d0a37bc2f58b1a808b008472a8015001239340018e851bde317430986150c1e39b471d8e8908e630546228c311d3a0c147158e070a8235cc7978f77009a07d40ad8385059500860048e4d00063a14010802d8c2603447364021802a002472680031d0a37bc62e8c5f005a38ec04d8d7300fa008471580450c120b4c60a82ff1c1609ec736806900da366c166845b1b92381c14b812303ea0ba204dc039091a0864876407d802a01f43918e8a80fb0024726802d1c7600540018e851bde0f943ca877b05fa026c223845b1cda43147928c3120be381a016cdef00fa38ac0ac81811ae6013c0168011001e00fc6cd82f31d160f943ca879d1dbe1d7c144874921960bac09081191b910bce3918014805b01f471580031d0a05640c08d73009e37bc01680150012316c1798d9b05fa3a2c3028529084a11cc2428e6d1cf22fc41078bdb2a650bf60018e850bd60bf46f742f380fa38ac0018e8502b206046b985eb1bde0bcc74582fd90d60f92179c0031d0a37bc01680150c0a14a4213842509a211cc73c8e6d04a701541078dc8830337bc01680150012393401c848d2016440410c90ef013a315c7458dc91c0e01246cd83e5014a14020acc07d1c5600540048e4d00063a140ac809b9ae600e404d4159888e000c7428281002a0024726804f08b611b47368e7902b20044007803f19ce366c0c087951dbe0a2417591a51a51060600a8def07ca3f2474588251d0d056600a80091c9a317462f91ab1d0e056415982c51b36446426881490bb247c49dd84c70a4e154c2214159a3563a1c0018e851bde00b414080091c9a06043ca87991dbe212c14486a31d1234a4602836f09621764211407d802a002472680031d0a37bc62e8c5f008a1824705827b1b360acc013807d088e47647ad85270962026c6b9845b1cda05642a9843f1b92544c09180a51c0e1f0499480cc8137111c10c809d1ee6019473c84531cd901f60048e4d008a182413d8c5d04fa2ecc7058d9b1c5a3a2c00a80031d0a37bc03e8d73091a0cbc818407d8bce013c0138641221a20ec42183851dbe1d7c14480830102432c17581f303ea04846e48e0704a6079a00ac0091c9a000c7428def18ba3a0400a8d7308de01f4736809b1caa03441798e2b008a38b460a8e8b1c76179c86c42f380063a140048e4d00fa39b40688e81002a35cc2378def0bd60bcc86c8e3a85e7000c74280151ae617ac0048e4d00fa39b404d8e5501a237bc740820308de00848628e07043a2524722804d08e20c0c178c4af23a9034630a860f1c763a240389084813701f473680031d0a3a0400a8d7308de00247268def013638ac1dc907b164e38ec30783851d120c14797409b80063a1474080151ae601f4736846f1bde317460a80d11c7501f66f78e81002a35cc0018e8508de014403e8e55219a523203ec0031d0a37bc74080151ae6080c010807d1c5601147168e8b0bce223a03ec2031715005674080151c56026c73680031d0a184c03e85eb1bde41ec72a901900063a143098039001239346dd8e0722f6438c244813f1cf207e61ad8dc881373a0400a8e2b1bde000c74280091c9a00e403e84770136395483d860d0625026e032809b028a366c09f8dc9014a02742f5802d22f6381c0ad805303f10a6e7a08e3a83f30f143a08f25107a482471d407d8072002472680031d0a111c22b84691cda39e403294c4802b3a040048e4d00063a1400a845708d239b41398e78802b3a040048e4d002a39b4139847703f100560048e4d266e3a1c3048e0b1b36005401c827d069209ec15980031d0a17946f7861300fa39e414d8e551c5e3a2c28d85d51d290a6e30985e518b618ec41e883b10923b7c7c0867120c60d6c32c8e891b92383471d9041070e0bf20fcc0091c9a4cdc01c860904fa382c8ec8f5b0b76138c37394aa80fb000c74286130c1200247268e0b1b3600e46f7848902960ea404d8dc900c2434c7034015896213047ad84891cf100260018e85002a39b430981f90a82002474084570c3e10aa004c1f90012372414d805f00fa38ac3048045091a3e242c4809c83f30054736829b00fa38ac02280091b92000c74281f9091a0ea473c845300063a1414d81f920163a2c2f380151cda184c31f807d1c56182414d81f91f12144424680091b92017c0228def107a1dd413e809d013643bc1a481f30272381c6cd815b004e060a0fcc015053601f47158609008a00246e4800305e2122473c82f323d63a147368e8108ae184c6f783671c0e154464e81f90ff6210c74a8e8b1c5e087c4a8436784fa09ec02f8c5d18be0e7487183ed063a1cb436f8367237219f468f8f290163046412980b0873b3a0404a8a7885e7) (q (ReplayFast.packedGroup 6 0x1824010924b23d601b472a851121ee381a022c055001238ec01480150c7201d40018e790942011429591eb1c5501560048e3b005239b400a844700ea000c20980551cf201147158021249601a40368e551b9212bc703835b1f1e4b7a022c0091c7600a473686130046083c6e48069008a2eec7264055802a111c001848509a2133c7408d9b1d0e01547158cf303e607f403c8e0680ab13342688015090a104c20880091c7601d400180430042492c00b806d0446220c0d34009802a01542098073000600249258e2a801300243af88430c2a00542238e2880ab00243af8843002a111c0018b6b2a623a2a004c04f002a111c03a8003001238ac0118749010607cc02a848508e23a0473681fd1c0e01e45b58e8b1bf620b203cc1630086104426884cd1106392a02ace7900aa12ba004c0730012000a039c615002a111c0018e5500e60ee47268e2b00fa01e46cd82d5185a0c6474585e71d2a51ac41d8e071f0216dc08a84d1029247ac62680f2822b111c03a84af1f660214736820708e63a0203ec615002a111c00187590ebe3b7c4218da51d2a381c745816316d60c64762931480f3007c02784472a6633ec0c04073802a111c72a800300f2366c0398e3b0c2a0ee46008e2b0ebe3dc403e4073803e005422380291cda01443dc8e2b004201a40368dc91c0e07ec0394079802a111c001811500f200a60388028822b395471d83b91c563dc474585e728d6539c70385b71b9101e67368e5500f20084034806d1b92381c09481fb022a056474040799cda395403c8e890c26005471580231c1a3724094820f022a060673c84851d0100860228e4d005239b40288613002a111c0018609249639540108d9b003e04bc81a80811d0e1d7c4218e951d162dac33e8318804339b43098075002a111c31c80211c0e07ec0ac8e810942134487b851123d505663098015088e000c2428c371cf23a1c63c83e68043000c02181630b6e006c6e48129022a3a04295820d004247aa08ace6d0c2601d400a84470c72000c2b9820709420214268875f16d601f64218e951d1501e63098015088e000c03e8e81040e01e441d88431f021d7c6dd905500ee381c0248dc8808b01148428e88808b00a4736861300ea005422386390006010c62e807d1d0212840228e5505fe38ac08a8d9b02b2381c0fe8dbb1f1e02820acc0030086058c105839f052a0bac89886251b91045603e8e81002a111c00184d116d63a2c4168b8b1076310c7c08099a0aa372203ec051002a000c29584851cf2333c5f885e51b36244474340458006081c5c58e2b0c12382c9a08d9b1d0e007ca9c4029802a111c62e84711cf200a4744860f008a393460a8e2b004638a4421875f101e37241818e44809316dc6cd4045802a11c473c802908e63a0431a8447063a06ec0018043040e07f472a8e0702c6082c1cf801b1faa0a7489892ba805300542388e7908e63a0431a8447000600a472a90851c9a06ec0fe8e0704160e7c1e98fd51c223b5a014c01508e239e42398e81088e000c62e82070376393460a83051c563cbc2f58023070a489c74586971d0e33cc3218d9b107a210c7ab875f04d61b2c1a48e0702c6343200ac00300863b8c74585e7002a01140148d73009238ac01191b71eae20f403e92731d0e2ff474480991fba39b403890f8813311bc22d846d1d0239b496b8e7880fb0124715801500063b8c74580291ae6008c8db8f57107a1e6c43483570a2214ac138846f1d0101260018ee3002a0ed431c91d90a561cb2014c0450006010c03180291c5618248ec827d03360272014c0491d02011400a80031dc63a2c2f3807d00063b8c7458357236e099c0148d9b1662415c1d08e4c80fb3d5c41e882d0275012602290f3000501160018ee31d1600542f38e3b009214ac8ec8e2b00fa51ac1dc8e071ae60824022407d8006012429591d91c5638ec00a8ee31d1601f46b9845b004639b48db81150f2a381c76f8da480fb38ec00180490a564764715800b1c9a010c9398e87002a08540228e071b4a1e8c7ab8fc91b36051404f40458086058c03080450035012600a83b50c72000c771872c802b000c72a8015001238aa00ac0151ca901160218dff004331847254015804238ec00a8d73008a1ca400180431d02012470390c504161e7c036839f0bb238dc21285c30a4a5442022c1f317160f147928e6c804300546b9802300063b8c74585e7009e00840f982171d0211bc8019208804300546b9804f0046000c7718e8b0bce0084740846f2412443441e83851eae20dc1354021804200546b980030086317462f852b1bfe10942ec804508b611b47368e7923a6110a022c003008614ac9398e871bfe00546b9804f0c2a317462f894900fa011426884c5099a366c61d8fc91cda1e543f681631c0d01f66b9804f0c2a008c0018ee31d16179c73c805505e1008600a8d730006010c00b80211cda01ac0378e0700923a042958099008a37fc0d3836b1cf212bc5d0902c809311bc0fe8948808b010c29580991bfe069c1b584d1099a0922010c017009e185401180031dc63a2c2f3845b1292008473c80451b92019c70381fd0fda3a043ca9207013101160058e4d10e61a8c74440218c2a008c12940158006010c41f917b20f2084c71d8e070092017c032809f001637247368e4d1ee6051473c8d9b08a6) (ReplayFast.packedGroup 6 0x2d4200ace9d1d110026314800318ba317c0048541004600546b98bef00c64c3401a913f1d023dbc1f9855102c608242d98c550746006c7078ed7055e169c2ce85a907d602d41208eb106ea392a00ac0231cf2000c72f8c5d00ea009423080151c0e01340218e2b237a07ac7b88e5500d23a2c0fd84af0be601fc3ad8f27081612f425f8e87267e366a021c0151c0e008c73c8043008b1c9c72a40438006397c2308025008a005a00ac0090a8218a40368015088a39b200acc5d00da07ac715903f1caa18a48a681630006397c0118e7908c2009403a842900a218cc6258d9b1b9212bc01d80150102126c3ad820d16dd008e00480031cbe010c6b98023092211ec7408e6d0aa2014481f8e551866005a022c7970d95008e13280431ae6000c72f80090a8230c4736844f0d4e3a1c62e8551207e01b472a81eb0046081c7158dc919e60122021c0090a822fbc24a913f1d0214fc2a840218e423a2a004c7270011005673c812b01f2000c72f846100ea0152004c6290006397c72a80091ae600540108dc9008639e42578461008a015660f88da808b000c72f846100960094722914d1cda381c0fd9088808700846e48015001235cc011c13b004600a635a8e4c8047000c72f844f004a14bc3ac8f8120aa322a010c015001235cc0018e5f18ba01a482e8e0d03d639347448e2b003e39e48d386a71cda3a1c22780510c322e5c7c18430803f383474480031cbe00942308135167204ea00ace5518ba111c00a8e6d08fe01c474081eb1c56000c72f9221002f1c647454015801235cc02884470006397c62e801500d2417470681eb1c9a3a2471586190bee10c42f18bab0fea39e46cd8f271eae04f45d440158012111c00a80091ae601442238e550006397c2488e81085a1fd43fe8f270ec231a465c8e8b1ee238aa00acd7300a2000c72f8025095e421c040400980c600d47b782eb001214fc0b185b3088e120c00d8121021239b40518dc900ae41cc216400980c63dbc1758629261a0fcc62e8beb1c5600d40018e5f1c0e0eb41a1801b014600242238495090639e4736805b002a372482e80ad1c9a15c46cd40158006397c21687f50fee3c9c3b68c7109da0412004cbef1d02000c72f813b0852112c2b68a6c800731740018043001235cc00b8e6d002a3a1481e848f186a3a047718e8b003e38ec3148beb16b620fc0318299261a38ac73c8e55013a14fc7a385df06ae11442a88ae0803f000c00a8e85207a3a040048d73091e005c736828100ba188429f8e070aa2007c72681410d3a0b5c6948f73042610cc72a87fd071a0a3200fc01700060054742903d1d0200246b9848f0a7e15442b68e07001638ac8de8a651ca9005600a80171cda007c71580210ff6210c2f584471fb9008600f8e2b001235cc00a84891cf212347408447002e39b430980031b760d6c7038dc90b6604fc09c8e4d167e366a00fc003003e3dc4745401f802a111c00b8e6d0c2600246b9848d1d02007c7038dbb0ff6485200fc609001235cc00a8447002e39b430980030086317462f816300c208247b180a3003e38ec04b827b04fa47cc0908fb706ca0fac1d281e9200e37241758b48803f00246b980150006058c104801f1d16179c0308447002e1e84736401f8a663d3200bc0091ae62d9c23b80151d0900260048e85002e381c00f8e6d00de3c4a00fc00300123a140108e2b237a395462e8043002e381c5fc8e3b009e058c81e8e81040e05b462d8c5f08b2008c6e480670b6e3b646cd80a30166007c03b8743168248cc3ad87590a82150c3b28edf20820e141c381f102c2095429891d923d6121c2588e790262033414f83ca8047008471580091d0a31740018043002e381c5fc8e3b0c4240f47408459237a395410380231c9a427435a8d9b1cf2007c10740239b4604a490c87a8802f000c0048e85207a3a040108e2b237a395410380750362088c00b856d0aa2254200bc00300123a1481e80211c5646f403a81b104463a0472a82070bf6010c23a8f132376468c7718425002e38ec74585110f920d246168ec5034900860048e85004239b423a91bb1c76008c2698f50804737240048e85004239b48dd8e3b001639342ab800300123a140108e6d237638ec0058e4d004640f4740846b235a1a74744402180060024742903d1d021164028842900460084703855103fa421c0414021808a38ec00180091d0a40f47408459005212c401180750086058c81f806d1caa006c65c802101461d6c3ae8e8b0eca201477184871cf2015425784f080ab41742db8e4d1b36357c8df404580060024742903d1d02116401480230bf6010c62e8c5f07c2188470380451cf2470c243870d098a366c2128e870a6217c47e482c519e61e5416d87cd03e63b7c1c28121024631b46e482eb04aa079a022c02300060024742903d008a3a02014c02300060024742903d1d0217ec02191a3084639b42438e79005238ec022c3e10c42381c1078dc900ce135a014c00300123a1481e8e810086468c7368b6b1d16008472a85fb0846111c81f8e070aa207f40289087014100862fa802319720d5c8fe40098006005422380091c7600a4736861300aa2dac7458045090a3a040108e2b171620b410381fd107639547038f8100da0e7c58c8e368043000c02a8015008a121474080091c7600a47368613088e))) (q (ReplayFast.packedGroup 6 0x41e404f8f7300ca051473c8e6d1b363ecc8138c948053001c71d801f1c56002c72680091ae600846f780230426005c0018e5f092a120c73c8e6d1f661fd41d88f271d0e31c464a84b11b36051450e4023804237bc00f8e2b002e00246b980071c76000c72f8e5500523a0401184831cda20e463b8e068047001c71d8e55004237bc00b80091ae614fc0114029800e38ec72a80091ae600846f78035002e125c7ff8023a35e381a010c01f1c56005c0018e5f0e4e31ec72a401f803e3a0439580091ae6007c740918f1c0e00846f7815b0006397c01780171caa07dc30e8c84804300246b9801f1d02463c7038497002e001c71d91bd235e395200fc0091ae63a8c736922d002e001c71d80031cbe15cc0108def237a3dc400f8e8b0a8215b42f985171f6201840b185b30fea49ec793802880431c6400b80031cbe008472a8e8b0be63c542a08022804300246b98ea31cda005c0038e3b0006397c7178020805317746cd4023801235cc0038e3b1d4639b400b80031cbe007c6f7871900433a2c8b18c64803f39540038e3b001235cc7518e6d0c4248b42fe83ed002e000c72f8c5f1ee23a2c28b90f71c0e2d5c62a91171d1d005e0048d730006397c22387251d02112c8538e6c801301140038e3b009e000c72f8025002e00243d4875f0ff633ec0418e8103f6381c7fb84ca802f000c72f8025000e38ec227846508c239b47408e791fee469c35a80211c0d00260038e3b009e000c72f802500121f9c3f88f810ec233ec04180811d0207cc0fd81210046381c7fb8e6d1f6215047104009802e38ac0038e3b009e000c72f8025001239b40148e071fee01bc7408f5318d239e474580430b9e17bc1448e870d22007c744837725e637bc7268d83213a12fc6cd40438006397c2058c8f097a12fc6f78e872aaa366a014c0091cda005c71580071c76000c72f802520d2208c30d840b1d121a44743855b097a366c73c909d234e008672682871b91002600b8e2b000e38ec02780031cbe009462e8c5f103e31b48208e0705d60e1401087fd0ec233ec004808301023a046f781f3024201040b1852d1d1617cc824851103560d941b980290047001c71d804f1b92008c094869d1c9900a603380b103cd00860038368803f001c71d90a90d224cf47264017800e38ec02780031cbe00942fb80170b4a37bc00f875b0eb23c9c7ab8f81162a09ac8db834b004239e401491a7099500a615980031cbe31c42588b5f1f023b7c0038e3b001639342fb8c5b00461a54743855b057619a46cd814927763d4c73686211f6220c427f87d70d85008e71d8e891a5246c2010c0031cbe31c425880071c76002c726804f004a07bc1f18d9b1d0e00ec34882d91d1246b46e4401f800e38ec02780031cbe005c01280750d960204703801f1cf2312c257401f800e38ec0058028802f001c71d80031cbe009422784651cda3a047fb8e070e3e07ec1c692271d150026227948c800f007c01480231c56005c00f80071ae6000c72f80091bde04a46e491a71cda113c02885a516a2008472a4023802e001c6b98c5d0046393409781291b36372401e806917e9008e00b80071ae6417484e8dc90246366a00bc01f0d6a008c0038d730006397c0048def005e393400b8dc900861fc43b092248087007c64f80071ae6005c6e4804b004600246f780031cbe31742f792051d021c7c745840f18ca3454261844f1c56366c736803d00e22fd200bc01f0046001c6b980031cbe00246f7802f234e39b4227805100fe1d6c7938c65002d007e01180071ae6000c72f80091bde00bc62e8e7908c201240218e550d8a38ac02a8e4d00ae01a47068bf51d12007c01e8b3902ae39b444e847f0449015e73c80070092010c6b980550012000c72f84610046055446d889d0b2e089202ac0091bde000c72f80071ae639e42308049008639543628e2b004600bc82e909d1b92366c02580a5097e01fc3ad87650812032a024ce791ae604d4257905d1c99010e0038d73207e381c02680031cbe118401180091bde00bc03f875b1e4e31940104023800e35cc0048def040207d472a903f1c0d001e0018e5f001237bc0178c5d17d638ac0118d9b000e372405280431cf212fc09380491c9a3a747448055019a0b143544055897e17dc3b4884f29c61aa2024cdc91b3639e409380031cbe12fc05285f7057e09a2021c0031cbe00bc3538e8709860b1435a8e4d04f2010c3b48e6d109e2f7c84b8e8880870b140018e5f098600bc611827908961da4740879d0e3e09b474540078046366c0018e5f18ba2fac71585f700c600246f7905d1c1a393474480071cf2469c3538e6d1d0e130c67490970896213c7408f590e3e103c7454007857e000c72f8133000e0152011c0031cbe31745f58e2b0bee018c7b78629261a0fcc1c280091bde00cc021802320ba38341848139174a3a9470a80971cda111c24b81c91d02381c02d80488087125498040239b9200cc0318e790086008c02ad0811cd9008e70380530006397c62e8beb1c5617dc314930d070a018c0048def085211240248e81092e1fac011809c80931544802402398ba2fac71580091bde087c0118c84808700cc0018e5f18ba2fac7158629261a018c0048def207e39549148e6d089201241088042809300cc0018e5f013a125c021d1711d01008e0018e5f0892) (q (ReplayFast.packedGroup 6 0x118c7408f7b1b3600247268f41029638ec8418def1eee1e5476f9069013500260038e850006397c00084671ae6117c73c844d1cda2f7c74484470bd20022005c0071d0a000c72f800108ce35cc22f8e79089a39b45ef8e8900ca118c74084470bd208647b98f7b1c9a366c91f8e2b0013464c00582bf0f3238ec3df863525de0e0c6e440018006397c0038e85000235cc0048e4d003a39e400a875b1e4e557c3568e86802b001c001800114d20074251849d1cf2397c6b980251d0a203c6e4806b002a013c71d8635002d00560038003000200746b980151caa397c74295651c0e009473c880f1b92020ca998201188d00560038a690006000400e849d1cf200247268e5f1ae600947428029005a005441e88431e4e1d7c60e955f1b6a02042588e871b360124257401d800235cc00e8e6d00a2008a00ec0091c9a001c74280d10006397c0038e850bd243a453484791d02001c74280031cbe00046b980250e9a3a2c0048e4d003a37240a1806b004200bc6cd807703e6081c0fe82031caa381c6f7802d06e243140b18e3b16fe0a2c17583850232046c71b801104aa157c0d58d011fc500be0048e4d000235cc0038e8518ea413c4208e3a8043000c72f8007239e3a1200eca6908f23a040038e850006397c0008d73004a1d3474585e9003a55342888fcf000235cc0038e850006397c0258cef1bde432c8ef8d9b03e6081c0fe803b1caa4094703401d800e3a14001912d1cbd00260048e3b000235cc0018e5f004a0054421875f0a5e37240348a69000e008473c849d094604d431a801c8043002471d80011ae6000c72f8025002a210c3af852f1b9201a40038e85107a3c9c60e84b11eae317462f80210ab62e5c6cd8e2b015a04f47dc803d02320fdc8988fbf01e20c241f883eb02ce0594015cb71047500860048e3b000235cc0018e5f004a0054421875f0a5e372403480071d0a20f4793883b1f0229a42f48e8709f21a54744860f195639b423c8e8118d2323c7458def0bfe00840978d9b1f7216dc5c74021802a20f479380031cbe001c74285e9191e37bc0008d73004a210c3af852f1b923d5c04285b5188639546cd924b246238aa00ec081002f013422285591c0d005600386431d0900260018e5f000e3a142f49209000235cc0018e5f004a001c74285e9097239e453480091cda11e4740804f1076210c76f875f2186477c60084051b9100260008d73000e3a140018e5f1782001c0048e84800329a40038e850006397c00e8e3b000239e42498e810f6229a40008e7908fa39b40038e85003a38ec30a80151c9a000c72f883b005e324c0158d9a8003000474380151c9a007471d800b1c5600dc0038e850c2a000c72f8cc5002e33046cd8e6d1b9204e40568b9905ba01947fe8fd709b62f0a000c0071d0a007471d8615002a393453480031cbe17a431f94e7107a20ec6e48f2700be156c6cd9195027202b4736847d1cf23674000905b1f35007600a8e4d14d2001c74280031cbe3174031801d0c1a184c736847d090239e4740802100623a1c25e87511c5630343038e8b1ba21172018c0071d0a29a400e86131cda11f473c84811d02183c74480031cbe1974321883d1e4e3d5c6da8d9b267e38ac0188c71162a3e1c25882b31d1617fc340401d803a29a40018e5f000e3a142f4863f1e1e20ec2588f81005e39e425e8cc51d0e366c02184811cda0d6c6e48e911ffa0b7471540438006397c0038e85003a17a431f802f1cf233146cd8f0f097a3a1c259883d1e4e10342888f570962018c00a8e4d14d2317474084990e9a144c64786351d1637bc0218e2b162a09ac5948e9105660ad41a48dc910ea2e1c0968055012a084c4618e5506963fc202acb15056617fc01987f302ca3c9472283f31f3e1a02017c0031cbe001c74285e9107a3c9c206851110763e04534849308fa3a04736874d191e36ec7458def1c0e082459481631e9a38aa00eca69000e3a140018e5f005600c46cd8e2b267e3a1c00e84bd1cf2124c23e814700a900760018e5f000e3a142f4802b1b3600c4715933f1d0e18fc41d8f81107a3c9c0178def1ee23a2c53484070a2e355474086550902124c7448e6d1cf238340fc40158006397c0038e850bd2016c74380571cf212f400a863f1686331441e883b003a00bc0188d9b1e4e3b7c6f78e2b028a0b542038319218e3a2c2d9836d0a2e381c72a8e811b4a08547988e3a802b001c74286150c1e005471d405794d2001c742800300ae397a02dc05b0d2e3a2202dc0031cbe4cdc715803114d2001c74285e90c1e3c3c31f84b1107a20ec7938f571f02214458a82b300b639e46628d9b0066051474893bb1b92415417c8e6d1c76120431a930d1e623a0414c83f30e9a323c1758e8b1bde1a242ff82131652194c2f086c90759016e53480071d0a000c72f849308fa3a047368c4f0131015e249814b08fa015674088771cd901260018e5f000e3a142f4802d2a7a0b648ef8e2b007615246f74045800e3a1430a829a805b013c0268e3b218a381a014c007005a3a12011c0071d0a000c65e8e5e8043001c74280031cbe00cc01a80371b3637bc715851916c9007e1a19288802f001c74286150006397c2f48cc9107633146498d9a8013000c40c8e5e800f000c72f80071c7600246b98017003e38ac0058e4d004237bc01182130052) (ReplayFast.packedGroup 6 0x91c76283a0874713b451543a1a8a627dc5d685ca873f0c8c474439d8db228b21c9d27d1e362e9a1c1c37107e2091c95c830514b20e0c5238a4f070f0edc36c8b6087070c8c78486d914e90de628285bb173d072e0e5801a86eb10dc24d4371a69e064c8bf928701aa006c0ea836f8b1e1eaa051c3f10b7a161c02580a31d850dae1db88d886d3088c10f803521e904de82680fd026d059e0b38310845b08b419b809886cf0c742748e38858f1ecc14f82c7280d0d960e2800d8efe0032105c50904150d6e1e1918886971d5c82643199ac2049411e43138bda0b6a184c8291f4e20ba182c3f705520fc4178802b026a44c488993591dad00ae0e3818500550bfe331925e85fb146c76042f9900e3c241ff87db111a17b439c873b0d76185c85642f3826a169c0c28dd682b3056434442f187e25092174c4e909c50b76343868505b73b2483142d99df649f216bc7af10050b562e58f1b1c790b4e2c9807685a31e1476542cda7fe1f72165c5ed1ebd0b263978f6c858b1aec84f42bf85564e1a15ec3bb15f10aee1fb82330cfa0fb4154832b1a4a2c8c8358be701d2347c8ed8b12856b1264318900c80e710442c88072853b16446dc429b86562e3214cc6870d0a418c35d8ec8852f36a452e428986560aa41f883f70466349483592ff1a3e0c5c589811302220a248ed4295a39a0fbc19e83c324f23f4c00c9191051b44c49d3428b864a38e2144c5a317850a1e86b8f091c6a0ffc8fc8807258a15fc3ed82050bda22349cb9063109a1ce2140d06308061b6a0d5c827105e3b3c3f181aa81a3034439a427d8b9636f44138829111a3b4c39c87350e6e1aec30b85ed0cce20ca13ccf4f16f60496092813328ad09ce780882884e30cf45fb426d8ca22c02135c33d245d09a61fb81cf078a310414883ad03db19d4041416782ce07b2133cce3006236da0f6c06d03d909961158ecf111a0e4c3e742558dda094e367872c848316543c3853a844f0aa41f98ef11d9a41ac5f382910ce908663c1887f042f324439b421587fe1f6c446873b0e72185c784880704231b4c107c6d72159082e0c6939c84134d949dc823c840f16ec75e841d2289080e3c1882710fe08f497a85ca814b164c05242018dce4e2a0fec6cf21fd07ee37f86fb0bc1028e120819f02ca16dc607806b014507e62e192c104bd07d69358da883df4e9439c41eb882201ca073c0d701ce006a0f4c41109ea530426f41e7848e0f3495841bb83fe0ff20dac5cb03570ffc0968250834f19449294143848e4a5c1e783cd01b2033c0a1407989e601e2091cbd701c216fca07818502450696276925283370edc5b040ad815a08749498033003506060c9917f250e3ad40ea8089043900b601692b30322061409f41798a0a170ca0981651a024b02057c5c3189a14142de823102f23b547618537048a1b8c1e683d50832132411d80af258105e62e18505031a067c0b28d012582006c21b80a282cb170c28285bd0462096476b85b125820f74860416187e24952016c1d125624acc01683d7079a042c761944b1d69056642b86f8829707442c781930f55052671e831f0f59051e28681db031644ea0a2c1c903a63ad20a1c82b027e444c12b4141827e15aa091c249079a04fc12b85b1039a048c889413f8216443a09ed2b50252443a09cc195048e503c09c413b878a43fa09cd297079e035c415911300360f342ca929304ad04d61fb913104ad04be09483f50b7a095c76b81d90b523ad403381268253042c95741279e6e41c2091c5a900cd046608581071e6e2f5a08ac1990036107429b4105876a4422078cfeb0ad21bfc1c140ef867a4bf203bc41100ee1b3c6dc94c10cc6221472340d18d9e1cdc3318db8819b0c8c96240cb8a9a4a3a059c095043902c61da8224814b025411040a38b864962050d13104bd026e7f081a107de4e4c167837881330a7c1fc408385520f3c1a182e1044e30fa040c43b132d01fe767888d166901f65d38f1d173901e620885930b76065467b802f228a1424283867301ae024c32484a280ef16ec8e3873502da222498d914480e7194427984a280e30fc406f8c3e80cf3ad46fc80b480bb061475a405b839e4ad410d81070216066202cc2bd0572015e8be823c80ab2fa42bf8bbe80a30c8c71c404f828a0abc05a404d803606940d580d5284d012e1f882488093043c18a40458dee2f12021c043008a24940bf8984808b05d40bc89dc808727244b7817715bd00f63668fbb0b3e16bc27191ea80770b4413d40318cc64842017cb450b5e4e72016c243048a0f342ce823a805313d40ab402587de2e82011ce3d0cde0b22010c6a106350076926927c802f3b3c4468ebf24da1ce200ac5bd1e6e3b52005cf251b85002613790fc800f006c1578fb723060a62001c053014a1d12000c0071d0a000c72f8001089a39b422380450bd221140038e850006397c00084671ae6117c73c844d1cda002471582731c9a00dc0058bdf00ca118c7408447002a156470380591c7618d49e38383261a391404e8f4701de431a00ac0071d0a000c72f800108ce35cc2268e6d088e4502004c00b1caa000422380031cbe001c742844d1cda01142318e8108ce35cc0048211042a381c6f78f770f2a3b7c834829a8013002c72a8001088e000c72f80071d0a117c73c844d1cda01142338d7300ca)))) (q (q (ReplayFast.packedGroup 6 0x3b4c3c288271d9e150416e8e0303ee0ee44974043809a0104159854107ca13ec258867d05ce010a1f2c2e71cdd0c66195867d08a20aa470c845327d24ef417142e7839615f41e58a30808739f434f86b11cfe39ec602936317f9010604382330b86010c282804109d20f842dd867d07ce10ac2dc80f7895a4b04074c58707ca504a020c0430a0a170c1198587008203c47f580f70dda0fdc1738454808314142c385c3046601041fb832b1dae0ec42b3940b01d20b9e2dd83e707c903a627d870f0d721a0c6de4041809a161c28285c30466021c18c85bb0cfa0f9c2dc84ad20720f341ec83e528264b0420e80e9085614dc02082e687cb161c37f83e48857107407484e08087013402180cd89de276c56e93f51605010e066804d08964ae42c784fb0cfa170c21582a907ee0cac1d48ed701d20ec404f82e323b2010c22186470d364252021c1a9008637b46f18de51b0e33a46de442b8ae6163c2158e34889703340d6c6b124a5033602680cd0b1e06a46f4871b0e5239dc728835910c10336026844b25662ddc078850d009a11640e8937d035a03342be85cd105e1f8ca3891fa819b16bc2cf80cd0cfa494ca4484dc88a719f41ec83cd0d6619342288cb0819b033422985cb07fa115c22fd3d7105111660e88e391b7a172c18e83230d06209c417888d0fc61ce41fe86ed0ada3d04597845907ee3c1222ccab9076e2ac2225c1a908964ae46f480430afa16044ba897d076e2c3c92940f183a2170c07840cd95ca2adc06689cc869713b41a544558e72225444b87d90fc611542e543198a0a161c963831908b2117c23093f3114a22a41db84eb175e0ff2230c8a311f616041dd825a88bf22dc44c83bd08bb160412d4459914e22ec9f988fc86330c6427785cb105220bc3c287e308ae2e741fe8e3906464f5c55944579f7a268a18cc31909da2b0c4ec898115b60c8c86b43198b9638e441483230f0a25944df8f071561072e22b81cb27ea538450a831907fd072e4e481cb1331115e4ee8279145111567de8ac288a71f843ec85cb174e13bc4ec94e115fd0b760d88ebf010224bc5ce82dd142d11460748c2e889b3984738844d08b6396401c8d6c889f28a42bf8936889706a46f58e6f09de010a224c419093d110e2218449089a2f32224ce6508ce35aa221ce571cba116c6b4443b9cf6398c22d8d6e861f0c3c46088ad02ea240a1c6cea7071a3ab2219c3f100362c840c8824a86d70dac46b443185ca0b8c0208fb6885b0f24396442b8646510c5278b37148910a62ef8f41165d109e41391ff105d013602688de884724342be891681df0f0c077441f863a504447b440f9d7e2c443c683b51da61cd436786510e5910361ff9253063a13a4133440b8b3e461a204c8ab1202101e59b8916880b19fc33b85e0880712b479b43f9800a4c9a050c3f701410f9e32f8be287cb14149e681fb07c7106ca5f43e189de13b457e43d58b4202d21e9cba707aa261a1d8cf41241e3c121b8c1d71e8d072e93e81b590fe22244458ecf0fb21f8c0da412d974e28aa051c1d50395013609680a31d8a0fc41e985bd189a3f0460385871d8601342a08ed107620f841b88bb887c31f6c4138da9174e2b8a1b8c06b086e019427d8dbf06562b0c1b843d5974e2d1c58343d3814604b4762854107a615cc95185c9178a36dc07e88291da60f540db83dd8c2e1cd439b86bb10e10f4e051812d07a64d3c762823107aa0f747688b2d06e206ac5a38af317622b321b8d45706e2172a1eec4ed174e515c1b8c827105e03e47678bb90fc63afc0dd837087ab15041d843d39d8a15041dcc3b1077213b45718b37160d0ee67688dbd0b96209c414882f111a3b4c3f187391b522ba40ac8ae287630ec44c343719cde1adc2bb806527f504b60518ec506e20acc1dc8ed10a820f2c57183d3025a08521e9c251248e1e343c88ed3112a1cd439b873b0d761b5c32a90630c2e3b221e5cdbd075e172a1dcc541076313b45d38dbd075f209c414882f1da61f8c44687390e6a1cdc1fe86bb0bda2f94851438389da261a051c38301463b141f883af189a161c51584ed174e20a4769839324a61cdc19593ec875f15041d741598c2e1cdc39a92f10cca1b440ac43af9d8a24bc16e8231075e28b450b857f168e096c1c983bb1762287a1d7cec5125e0b741188ba7105e1f8c1c983af14364bc45d88a22875f13b46de8ba7104e223439c8617105e1f8c4148ed3075d0e86368909e872720bc3f1945b07fd0b766d483bd0fc2096c3ec857f0741028e05192b91d8a0fc42a0839301ca4d3c121804105ba0eb41d842dd9d8a0fc415983ad05b90ec61d883b9156e0e7c57243b98afe2d1c5e28db7105220bc30b8ed30fc63ef41d78ab2876325c41cf896087273b1405183a925720e4c1d887e10fb22e9c58343b187623ef41d9d2f1157d0ec67de896a87273b141d492b90726261c5a3882f0fc63ef49788aba872713b46de8ba7104e223439c8617105e1f8c4148ed3075215041c983af8e6a1cdc97886d50da2199484f4393905e1f8ca2183fe85bb0e4c1d78af3159a26241db819b03ea4e5c36b86d305b90e4e1c98b37070e25e21d7c4ed174e38e441783230fc636a44b543ad85520cac16f43ab87b24d447db43a98b860fdc76b823b03b644c21d2c58d24ed0e865d38a2c87070e0c1b889ed07e2) (q (ReplayFast.packedGroup 6 0x3b040fb83fc803f007c75a447b80aa150449d85cb104e3b3c75f882f0fc620a47699457020208ac71c873507fa0bb43eb86bd069e110223ac57f1461033641787e325e227ba02aca6f00aa11d406682d51501033606685cb105220bc76987e31c7a3ef44764479863e3c3223ac055008250dc08d92b9019a11d45d78da925e22aba23ac96b12c20e1c4b140cda572046c0bc85cb105e1f8c6d492f115b1015602a8475019a26dc18f8e38819b29245204055929a26b402a85cb27e620a44178ed30fc61cdc1fe83ff25e2198c1da831d28be2ba40668ad888ef0fb4168447595022cac4e143e1876a0c74168435f863e0ffa0bcc5c302f205940858107181e049c1e680d9033b4b0411d417982364ae40bc897b076e25ca0bcc14912f625cc4c6895b0db20cd41f880df10220d7a0b2c5bd0b86059406c85b08237170c0a3811b01b2033c09f92c104b1046e2e1814702360504960813f07a9046e1f7819d0485010e020846f008611d4276804115460c941ff87dd0f0a4a744f087e10fb21f6c44683e126fa046c2c587390dda05e41e94475808250fc71c4473913e4bc44734043808613ec2c586b109d2494a238cb2b11d911ae6c88e731cea39c42358e2280870104021846fa882201c236c9130cde23b21eaced707b20f542d8446b963a3f22021c46b00860f8427686511596261c57883230776201c018c031272d010e021846b013e36fa235c041066111a638987290ad9032615480c888cb1614808441591562cdc48042d19da649741684345886a192c37f86368257376c0958d7483db105424e40c9851e07b406483ea83db0d1414881ec88c71674810446187be05ac7db4459a3d636aa22bc2e50d720ab4a80445589de29a2229c91d00fa252a225c06100ca4962215c4ed15c5007e0ee801e87cf4fac17243e58f1a3b3c3c28ed3104e537207ec96901fa24ea1f1c96b0afa25921dcc2e50c060b7a0f2c28f03ca41fa1d8c01b164202d21c9cf2f0e4a1c3c31485ad0ad90df644894df11290c665a38f1d17d10a6624c803909410a1e19e870307e60f0c1b891b306fa4efc7254273a4fe1cb2129c8ab117e2fa448b40418082237a07bc31d0d66094c78440818dd20f8a026c5050ace01bc808404185321414020804d0dce4d5c2c380f7010234941958d1f04e619f4a5f8be31646178426886470d7109ce19583ed04e626b20d2c651034a2782040c29900821b9c07b85870a0a013418c938b215605b4040827928b647e2040c2870102172a18cc04d01ee06a413c8393025906a60d48287905e1f8c22b40f78532161c02083ed009a170c07b828705520fdc19583a91dae46d48b68419182503de2e182330b0e1b9c282938b215616eca5f881b010e14c41f380f6850f161c28282b3135a0ec43ed87dd111a1e145ce8acb0e720c8c37682871fd6261a16ec41922d90a6618c829905ba01041f693571a4a0cac68f82730cfa2f8c59185e1016e191c11e8e190f0a13a4755427384e609e4096431985320b7413c83191f7a283a18cc2dd053209e4a708a30861f146c784429985ba0104026829907ee0aa41f6823320d6349468f832b05760c5c8da8663075209bc44283ac85330b7414c83ff0646293214cc3190cfa12c415987dd0fc21e1476987d91d820a641dc87dd0f0a2fa411e80b71d821f843ec8ed30fb6223418c84e90b921ce42b9830f0dda0744952840b09c50ee698485cc85331f7476987db111a2b4439a87370e761ce42f6829886330c641d8c3ff06460e5603e8aca86331f743c28b9d29c22c1a187d30913190b9e41787e31f790b7602689ac839713b44f041a9974e2782040c4ef13b5010646f8041009a162c04084e909da06a40e58279143228ac9fa81251461072e4e5899d13c206d4068927d13c506a64d681cb09da13a42c582dd0a0a06a49f9898726d64ba47f542dda7ea162c583867d27f24fcc9b58683131a1ce45f181d10dda4d542058feb254a10d428584dd082617820e5c4ed09d22b8c32881a915d253841ff831d0266386411e8683271d06a633e85c30466162c2828db9082216ec1f392a9279904969c58a4b273d020602080438b16069a020c04d0082010c45f890127e602045de88ab0852241a040c7dd0f0a020411e40cd8a0a161c9634081a25e3b4c48b871125ea16ec4894043809a010402185cb104e3b3c75f882f0fc620a43c2808127fa22fa040c1b1116e3b041fe816d01020ed40fb821f1145010e02680411202010c45f40818b0e163c1874043919e4fd448b85050b0e4b1c4838baf17790106020804d008613bc513827913b5010e021804d0082020427d85bb0b0e172c4138829105e3b3c44687e3019a41345dc8f41024a2ad49fe89c2824b0cac5aa40cd8b9620a4769878506662642040c5870a8236f42e5882710523b3c4468ed30e7202045dc8ebf209a3d04719839507b902062e5882f0fc620a43c28dbd0d0626445ce823d07fa38e405b831d1dca046c18c93d7142d010e02680cd009a010402185730b1e06a42e6882f0fc620a476987851b7a072c71a86830102049411e89291b52272a040c323063a13ec33e8081047a3b0405b82e323b20b741548c3f079a0c5c78283b1278e1ac422142dd941205d449941a98e4a15cc0d48dbd1c6a1a0c18e8e1883531ca4728858f035237a42b985cd1052) (ReplayFast.packedGroup 6 0xebe113832d075e080c49443af8a82223439d87390dda0ebc2e4857302b1089e1138494899b00c41969411076a50f44ad4495892a24a4267895a822f15041e540bd817a045c26694510b95133608b80bd008220a47698e3d13d1132e769948a822f02f402084cb0b92172c27688ed1c7a19bc43f81171ded132e05e804100620bac2a08827105220bc767888d1da61f8c71f84cb09da1ce41ee8dbc89973b3c71f83fd07fe0ed418e941103ff38f44734159911a3b3c75f8b5503624a0a066c3f31f5d02f605e803102b207fc0668b47065a28841dd84cb1dee0fc406f8efe85270a4c18a447d85522e02066c1ff02b203320ffc159017a00c423e81ff168e132e5018a310cde1dc40fa8a1888fb20a47698159017a00c471e89e903ff0cb411883f10552037c5d88b810772492412141b38212043400d4159817a00c40ff8159168e06cc5968af6836705642e58b470a821dc45968ad9077a06ca0acc8271d9e20bc3f18da91c7e20a4769888d05d6150439d873908fa056457b447d8ee22b620ffc70308fa2d1c2e581ff044e132c43f8e3d1551132e196854128220ed40d9422787e60cb41f882a9044e3b345c08109090f001406441ff865a1dc400f81ff0fb621fc6d4848888fb209c414882f1d9e3b4c3f18ebf04a236a40d880f906b61224113c3f3065a08c41f882a901be01c416483b9163d07fe196823107e20aa4038822718162e020bccdc70ab9007e1f985bd1d9e22349fb8b5507a20abc1478f37003e092a05ec031017a07fc4ce8031017a07fc0bc88290f0a3b4c23e8e3d132511f696589e883ff07fc2e48b470ae6160420784cd0e0626dc4f189db0ca209dc33781f5139507fe4138829105e3b3c3c28ed30fc638fc75f847d07fa07fc24384c79c7a26d2243c3b5065a132a02ac3c300a9103e2698c1b07fa1e0c08bc1ff0dc102f601880bd022e03342074117806202f41948117081f26740bcc5c90b9615cc2c08a270ca205e208bc829105e1f8c4c88ed30f0a2fa4783823d1d8202dc0b6811717621cd450d83fd27fe296c36785870a7608149298e6f090e3d6a05ec40f098e17242e580bd099b2cb44e944c7904e20a44178ecf0f0a1f8c71f8ebf08fa269a207c32905520fcc38184cd0b92172c05e85810ae6131c4ed81bb8fb606ec20744d39d82306c10283fc899f3d0c10144cd9e86209a265c5c92822209a264c69f0371131e9fb899c898b054c0aa803301e9130e2be801c897f13ac276890c897313b445544b389d6260a257c0411545127e4c38a2b160e2bc42bf81b68937010447644978186520a24acb2b1251124e35b8e6e8923286459b8a30891b3d04a49448b8cf6410a244ce3d1471121637481a32731113e227858112750f8e1f185810afe2b1a241c9c325962a0223dc581292d07de76081f7254227ca1fcc1f71be10ec67db83b083d316ec0f4403b8c0600ea1b9c37307f1026e1ef809a88df010453b445780be1e4a206c3f30ac508de2f68d54815f0fdc589405587da08da018ca6f00aa00c4021c4eb14d100c6537805509da00c4020846e8063162c057804300aa13a42a080310ca210342888267017a115c3b88b2d03660ef40ff8ad90e06103a0d9c22b272e0ff477b8b110fb619ac25a8665036622342cd87390d7e185c281880288af162c3288267138611e45ff8b2d136e1cdc4e9832f0cc61c0c35c840f0d0607fc9cb440d84ce15fc5688bff165a11e439b873515ee2aa433186cf0e060cbc35c872d0d060ed49cb40318b1613a450784790ca2280c19782670afe28c40bc899d0ee228641de803103e905e627482670afe28c452d93f311221f7450c873907fa1bb41da8f68817b296c60d83fd0f1a07fc75f40af8086015427684e912d224ec455847912b60cbc2c5865117fe1cdc39a86630d9e1ae4341873b272e22441da8a5b0e5a24a406f83f108ad010e05780bd0b162b2c4898fbd0fc21f641e98505258e010a05ec0af00aa162c090844709d22b2c4c384f10ca2099c405857f160e14149638af107764bc45b093971dee1f6c2f686870d0a22343f786f10e7102be02a84ed015e010447b847911d902be02a84e90b1602f408d80af02f21944133857f15d20ef40fa93970cc61a0c35c8ad102920cbc55442679c6a0c74133417982f225a205ec58b09d2253432880bd138611e44db832f04ce15fc4f18505258e274c1dd83a180623bda05ec6510b16296c44887dd07fa0ed439c840d0dda0814533872c80ab01542a0847b017a120c4f585cb104e20a44178ecf1da61f8c71f8da91b7a529c30b83a1058a2aca1d0d4a71b7a185c2e588271d9e38fc4148ed30a821dc42428acd0e6e1cd432a86d507411216a538dbd0c2e172c4138ecf1c7e20a47698541058b1cdc39a86650cd60b12241c3cb126502f605e84830b96209c414882f1d9e1e143f18ebf08fa268a241ca0d132a0b5471c93f30b9627ec18e8a09090320a441787e3090102f649989671242529c2e59457104e20a44178ecf0f0a1f8c75f8ec1047a0ff40ad8053128a009c05e800c88f711ec02a8dbd0b961a143438827105e1f8c1af848300fe38e2241c5cb105e1f8c6d48a190b9620bc3f188291da6529c2a084830ee227cc4fb87370e6a4bc4368866b213d120e2e5882f0fc620a45018041065e2674240c3ed07fa11fe1da82d088fb))) (q (ReplayFast.packedGroup 6 0x4efc0038372823b04742bd85c910523b4c71e81ad148104760d6800b023a08640b7411d8106002c08e421984321f7208ec2bf0b02047437687390432224215fc5c9105208667698218857b0afc69e42278b9220a47698bc50dda0ffc18e8226835b020c0058a77035a0a5e2bd8bc50dee298a0d6ca770af6314c0d68297057a0cf42bd85c9105e1f8c4148ed31b6e1a0c5e286ed18a60fb41ff873504b60c7436783b5044e00649df837b059e235405788c2857b172441787e310523b4c5e286ed05d60cf41f683ff0e6a1cdc12d831d0d9e198c1da822706f62f9c1678e8f28b50a5e2e4882f0fc620a476983ff0e6e096c18e8663076a517c45841ad94ee15ec2e488291da62f14376832f035a037c113c3ed0e6a1cdc12d86cf0cc60ed493c801905ca10c41ec911700da46ca0d6c32f0b9220a4769873704b6198c1da945f135905be15e83fc823b15cc53c822714d9020e08e8ba7105e1f8c6d488291da6122408e8ba7105e1f8c6d488290f0a2e74276800b14ee529c37b857b0b8e3ef44d28ad913da2914671866301050476005816f0af6172441787e31b522404005816f0af6172441787e31b5220a47698489001605bc2bd85c9105e1f8c6d488291da636dc3418bc50de61bbc197829701be338c39a81ad0cc6199433584e91ebe1ae428887250ca204746d741ad81be0cbc2e488291da636dc341800b19c61cd433186650cd60b8c7af851123d606b435c87251b5d06b627c859903590a5e2bd85c9105e1f8c6d488291da62f1437986ef19c61cd4332866b1062218c36d8319139505be48c8aeb052e05bc1de8da9272e1f743418ed30432037c19783bd09d207d497a8663097a1ae417187270f0e36b214bd4a70b9636f430b8829105e3b4c3f192f1058905be0b784eb09d20a5c9f9830d065e07d433789ba852f05bc4e78a5b0fba0a5a186c3bd27e64e5c4ef868308e607d20b7d4a70b9636f4414882f0c2e1e1476987e31b52273c7608be9047a1cdc39a816f0976199433586bb0619032604182c90cf619d468f931681070cac15483f507e208c461f82e117ce035406483eb0622044c0414271878609c20ffc82710522234769924303fd0b76446819e84eb09645ab814c843338f455541dd821e4e14471419fa486274a07bc06d0992055205ed06b1a3d0166323914c80ab0124906826500b21cda024c7db04320ffa005c0bd0016261a018cbb1003f0fa402a400b817a007c13a800b05ba0eba005c03104ea02f4005877100920ff43ee8ed30fb6223439c86ed24fe067a018c0bd003e010413a8031074215fc71a825b07760812018c0bd001600c43b88587009207741fe87db0792223439c86ed01ed0ebe1fe825b0fc215fc3ec83d3122909d605e8031001606ec381838505d61504000823707fa4e5c3ee8ed307b908de1de8a56803f007c05e8031065a002c6a581dd0ee2127a0f2c6bb046e21ba0eec04907fa4e5c12d87db0fc21a0c2b98581111a1f6439c85cb0dda13a413a8159075d01261de8048803f00c4005801f03771c0c1f9823107de0f0c206833d26ae0d6c0f28f9f0bc207745e793792736006c1bd82af06e5007e05e803100160cb46a581bb077a36a49cb87db0fc21a0c3ec8b47075e007c58343af83ea17242e586630b0213a435c8651144906ee3818d4b142e0f2c2e48b470ae616045728adb003e06ea1d0caf3165a28b216ec3bb14c1081648283251525067e2e185050b7a1dc42c38ed50ace14d40cf91a30859002e05e89e1001600c405e81f714560ea495c8041040a4fcc2e48b470ae6160457e84af017e23fc16e8916861b200c28192be83ef103c2e4825b07f24a82005c031017a07dc0878351065a002c4e892f107761f849cb825b1dee1f6434185810cc6172c4ec84e91a6d002e1fb810f26e607841a8832d27e60c3410285c90b962d1c2b9858109d209d400583bb272e4d9434180b7257605440fc8039012245b423d400ba6ae0fdc087937303c20d441968af315da1944005427595ae2b6c1dd83a0840b20a441787850fc63b041fe83ff077608145498c9119c501261dd8ad68017002c37f85650932105c158937e80174d5c32885870a0a0fdc087937303c20d442e1832d0ace002c9bf843500920abc158869303f209d4825430d85524dfa0fbc30d00620cb405e83af03ee16042078a1f144a0eec27c83a18ca20e820fbc1f70b9111ce3318d36861b02f418689aa8797209c6ac882e861b1c0c9f9830d03ef20a441787850fc63b041fe820503ed0ebe4cd8b2d13a10c362e48b470ae616042078a2d144a285c113c65104ed045e4ac88a9255a249a05ec0bd022e12e408b80bd044e045c02080bd1281089e14588aa817b02f408b830d044e0ebc2768907077650f21d7c4ed03c612fc07787030b162404a098406861b0c34145830d017a045c02083af174e20bc3f1804107fa0eec51d43af974e20bc3f1828b1b5203bc51c430d822e02f4020830d0b9620a44178ed30fc638f4239430d83c6529c2e586ed105e1f8c6d483fd076a34f446b422789da126a08bc0bd0b862d6401840bd822e02f449d4117817a045c2a084b90795045e05e811712b638f443f84cd241a25ea08bc031017a045c274832d0552089c1d780df00e211f4331940b061a21fc39b430d9d9e22349fb8b55061a05443f4858b02b1) (q (ReplayFast.packedGroup 6 0xe3e2bf8ad085b71b9c9c14059871e0b6c02c8961114203bc53b8393105220bc76987e30e6a0ffc36781dd28750e4e5d385c90b9653244b385730af213a44b58965189a01dc490405980b2228c1c98829105e3b4c3f1873507fe1b3c0ee8522872703bc53b83c30b9253242b988af115a1944373872d03ba1bb4291928e80b30c8c7de87db111a25cc40386631e121b3c1fa83c303ba38e4274873b0e721a0c3768331236601647b342db872623541c9838f156a020c25880ef14ee20842bd88291da61cdc39a85ed1c6a0c945e28db70de61bbc32a82da87270e3c1c9890101de29dc410857b105238d4769831f0e6a1b3c0ee88ec87273ef43f087d910424ae453b438f871e25ec1c7850101060e4c1da851711e21484410857b104e20a471a8ce3111a0c74192866314f6517c762819e8a4323c453b846f14f60c9405f8e35137a15fc3b88abe8a2f145c2bd8e350646236228bc46f0a2e239c285c35f063e142a28bc3231f7a142e7848517100d0e4e041838f0a023bdc1fe87db0fba1f844468ed30fb21cd44108a770a1617245a38581157e080455c438f871e0e4c4b445199dee0ff45b093970bda1f6c32a888d0e721aec37a883287270eec9788ef716c21f6c3f085ed111a1f649cb8739168e185c32a906c871f140428c85210726148c7848e350d9e15cc1c789408a470c8c88f439388de1bdc947832311390e3e1da835f063e0a7c3ed888d24861ce453b86ed071e0e2c39687cf0d660e4c64645219dee0ff45b086630fb61f84367888d0fb21cec92185cb0d0629dc23784e900164d5c198864d0c8e178433083df07a21c9c881433186621ae228cc3bb25e23bdc5b085178fb61f8444687d90a15144e2c088ea8a1717b439d8739168e140e343868520d9140656c8501077625ca280cef707fa2d843ed87e1111a1f64921846f156a25cc54685ed0cce1cec39c8b470d0e41b2273c4f701c619f46158b8481eb05540a684f701e9136e27b80e102a5135e27c93ae89ab13e4a5041158b7604521cdc39b03123af2269c4f72861133e115873b1952224415c87468427023c1098dce899b3f9421e44c987e648e20b2c11902c9004e1e7816a801f004c00781f0897b02445b144bb82c63eaa230c08b023d0b9606d8ff884df0b8c172826f07b20aac889823b04ae169c085818708c112e6959917f027d12de889859f0b3a08ec12c83d702161fe409f44af853e0d7c3ed826506cb1f6c3ee80c59d9e1e141288ebf047a3b0402980c501760d9224fc4f902a9126e9d5821a892b22443c68b34891352c407a8199253d11fe08492ba83130d0c0c4926288e713dc239447d9d7a10c2239c3f50252095c239815288f713a40a743eb878a0faa239c1d91d7910fe15b87ce887b30b494084e488631384271841d095a006a1b2c17306c910b664c823c84d70f041fa826a81e303c495942c787ea48ba11fc31f04521e14163823e82df0ca4154816e8763037c09f8141039a0ec220bc1910489103e1e2814504450fae0eb83ea87f307441f5c58f044505663e2815887d3165494b8195028a087a0b7cefd02dd0f762ca8bca87b7022400d43d5951e16541e380951dcd061e0c3819700350f4e0d8931c87974bd425b927086ab4d2c71e402380460d5428f43c98f960efa0cec5c303390ebe4bd86f7131d0e863c1878500fe4942061c0c308790dce96587831e72305a18cc3ef1a5e062c186ceb504910b3e18f83b7066a0262165d28b0e710b169cb847f112109b61db8922846b0ca411a800f06520aa41ed823525d64982061c43f0c5a3d0418a40c184da030c060891e84db2264063889e82b7056c2104237a6d61cec9fe83ff0f1a508a097c57b0089020e136800b046e0b1453b857b10422f14414882f0dee3b4c3f18bc50dda020c71a873504b61b3c1da8a6107de08c41fa833d1a7a077493c93bf06f6077c9c38373025e0abca318fbd064a29fa162c2370106002c1628c5313e50b165178b2d15ea0f0c2878b0b0afe172471a8d4d104e0c74a088ace846f020c1628821105e1f8c11b83fc858b002c53b42bf905e1f8c6d4426d8016020c4d5826d104220a43c28f0717d23b4c2bd8bc51b6e1bbc3798ce30e6a1954165426da7e60c641368af5057b0eec9788b61272e3bdc3ed85ed0caa223439c86f10dea3d7a136d3f315ce0c6458586e703ee28bc0ee8aa70092223439c86ed048615cc2c0826d04ed090e71a85c919c620a43c28c90844f0abc00d412f87de4efc00c94871d6a04fc124859d07a9049e094812f020e303c0938f37079e036475a938724c5032619583f507e208cc15480c883bb0fb411983f507860cf493c93bf06f6488c90e83731a8e0af20d6c581160905be1fb81dc8097037c1f8934f0096090c09485a303163edc747411d87da0aa465d8c108107002c041811d09da29dca53828b0dee06b41138a950016020c08e81ad044e29dc276828b073e0cf41f78231294e1bb42e383c313d20fd469e8f6703b2077c0b78a36844f13b453b94a70dee298c53b84ed0b8e15ec5d3882f0fc60e7c11894a70dda0f0c5d889eb1a7a07640ef8b21044d06b608e81ad174e20a43c28b9d09da086614589b6835b04745d388290f0a2e740058a7709da529c37b89d3023a2e9c4148785173a020c1cf89a3003f2ec4195801e82df3e7c5e7837b24f2) (ReplayFast.packedGroup 6 0x56c12841bd87da172471a825b07c220a20adc05302b63b02013cecf17ca3afc12893650e2a06f401341e583ca2ad2013c027000507964b4803d03ca283c0fb89a283cb31341c780831d8a283c0418c4d0b9220a476983ef254603e42df91cd03ca0cf41e187370e6a38d433186cf063a00641bd943f01c213dc60c84e302a2182421284ad097907962e488291da606dc629831314f62f146db87370e6a185c33381e486272cb455f4127824e04640c682572632053a17fc90109de2b72178d0fd27210b163279148858708f439b80b705fd09d61c68e1684e74e8c1bf426f930e38f44ad426b8402276a0c1c95b0afe16040c18aa8840f17244148ed31b6e338c18987348307049454e417789de4ab20b0c16118a20bc40c285a1076100f601e8a588267042c083882b0332081c09f411b81c619f4a4c8b8480b31e147698216807b00f402c811b02ee060c1c989c314a20f541e3826b04de04cc1f6832f05a104ce13583d504de1e141c98483157604cc566426f912220a492194c9157d060e041896882ef060c005411b807a016401281771386060c1e3826b023613dc5c4826f0b9220a441787850fc608f476083ff016e05b418e815302ae041c085808f003643f4889939102d60f349a1426f95a615d45418abf24862234024417780b200f40bb80251385077e06889be82ef00f402c827309ee09bc0ef83ab0b9220a43c28ec104ea05dc71a8ce303ba32444a942759c6a338c0ee8c911505077e1d785c910521e14769823d016e067c13a819f0b760fd439b8663247a11f40ef825e84eb17244148785047a02dc76985bb02164974218426f85860eac2e48275105e1e143f18ec107fa0b14137896287570eac2bd857f15a90b0e37383af0b9209d441787850fc608f476083fd07fe05b41da831d1b4209bc5608ce30a420b0c53d43af8ae60ebc4b680770af225921d7c5730af6160403b8ac882d340bc0c7816921550eae4b5857512d90d9e20d936c84e700f413942c582ee0eca139d2b9058a172441787e304e50b161628ec102da25a416d838e858b1e1413ac7dd04e725a49788abc84df0eec4a1426789ea01da0cfc1d9205d05764f2857513c5050618f9374807b057402c803d072605044d64163833e27920a0c52303060f1c19783ed05a2224453b924314c5046e07183ed0cfa0cbc137405780ae201c2608e388097143409f403d82ba01640b1803d0096046c0b080df269e31440c581410b3a04fc98c827506ce053a01ec03d010624a201ec0e307da0cbc443848b07be0ab401e86830d1e1cec6db93970c56188c4488573076a3b4c13941dd81c60fb4197888709160f7c156803d0d060b1439d403d81c613dc33e84e1170a0cbc70c86470e1e1c6401e85e082c705740b1808304ce002c1f689870406223439c83af03ba09c4373882929922632133c00b131d058e02c815d0972038c1f6867d065e13dc44384e1247a0b940a9815707b20eac085823b02c605a404e90ef273a123c53c8266897301640ae83ed0cfa0cbc44382e507b20aac0ce44b78b2203420c1c58f0305057602c852902ba0e4e775928701b2033c25b415d82ba29020c1c4b9032e14c20aec52906be1f6c446829f063e1cec39c86850d0e1bb40ae8f091c6a201c1e385ed0d760e4c418857d1fe505763ed888d0e721f743c281f3045247e411e87cf004e05743608f09100e53842f681830ef2175a298c4b903a2023c10e452980b214a408d83ef189a2e84041895b01060d7c3f087d9129e1722294c0590a5214be4db852d8a1624a2294c5290106256c52489868a5313dc520831f06be142c292c7dd0f0a08f405b87e10fb247e40b685c90ae63c2440394e10d9e198c934898c82974df47e1413386fa490a072d2430dee2244a538785026608f202cc14b00b22ad42808523078e0394281c46f078e0be418e85028a470fb41e3823307ea0cf4604921d2446351a290c3ed05a2224441492430dd62ae2281c3ed148e268c92182d11121140647b82f9064a2a0212cce391c6a13b42ba82588297052c46f4281a4862234101425987fe3c2440382810fb5052e0a5850108dd03960c992871a5e039406a859d222609649e8821a8a030c8c1598fbd1c723c244038e350fb613b42ba8281911a17b4947873b0dde0a020a5c5011202140402c85031d2e064c0a583ef1a5e29dc123859d1c92148418f946311de07fca64452187fe38d43ed8575111a145e92189088a0750e41ff87db0fc222343ec851711663c2440391f90b921cec39c85ed0a36140a28bc8070cce3c242f683ff0fc21f643ee87850fb6223439d8739117e1a1c35d81af1ebd14062808fbd0fb6223419188070cc61cec71c868309d213bc56e86510661140602c83c70646140453b85170a420fbc1238eeb0b3a392429185250a4f1bdc9474525952e15d471a452386460d7c1458e350fb613b42ba888d24862bca290c3231f7a38e43ed87dd09da22343c292430e721bb460489d1253a2a4a28bc3c706463a5c7de87db0fc222343ec92430e7253243768c090a2e26d454b86af0b2a1b9c40d91771ed1145e7de87dd0f0a4a7474b83c7064638e427783928a030f1c2e181d102963ef43ed888d0e721bb4809830f864638e42778e351f7a1f6c44687390dda1f743c283930f123b041878aa88727276c0fec1fd1e11))))) (q (q (q (ReplayFast.packedGroup 6 0x13061d5910307be0d0496a831685e30fbc088811323220bc225cc3df07a2124a24dc3df07a24efa249c5f922050d169ab83450bc1123ea0e930a89174efc9e0448389421274394871b25c911d6088811304f60e02230c46304bd02f61fb8233055234941f680bd1e0503ce079811701823642113c22726fd0e0e1c188aa85271a34149445b87be480a22ac4050925114e4468422889713a427986b10b9a030c04f8e7b1052398c6b7845b0f0a1092220c91d12964b2c4a0443588a62272218c5cb04df20a4769826e884b25245358be91351108e92188d882cf30a49e083df02cd101622a88de87c312b40fc43d986520aa41f6930487ab00e426f43bf855e44e21d9c5051e69051e1fb8147239a44c49d381f88757176c2ec8704874b48e441340fd81fa22aa17ec2fd12790d2ea3e837e861f169c0d1841d0a79060e187807503ca0e941a586e71a9a0eac1e1850f03060fb493c816d07423b0449441838af215cc5ff83a103060ebc4ab891f0ca2099c11e925325ea25621d7c31f06be032c8f241839da222640c1889e875701d40f2830f074a0d2c6a685790ae63b44626932b114a25dc4918bff074219441338737047a494c260830086970d2c6a643a5861e00f44974365a6d2056a187c075007a314c2bd8365189a208441787e3061e06f44c843658af6020c4108829105e1e143f1830f1d8a0d940de899e86cb2fa44c8434b8aea2632180d32b12f10bf6995897c85cb01fc0418b2b12bd0b6e33085e0855719cc270407580ea29da0c1c35f00921f74a708ecf0f0a0c4c75f407f8106262a03ac07503ca00f453789f5030626b4101807f00ad060e1a5800b071a060ca5d88ec835f4a8c95085c91e3a056a0c1cbd908dd01d603a8a76826f279c2bf892c80eb01d49ab82ab03ca04dc0c1917f06f206bc0f98b7917fe0e8439a82db15520bf44db42db853e0d7c3ed826515ee0d944e94183826e01d40f282ab096200f418083a505b605b429791f9063e060a09bc2ab1a9a079203ac2e5239a16fc3b883ef055612c40f28d4d0ae60e948bf83c7071a064c12580b701ae028c1108075012650fc09b8422874b0e94554850b13190e961d281211a9a08ac2bf857d12b60d7c18f8e391e121f6c3f0880709e2145476787ff0cce202412880ab0f850e966a683770afe3b4448b43779da222aa172c77106ee11ba156c82700fe38d20d7c3ed08de19f444380e3065e0b942458fb709ee0ab40ea83a503f606ba155c03d146600f40f282ab0dce161c40d8169075e0b6c0b6877107560ec21d7c3ed08de19f444380e3065e3edc27b923d0896055a1d5c7dd0f0a3b044ce43a5823611ba187d44707fd0aae01e81e5075e0c3c27b83ab055645fc1e383a5146253844ce42ab89ee00f415581e5007a0ecc1af831f0a5a11d429243a587620fb433e888701c60cbc245811b178e3edc15681fb07490eae1d7830f09ee172441787e307620aae1f6888701c60cbc08d82ab02ae11840a9430f8082231c1ff87e10fb20eac1e3830f119d0ece498857f14090ebe01283ae86ef03841f78bed09ee19f4443832f0916046c17182ad1fb6162c328837703f61cb21d8c35f14050ebe8e685bf07de010446383ff0fb61f8444687d9075645fc1e3858f0326092c06b80e70146088403292e926a90eae2e48a310afe24ea180c3ed08de221c071832f09ee0aac0a9924f02ad0be6041893e85a3389c75f427188821f3a0f7c87f11123b3c3aa8ebf07a63b020f2c181156900a604a802883bb0cf45ca418183ca0f1c0c083ed05f209c41808bd9075e0cbc0ee81ef067a2e544e28ad5037a0b44448878d27bd0ade2a68ebe83df0fb41e389bd157e2b0416886e70a4222440f741dd8b1e2de41d58abf03ba2edc28282b715750ebe0f2818105f20c041e3832f07560fb416888910f1a1f7475f8bdd07f90eae5ec89a2860309c41f683010a060cf45ca89c504f223e2180c3ed03260c042878a5311f21b3c0da8734860311bc9958abc84e309c45ec8301138606f42ba8a4716f22942180c27117b2268c1f683c706fa53841fe83ff063a0b443c68be084e30f1c23782710aea532419e81bd10523b4c39a86cf1942268a17cc03d13d50ade613820284e311bc2ba90f1254106be2c792a508164d542718435080906060f28b89056e07941e38501030206bc5418ad526562afc19e8145138a0124767888d24723afc39c83cd0a9a09c47c24145867a0fbc0c99287028a126a0d7c121045606bc542857509fe4a8c71a92a119c62f146db8df300a6195437980ab10ba0c020d7c1e5078e07cc0d782f90ae615f456480950ca21354a5289c7009201545608fd9002d06be1158575299238d412d92a1104e20a40e181bf1da60efc39a87370f961b4415c8f1e8303163c0c08b79035e2a0c4e28055157d06be1d58a7b1366109c90694e107fa1cd45f28783035d0eae4d18055148d0be62e48ce3178a36dc41484270cda3b4c85186d10e690ade01e81e513f60be415b8b8914210ade01e81e503e60adc509857519c62f1412d866d0cce1bbc37986f70fde0f2215bc58f03022de44ca8a0b04520df4a7080490e720ff41ff838b056d0be646382f8856f1f3c15c82b71101000e41388291d9e1e1475f825100063b021c9c65109a9000e11e817d02e6000a1c7c0c704110e362c781808627) (q (ReplayFast.packedGroup 6 0x9437383f70136043c0ec81db03c2253414b8a7682cf16a423194af25c9026e37383f701360cf4206819f014244c476b85a7026a0fdc9c382af095a4aec188868b074e2e4c3398bd30d3e0d9a050c5bb083a068c050853d01df141c339409b8b761b9c1fb80ef0342473404d82f106fe4e1461c81f881df16ec37383f701de059c817823b061e04d20b3c5bb07ee30a480f816701da0f7c1e8913d27221d2c61c8ed927921392077c58707660ea204fc0ef013e15e40f6426f987214ac1bf425d882213d424c403b8b760d841b6803b1872147429e42538b7610740d18c2903f34ea429e41ed88ba2542077c0ef14d90786087833d033e3f4c1df801a83b716ec20e81a3090a126c050853d0a0e2c7a0ecc5870766076a0b3c1f9226214240c7834a828f1b9c1fb82330b86161c1008169010e44c41f08f60814310740d19381276900961a48183004a0cb40504137870638e2079c08301e504ae04194c9131224ac595895c81ef4dfc988813129622d2a012c3490306028408783f7004a095c5ac859d0632018407b4025804a020c1a481830016028405e8a7902561722098c0830b9604ae414878508810376041800b0692060c1fb84c10e5a15cc13785c88187020c00582e51259028601283490306020c1c180a1051210d2057c2a903f10286041889d013b0a2c4a040978106022e1c1843080f70fdc614825680733d1485f4025807200941a48183065a043c15d83f7014201ec04583c30e3a4c441ef83d103c245ec471408b865a022c04e93b728fe4d82045c4f7065a03740a9407b814200e427b834903060cb408783f70ca2024404581db00f60f0c98882270e52025c0dc86b91fb2126426c8152812f0d240c1871d0e521a3416282b10e260d1a03dc349030600e4050809103b6194401284f7065a043c15d83f7015e01ec04b872d1ae24c44380868b058a351a03dc349030600e4050809103b6194401284f7065a0aec36786e50dbe09ec68f8d710d723d2c331816d018601ec2ba857b238e24aa061c07b238e04da057c02509ee0cb408782bb07ee1c6c04b8473262102861a481830072043c27b8c1e812f0f7c1e8913d09161d2c61c846080f71d4c39940398692060c01c8147012e0c7403d83b514f2027e2e48edb105d01ee1a4818300720fbc9a68349030600e48e682bb05e2025c35686a10d661adc14a814714ee0fdc04f80a114f21724413888d084610140778d7d1d6e01ec3c78f2504ea251a050d3a70942128c7928c3908260c6c7a5913d23221b7c21c82b0813f473417893a7052a051c1f7871b0b320064a43809f093a118c9bb80a0813f0fdc1198c39082644f418d906b0cc24f1204bc03907de0d240c182bb012e193432387270d321c645da9102812f0d240c18039052a051c8e680af0e521c7438980970692060c0a38a77052a29e42e480c30261025e1fb809f283e025c74c84f304be0a4c03183150b4e0b148908d1e81870d240c18295239a16fc0a383ef0576059c06b80c30256044c23a83810cf2001418586b8825737740958d62818713cc26880c31af203ba0b3c3ef049635740c5913081df297c0978948815f0d240c18039052a03bc8e682bb05e2051c53b8a790b9202bc098c453104d03be1f7934c815f36fc77a857680730d240c182bb00720cf41e180ef0c9a1c3c34c86a50d621acc38c835b0972076433080af17a64e045c9859f24cd03be1a48183007203bc19e83c31fa6103422282bb07ee04c435b86ad2766059c24181ed1c9610920b3ca790b321152098c349030629e41558131013e025c14c871b091d04c653c85c910521e14129825d1b7e3f5c6b340398692060c15d83f70072191c39386990d661c6425c909480730d240c182bb00720c0c53b83f714f2059c2e4831d0d6e1a843568827111a108c1ea8425203e03b4270827318721ca42358d6f0262364a139c2730d9e3c22212c25704763f5c91e4273a03e392c076827287ab30a411d923d007e118a181c3f7013e4f3c9bd941f09e608ec09a859d0b520f520b3c349030600e453b8a790b92209c4468423057609740b387290aee390c7eb844b28d1059e1a48183007229dc53c85c9104e223421182bb02ce3f5c6b382ab89e61664225425d94f2172441487850692060c12e87292586112c061842f0849097653c85c910521e141a4818304ba16640618405084a112c226425d89e64b0c9d68d6680730d240c183f705d6170c1d48ed700721adc35986a10d5a0c0c12e84572761097626f84051ada39c473a8e731c663e5c5fe40398692060c1fb93570072193432386990562425201cc34903060fdc2e1823b1dae0ea49ab82bb04ba1ca421d8457013e00e427992a9055510ee26f8405297217346b78e6f10521aac3c28e7d084a110c9e18c39007e2da212ec3490306170c12e83f704760ea49ab843b013e123c2d98037007213cc2c586e51e964aa468f909488770d240c185c304ba0fdc11d83a90576137c20294b90b9a20a43c2842509c6110c61c84bb1e960dfc84a871b1e8a10ea221c4430ab235bc73d84671cb5138e34f92c90899137e2c592c286170fdc119811102260c2ca304295867a0fdc11983ef052a13567cf8bce83f30fdc9c2825682cf0fdc76b82570b864e141e8816683c300dca3941db821e0fdc9b981e103b607e41dfcebd077d) (ReplayFast.packedGroup 6 0x2292040c007007e0d2401282b308de4cac03dc89b126a246c0728258808b011449a4007800e020a01fc03f00f6027c28780c3010215e42b980250106028411583c3067a0d240c183f30a2248e41d2878310fe172c39b95610ca209dc376824f0e72491c0e08547037e22543ff84b50842249a050c93912622cac48d409f807e020c01280a1013e00fc041932b12f5027e04f934b1269028600582f9015e262a03dc349030600fc0058025010602042b98061014208c41f780bd07e60cf41e18f9f24722f3c413887f24f201ec24985cb0e6e116439684e91d5e0ad4ab040bd8016018403f80d3015f257ca59897e8143009401f8083001602040308349030602841f9833d078648e4061882702550286005806100fe034c496895f071e25fa040c349030600fc01280830b92209c414888d1da6027c950873903621bb41ad8427014100fe00380bd007e1b9c012834903063134040857301e603dc05783f3067a0f0c2069239104e172c27480ef083603d437e93e6815f03b42bc80ae81ef24fc2bc893681e71b9c279841100ee03bc496891b081a4cac4914081800e00941a48183007e313405e857326ae141404080f501e624ea07acd1f067a0f0c2068bd30ce60ac433040f3925225ec02a895a807f02f401f8a7881a715d417e40af925a257c02a897e80c324f42ba893e807f0d240c180bd0ae600fc0308007296d022e790851917ca1f6a030d1cd0b7e0fbc9ab865109e60924045843709321284209891100c2018c68f856d04f60d143838713227a198201fc0af0692060c05e8573007e001c06980f2807f4d5c1e1840d007e1c0c14386730e5a0f44326869905b503ce076857d01ea2572076c95712ee015449240d3817a15cc1a481830ca2034c00380bd0ae603cc48f895d29c21c5c07640f381e603d6495805512f903ce076831d07fe538449440ed89e619441a4818301da1ae4331873702b221fa076c6830e760df448e40af800e02ba05ec025017a001c258892f0b9220a476988271d9e0d240c18bc51d7e1bb40d8835b0e6e1cd421385ed12fe037611585c9104e3b3c6db8bc504a23afc32a86170dde153c4008df301561f4a05ec007004a24bc2e488291da6150439b8735084e02f2003c3490306001c2bd857f01ba31340768b2d14ee06ec57b40ed8afe15ec012834903060af407640dd800e16042bf857b0ae60d240c180f303ee2cb406e826b14ed03764ee89d501ba279a079c0250af615fc2c0834903060af40768a77040227c2076c573089e288c51a80dd8ca2034e1e1803f2215001e00385c9036e314c41480c19da61cdc39a80bd8bda2f146db80b58c2e1aec8504007816a0094749818b239a0fbc11885c9105e1f8c4148ed30692060c39a86cf1c6a096c5e292f11b6e0c741da86ed0d0627bc1f9833d00f63d9c1bd9395000d02d625885c910523b4c3c280251c6a2f1439b87351b6e185c32a86bb13223244103407f8106002c180807e815f009449d40a192f238f44aa409f927238f4498409b855e042425680d30169025e27a8e46811716fc6308bc280f70cf4066800506f500fe20686e50dbe2f3c01dc2b10ce6347c33040258692060c012803b01160cac05e800b04662ec41f682a90dce0fdc04b8111022601ec5cd82df007e301c1c0403f9f7e068c614803f0476169c3c5407b8226044403d8c07290d01ee1f682a9293e4c1403d409784662ec4057408b8692060c15d803a80f70fb415483f7046602bc088811322625184817800525d900ee1a481830076020c03d832d011501ee03d83c3004a00ec1a4818307ee025c0878c4d01ee04c427482af189a043c262407b80760d240c1807b063a0cb4041813680f7009401d808300160d240c186e700f6043ca4a8a7707063f842e5811701e6209c06084fb0d561ac434f888d1b2e36546c684471b32490c8fb8cb280f70d240c1807b11c6026c19e834903063f4c012819f007601ec62680830dce0fdc050801b055e11fc18883a70d321a7c7b485730b223ffc2e48151105202dc3c2823d124e027c48f40a1890a126c1888317074e028204fc4b32529026e01d802500f631341a481830dce0fdc07b83d10972037203dc097007700941a481830dce0fdc01d807b076a0f0c0978147013e20d404d409f8692060c1fb809f04ad02869ae8d1e813f0d240c1802507ee1b9c01d832d00f60f0c0978147076a438c04dc073063a027a03dc6e707ee026c03d833d081a3f4c050801b2262095c76b82af0d6e1ab40b386b304ee3cfc010407b8dce026c1fb812f028e44c403d409b8b7614240c7816904de14f203dc3f704ae0fdc373812f203e01ec61c826f227a05a400d806d004101ee80f83f7065a04bc2dd8c4d01da3b5c2d48bf280770d240c180250b761b9c1fb823301360f0c03d810f03b2094c01d902f04be089c2d385ab05261ca429c808106c6419c158871327cd00ee11983f70dce0f0c08781d904a613dc01d8c4d270a407c83a8b5701e903be2dd94bf298203bc26e407b81360f0c012834903061b9c1fb807b025e44c43948168825f16ec20e81a31e5a14f4614934280f70d240c183f704ae0d240c180250dce026c1e1807b028e29dc1fb9385055e438c0ed812f034245ac83a412f81da356c46c812f1139076e394809a80f716ec20e81a31e5a01ea04dc3490306))) (q (ReplayFast.packedGroup 6 0x4dc01e89a302d30c7c0b3c6d91e11057e01e813d975a532209bc13716ee3bf4087804f02be04f489787850fba2ef457c415f8aea532471a8829063a1e148a7814c826f2ddc77e810f009e04da0adcebd09ee053a0a3c00f1395051618f8141876e3b7209ec00f15d504de4f28575065a055427485c502630b74413412f801e2402095c57514ed045e0e78223245e023c1a1813c82270d0c09f40f58aea182a06cc3b707f5020618f89a080f713ac515400f810201ec1a4801f078e003c03a803d030202bc5c48575063e15e42b98a29251e3c243288254810301ec1a4800f00ea00f40c0801f01022e245024081a99201fe41787e3076101ee07a807b0692003c03a801f01b2044c5e8808100fd044e1a4800f00ea03642ba807b0302044c2878ed12656239a089ced111dd01ee03d80f58692003c0c0807501df0ebc05740e599c619b406e40af8b9220bc3f1835e80f70d24007801f078e01d406c85790aea2e242b981f3153e01ec4dc80af01c903661a4800f1a9a060203dc8ef04f226e2022c35f0f6a050201bc87f11123b3c3aa8ebf00433b3c189400f803e2e2401b801f00f60fbc0c98045078e03bc0108bd7071a036419680f50b9215cc007821e81eb209c414888d1da638f450f9243145d036650289ff140e53249a28826804300dc022801f00f603bc06c802114ee03d4a6488d114460c9429340f581de20bc3f18827111a3c8492188ca8043036401b8045003e01eca32802107fe03d43ee84cb119903d61d1828a81b300dc4f48045803e01ec0c983ef008a4a1c06780d9078e03d404490fd275503d6112821b0ae65212022c01f00f603bc1e3811314ee03d40c983ef2656045c8e6939107ae0f7c09585730aea24240da87350d9e011494c412b8b9238d4413831d27ed045e08b857515e6422c48441178b9238d419281ff0409044e00f807b01de044c010811711b100862c780ef078e45fc0c983ef239a16fc9c8824b07ae0f7c07381d528ba08840109310822f044c07a94b311b9044e03d80f5003e064c79087db1d9e3afc0d8836e81eb01ec00f80f514ee03bc05092a103862a5207ac01f00f603bc54a801f00f6064c8bf83c701de163c1f780f5239a16fc9c8824b07ae0f7c06b80e70146517411093610043018c01040f581ea03cc51f40f5904e20bc5f2840102b103ce5d388ec81df064c1f78231067a0fcc26a8a5281030f040a2407f8aea4cac54b400384f2000c2e4402784f2009a03dc08100f600dc501407b810226dc040807f05d60d2400f81f3013e15cc07980f501ca1bb41e380ed153e15e4556807b26ae2a5c213920d0b961cd439b84eb0d9e198c55280ef0e5903d60798349003e07cc175807f0102027c2b9837d07ca53842be8ebf07fa06c41da87390dda0e448c480ed152103ce1a4801f03e60bac03f8081013e23bc1be83e529c215d439c8ebf07fa24641c8807b11cd02be37680ec813f172495192a110521e14001815a810300dc040809f133902060408349003e07cc11585c9104e20a47678ed30e6a1cdc71a825b1d7e0ae43e786bd02be0e2419d83c8813f090c040c03701022674040807f006e28c459585730aea15f446189f113f2007c04a84f90ca24b448bf8437015e27ca040c08113c6020403f85750afa22fc04f89da81df193432384b91a3e0b6a04fc01f0ae626c432884f9012a12848bf807b086e02bc4d594b3134d020603f801f078e15cc04f8081065a0124767888d1d7e03bc02a94110e722d542a68afb1e822ee2077c049111a007c1e392e901db025487f81ef24fd0396127924706ca1ce2040c04900aa0204484409f8ae615d404f40d38e723afc5aa86ed091902be04d92c30035027ea7083e50692007c1e3822b03e6012475f83ff07fa09440d88053013e308410f409f8e6a1cdc36882b904e101fe03f809f015d030e2cd86570ce21f0c42340bd8bda037204fc09f0b9220bc3f18f20813f01fc04f80af84f226da050c5751551027e03f809f003e0f1c17580a114ee15d40458f2113aa02043ed40a185d6007c03d808b13a5027e13c807e81030cf4264407f806e280c01b80bf133901ee381837080e30c94520406d892e51b4500403f83862c42007c00f27220f5c19f800f03e24e44a2e806d20dd00de00f8037009e0f1c47181cd038e3bf41fb810f007e08940cb832d044d00fe00f8037009e0f1c4718efd07ee043c106832d270a0f4401f404f91c607340e38b590b523bf408783f7011e444c0278226807f4e1422d814c806f007c01f833d039e3c2c1e0935f1c924ad42d38111030e087c10d816b026a00dc385403f803e0fdc9588a77171200fc030c57514e900fe01f85c8808b09ec8bb83ab0e5900fe41787e3104e22342118f21248628ea012c4c713a1007e01f83490306007c1948031003e001c01f83ed0692060c1548025110e002c03d8c4d00e2198c0228ef70e6e21fc4448ecf111a1f6475f85c922ca1ce2022c00b05f20184022407b803e00fc1a48183004a0aa41f688870016001c03d8081000e007c01f834903060aa41f688870016009403d807f12fe248c10193e103790206995895080f7002c49c82f9126a0a0448d401f807e0d240c1801f004a00fc237800700f6313417e85752992209c76780451b96251a03dc03f069211bc00382b3004a01ec040892304f2) (q (ReplayFast.packedGroup 6 0x11401c802481370cd41db8398809f02b412b40398026007412383cd032a4a5c007859500be013c01c805b0b4e241c11d8099866a0edc59e4039a52e0654328859500be091c1e883cd0a820dac04c814b1ffa3f0c22488650d6e00e204cc24707a20f3476b82570b4e3fa4367926f063a4e14a1f405b8b2a06542de8fe90a6e1b8c6bd404f91fe0d5447d4045802604e4012c02500b6013c02284ed1545013e02780bf009e0094595801d1225013e012805b0396013a02dc09900b6009400e800f013602c618485ca81372a2c03e88e48133016c00e82191165016e02d8229004a007400780990b9620a441787850fc63b04015823c81334ab447f80c7255608f202dc28b009f007445f402580260094027805b013213a427782d31539026602d80250b9620a47698785104e08a402780130b7612c42ca823d01721cdc39a86c70bda13f4061405b936e013e012804f017e004c2ca84ef09d23c843ee8ed301a2276a027c28b0049011e27980d0804b0094022c01d11d900ae71c912307f9009600e8025117e004c2ca84e9003a003c015816b00ee241c0e792b5078a0da2015c4e900ee0bfa012c5cb10523b4c3c28e39042e22fa00ec025008e0074009802b0286011495a8129039e041c0c481990036023c02d821d076a15cc12d404595ea2a6459589d6804b00740238045004a004c2ca8067007a013c5958a94809f08a455d8a93053e0c7c02487cf23f20d4c7844025808e007400981430b2a019c01282dd10fd0116009801d0089011e009802b003a0264023803d028627941148335009e2a9c542820327f2502402b404f809e00f204cc04702d600f2015d2b30216041c0cc81d10b1202cc01540458b2a0114033cefd00cd013e11483b7027e0b3c9b28c17026e02dc56785cb021e013c23d4067878a045a023c385003a004c022c3f716b2238c0878067009e169c2ce81cd038e1654196814d0912004411340238fba2ef200ec00f0026011c2ca8099008a2be404d8123001e004c011803d008e02642ca80451556007411482ce803b058c00e88968137004c2ca80450132003c0118ad2808b00ac27a80448133003c0098047004600f409180990136035c0588a9481af165404a81ea81632bbc2bc80ae813712c419a86f7248622444498ed30f8e1cdc39a86d70da605144db82290e8e0a94338884710620a141db83968133004c0078023007a011c0b58abc808f16ec72492b50252073c2d4810707360624266801b0332023ca0040238b762d64471804f0136008c2d481cd038e444c1068ebd083a10f40234045a5624acc1eb813280571414078402396b2238c04d85a7039a071c08a401d8fc60362009c023003a00ac009804502562aa41908e38808b2a0c8458acc8057008c05885bf002600f400e802b14ee4acc95892b901f20f3457b8aa915a2092419a83b70642201c78480b7013208b475d86670cda1b4c022822f04c60a0a015c023002600f400e8aa915a20c847848e3502824a3c367857915ee1bb409d8b028047007401189168027007405880130056035c095c4ed160d035e00e80b100262ddc53b802d0b96209c414888d1da6490c39b8af30cde2a5a015c023003a02c40098b7714ee23bc48a8e3d10fe22340168516803b008c015801d02be29dc05892b325620f34848859f007a2db437682d90e710076015802316ee29dc2ba801d027a035a016ce49039e0f14016859d0322505412240d7801e10ac2e2882f0fc6003c7908a38803b13fc2ba812f003a49f428f887f02da22349218913120e12fc2cb805f878a503200ec575003a04ba015c023016216fc00980d725664ac4a0183cd0492039c02f806b03a200aa06bc0b1004629dc27f8575002600f406b816d0a3d035e009940f0b7e454c76180d7079a444c12b933b00be4a4c394821a805711a41fc4013a81e004c0e3828d2225004e1fb81350476061401585a7002500b672481cf05e5008e0588023155204ac033803d024600b40ad8afb15aa2c2c1db814882b704ac033803d149e051457b4023948202c40958067007a00b4011815b03022be20adc067005a2b4a011c12b00ce00f4091857509fe056c18f829f03022bc4011814883030c7ca0c415b8256019c0918acb06aa2af2095c0671c9204a41fa83c50b3a48bc1e783430619019e5ac88e3021e16742d481cd038e3ad40338417003502c60ad812b016202fc55440b1825602c448b415b93c604ae09580b127ea003c09780bf151904de1148827105220bc44687850fc61ce411e83fd07fe0e2c21f412b825600f405888bf292204dc71a83ff0aea1f6c4f289c3136e2cbc3db8351053e4a9a09bc8bf292250644e9412b96ee04ac4db80b10b9220bc3f18f211161045e1fa8116816306040ad80b1026e08a456892b501f22aa41af87db0fba1edc1e282fa8303056c0588137030200f409f83b715ed04fe95883d703a24acc38a825b02da15cc944813f0439060601e822903022bec55682cf15a9060657b816ba4863b1c5de415b826e278a058c13716ee013c471810f1dfa07340e389af001e056c57480b115f62c2c0b58aac8163003c0c085c90b9615cc274814f016e0bdc05893648303209c414888d0f0a490c11e8a97018e2bca0b5c3b7182d04de09b816b27ea00f209fc08f027d05ae09b803d02d626cc040816682d7) (ReplayFast.packedGroup 6 0x4c0564059803607cc007805f00b229cc23c8e3d10fe3b3c75f82510102297202cc0590093012471e40538456532427f8575104e166c6a692a31b6e2f1495084a5094e014c30b877c80b3016453840c3a7c21f6a02fc0130036003c02f8a33299227da056c07913e638f443f888d146601ee9218a2080f30f141f4405f90523b4c71e8735073a285a014c65b0d121ebc42d401b803601ec001805f005201e42e584ef1539006e4148ed3104e2234767805f003612c40018013015a1cd439b86cf0bda478c53b93df01b902b641787e328ca0ffa02fc0290026017c501800f036a02b205ac7dd01673b4c056ca8d011749f4554405f8052006c00981f3118a23bc00788e50962022c2e494c90b9615f493e887f241a2ffc767805e8117003c5d688e4805300a403d80ad064a201c3368f210fb63c244468ed10e721cec04580b4815b00a403d80ab9e421f6c7678ebf064a032c71a407b8036237a02cc22b299215d427f8827254635349508db70b36014c055865b0ede12a2014c01b0006004c014805900f613bc5188079144d01ee00d828b00510166192800f02ce2862014c013119d006e0018ba107a22f5c0c2940f01c22df42df801300aa006c07c81b304a2515c76784e90fb60ffc18e802902ae022493a811e803744e402c801b09d2022471c831d0299016689c83db029d000e4d6800300aa03e4128878d1d9e1f6c02c800f27fa2a3202cc0f904a23b3c3ed83ff00b21e32036c1c90311015600989f4808b22443c6882927be1722001c003008a004c02a806d04f211c4489406d919e01b411e8785105204b202ac8bf03960862022c0130006011402a8a0304f223b202ac0450006003c02a8279120200942748279018a241c25883c500f6245c2ca8077121a10a401c891880f709e4897817f0f060e8420f91f880ab011405f80130006233a022c9b7001e011402a83251da208544e54055800622fa024c66f10fe4f8467140398af2039200ed4571c720bd46de4003803a000c5378a4d08f22902015c4eb15b90076612832d000600ac00e803900922a8c18485cb09d62a72024c0ad16562bf4175857901662bc42148b088073003c546800f00722cac56d80550af22b5c2148ae68073003c2e4825b104e20a421383b50f0a50449658ad6803b000c00e802b8026003c022802b1406009403d8b2b144900962e58829105e1f8c012402b93fa2cac50b40258f0a08f47608229005500360d88b108007000c01c80250186035c2dd800f00920e846a6804f01b200345558bff0665013e2bc8a6880930794059804915a610a455e404983ca013c53e80ad26d6012439c8ecf056d013e02781e48187009401c800301ae276c007822b0186279421489c3136e272c16789d2818715e46a689c2804b004c01c80250006011411480d7018628cc2148a03141e0b3c51040c3804a289c027c5790dd6117c12d40398006030c01c80d709ee013c3c288290f063b3c75f87dd001e031c767825105d604840f980d9177a29dc2148081152903665758a8d00aa10a456c40c78b9222349ee4039865a00e400180c3003b007406389e5085208ac175800f139626dc4e98215177a0cd41db87dd0e8e0ae477b40c78af226a200ec00f0b92209c41787e3003a272a061c4f70026003c022804f0f0a1f7441480d7018628645198bbd08522882061c6eb13e1013e1968cd0805b0f140e98220804f2c442a682ca800704840f9802d135a000c04c8aa9225e05fc3c18785074247e4767802710523afc12894c9064e014c02787ba8133003c5464003935a000c0568099001b03141af831f07421f6c8fc823d1d9e22340bd817101763afc12887390a9a040400690b08133026405680c3149d031611582cf0165030e175812103e64dac02487391d9e3afc128854d010102ce5de80270fb502b61158e3504b6172441388290f0a3b0411e834d087d026609081f3225e05fc3c1878523f23b3c414831f1d7e02641284003935a003c061800316562b92001c1f3001e000c2be8575015a12bc2e581e5065a02cc063837304122b62059c4e9024207cc56d80b3012a1e0c21640c3935a003c57484b10242000c2be80c306be0c7c3ed8e3923f213c4767817302fa202c75f825100a603fc3a040c3801e000c2ba857d09ee12c409081f303ca0cb405685cb01661e0c11e80b702a2025452a40b39d9e009c02f40ad904e20a409b80c4800702bc001403f876e00fa04cd4c901032234029822b0e761ce430b80990f9e020413283390f01026615082a30ef9017e75f805f04a1020611582650f9e0cdc0e2401d87fa0ffc5de83b50039017e02984f11012013e3b5877b180500b6009802d133a4fd451840458026267201cc095093d00b60098025801e286200ec31d01022e444d340138026009453b85c303a2404c0f3802d003a00e427681cb017e2a8a01cc6ed294d00760168013004a007453b85c303a2404c376873911223b4c2368736805b004c0128a770b2a16ec11985c303a214142b4901301d21cc4255855c804b013c01c8025008a00b400981950b2a017c0b58a3a805b003c01e842b294e1bdc0168a86809f00940228039002606542ca805f001e013c14584ed00e20504578404f88560a2a01cc013004a091c1e7882b079a065494b801d001e00e4472859500be013c04c88e68073)))) (q (q (ReplayFast.packedGroup 6 0x8c00183290166019c27480c70042022c0188d2500564d5c8bf8d1f036606e47a084770f1a3afc0d8935528161c3c35c402b849a120406c86448043019c0018329016600ac01093f50852163c0ac8203160d00860108d7f0b91008609081f301660bac41487851d82209c7678ebf1da60c2439a80610a360082033c0b30b9620bc3f183fd076a20a43c28ec102da209c7678ebf03620bac0f98121043e15cc030c309013d013e02180230006013c03084e900ce0254071832f0cfa19441c981510d7201ac6ef854100ea139a033c0230086013c050800280c302cc00185cb104e20a44178ecf0f0a1f8c75f8ec107fa06c40b683b500b60282027c04f0a8201d4042404f8166000c03384e9065e031c02780950b2e02d4042806100e9021652c80b327ea29d2027c00300ce02cc027802b00ea06f42bc85751605019e05985cb061200740f2405b812a496a021c00300ce010c1bc84e68087016c0338023014a13a40018329018e0bac2a085950a2202cc04481f30242010c22380950ca202d42c18817103a20343df876110860c9c04286431aed016e0338541000601d427380c50046019c02180b3012a2d3c2a0807516f229641db8a628087010c02d4067804602942748067000616ec071867d09ce3dac2d78b9e805700ac5714043808629ba063c0b3076a513c94d9364814b165405985cb104e20a44178ecf0f0a1f8c75f8ec1020a0ff2033c003065e008c001806714b229dc1f686e723de4cac531406780b61654059804f012a2d3c1da80b514ee4f84033404f8612172406c804f1609016e0598e390b960c744138829105e3b3c3c287e31d7e3b041fe81b102da0ed4052805a8047000c1978022818b0cbc00140b18a8a015c1e59365009708a402582ef00cf1e0c43f93d480970d341a791c68047000c02580990166000c025816f0552019c04a800d004628c49fa8a19011f0fb4692935a804702cc001804b02de019c3288597011e008c0588203111a286439c83c70dda3da2058c00302de27ca011c0b3000605bc0628a2b1442296c011408f8ca2165c92940678166000c0b780cf0b9620a478083ed0612286202dc7851d8205b476980030b2a4ffc39a8f5b1f31012e02580030692016c4fa404b8006139c03380b30006012c04a800d0f0e035c50c80c7059a0ff2025c0b3016202cc001805b01ae023c184800300b6172c2e4857301b603c402592b281b70364582816b15dd036637584eb1611035e001805b01660c2405980030b961724274857302aa055c08380b701b6444ca33936480cf035c2cb806713e9035e05980d7016302c450c40d781660f1403392b5039e15cc2e488290f0a3b040b6821b011e044c16340b18162033e51584eb144d032e1a682ee818b13e41f982a90652025403680c502a20c44147927a818b043408480950b26066403681b308324adc29d84a303ae4af4384840a816b006c1e992a08167000c4d68f3b01be0cbc68d815709f2053407c84e917b20584a2b8a271432130c51840998cfa2e1404c80e3164502b627484b68157194426f40a98b7611f2051c3f32521028627b811a8133139c269408b81b60f62044c2b30005001e0f9800681070d240c14075869201d2040c1f3010501e6195826880b705bc01e405989d2172c41487851da60b0c36340558f0a3b4c11e8b250e6d00fe0bf801b9be21722006c65109ad000e006805900362a8c0798059013200fc53b800310523b4c045927f23c500fe02c800d00362a8c079800f00aa016400d8aa3013208ac0018827105220bc7678ed30fc63afc12883fd07fe06c41da808b032a165411087350e6e1b3c1a7835906ae199429d87d7185a30d405482ed0e7e37d46fb883b0af2190a006c00300b2003c0068079007e025404483eb00b62a5c05a8bbc80b70e1c51d403f80f200fc006800300b2006c02d8081153e1b640cd84291521020627584c3148501e60078059151900fe006800300b2006c0078a8b007e02540448aa50db2066c1f58a92807f003c00d80591516000c02d8a9b015a2a92006c00300aa016404c80790b2e0254006803f155a13e436c819b1e122a6418e840f02ad003604a819507ba08741da800c807f015402c8099007e01e404a8597018a0f1411181b101424a8203cc00300b2028c04c8081154213ac2e584c3105e2ab43f18079177a2a62040c00300b201540518099007e02ac0ca859500f202042bc8a908157003c05584eb0b9602cc41440c5827a2a5a055c13d153d028e007805500b2006c0018a8b154e00fc09e8a9300f22a92044c195194a032c8388419019e028a02cc0c516ba01541ff83fd00b20314007908b063a0ed41b5943f1c7a504443f405d897e172a02cc0c500b2000c02a858f1c7a19bc78680ab05aa21fc77b831d09d23b3c1da8ebf04a206c407c822302a6022402e40cb832a1624282824720e2087c10e83cf019e022410940c7876e27ba02dc1950a0a016c83840ada4fa15f43a940ab9c7a02b444485730fb2172202cc0590026006c53b80ab064a3c843ed87e1111a1f649218739174e28f43768a1f144a0f140fe405fa9922c1a02cc05914ee017c02480c5803629ba02fc01b002623343379465100d016602c805f0006065400d859514de02b671e866f10fe3bdc76783b505a10206950825b03623a7a02fc0030036) (q (ReplayFast.packedGroup 6 0x30647b5923d031a106c25580a903f6013200ec0e109ea025a00bc017141e00740418017004200dc01c846f004d00e603e80bf004500de44d93f31191008601080171339009e05f8a02803b008400b8089000611bc00e80270962008c4ce4027800611bc044802700fa008a013c39f1335008e1918fbd251e38d412c87dd0dde1bcc2a293f9257e1a140114021802e007401080270072012449d8065144e160401b40498106005c248893a8073020449c8fdf014900de00b8021004e01fc2e44027814224ea010c01d002e008405d832328a638e2010c00308de3b1401082e7299100861cf8a2c803b233c00bc01d002e00840138037007211bc53b800b13862a040928177158900e66298968806f3b44013c017004200740138a77001616ec45f81250e221e3441482510b9203f42c0890c804f314c4554021802e0074001846f0042009c0f2804500c63b4c5d38a3d0b92172c2b984e9006e0344562403784f22702013ced10041008e7698785047a1cd405c87368043000c2378017003a00840f288b52656011447893d70b2a0f140138e528043005c001846f03e600742888595004200dc45f8023121900de2798077117d008600e80170042000c237932b03e6144402480370e6a1b3c01c88ff16a62412024c8b707da031a010c01d002e000c23781f30a22008401c88be804311bc01088bc8073080c767888d27c23afc128873b0e72172467181af038203fc34386850dde20a433580c50bad005e00e8049002e01bc47b803914ee002c0328a81158a13bc13e4039812612c40328c5312ca00e44a9406f803a012400b846f00de3b14049c1e50102259c0318ba680df314c450401783ca16f400180bb032a11bc1f8824b01aa165400b932b00c62e9c2e58abb00da2c8401680931585018e4138829111a4f84769873b0e72338c39a86f30dde083a00bc00307e216542de819504960354237932b11e20f140368b21005a024c03188f3002e15e45ea4049803a01242378a771da2002c0018065115624342c08d4c80933b4403780030a82007402484b100ca22bc629800301ca227a024c003010222a4024889e80df0074762808106ee01bc6a693e10af21f6c8cc83fe80df0fc404f80d50b2a06542de865117fe494c39a8d4d09d21b3c9f085390fb614241fe8b2101260ed4110806f25a1007600e80cf01ae036413c89c481b3079406c846f00062cdc9fa892081b3079401f80c281af3b4406740b9817217b416b40cf803a033c0f288f927ea22d2067c917019e003c0018414819f033c237401d803a036406b8ad103ca2cdc4b440d7815e035a06cced10039035e0058a771da2079406b8acd09da06d439b87351b7a529c33586650da6185c41940d7827a079200ec01d015e020c204401d801629dc06b801d001629dc0408083115a04f445140d783ca04f447c401d801629dc995822b01ae24544848bff0e6e1cd400e83c51a9a1b3c27584b527c2243c3ed90ff07fe1bb424a87d5049d035e0058a77019f53242ba82ac818f077445c40c58f0a1d3c76040c383ca04f44e240bb81d6000a01fc575007d02de1de804301c236a412d87dd0ae6160476987350d9e07a458240b5877a0ff458881f504b61f840d886630ae61f6495282e90b9502ce79d8002815f3b1400140a19d8a020204bc097095a0282052c0031261002e0058041000502869cf85850822082c25e83751e6d019632884f300e610442c8820b093201940738e4708064f6204fc5bd2855023e1a482610f0e530c047409b89da2bc204cc32b1e0901ae0ba806a811f0d74760408b8af624a2042c65109ee038403984110b22391c12e80650806451a015c00d131900960128085005615ec2e488271d9e001c5e489ec8057010c042803d004a15ec2e488290f0a043c19684f719a20214021803d005602640a34085804a01d62bd8055857e1722019cba1079a2f5c0708126804b003400f8973004a00cc02a832d001a010c27b84b1009e01d401c80e527c21f6c43f83fd07fe1cdc39a8663069e133c4a486831a6d01d6021829b011d015609e800d009e263402184f7001a022c02a8bff1a9a03bc25b857912ad0156006895328920852019c02500660154184936b0b924f7ca02802680ab003448e4033827a1504021800d123624f418485c90ae6099c07b4025808613dc042802480570cb408784da804b003400f804309ee1504012832d021e2d64471815502a611cc2ce85a9036200cc05b80e3005601d413f810300aa22043ee82c107fd0096045808f008612c400681211252009404a835f015e1f6c3ee8579111a08fc27887390e7602ec40585450d0a1f4495f4095801a25a2047c00d12b5022e006801f09ce010a042c04317420f441e68bd702da03842a0800d01ea021489c8257029e2d5c01a9386810b04644c640758136248a035c17f1319019e006894c80c3007c4b9405b905220bc3f193fd1251013e006893a80870034040894c8057257c04d8954804715e43758309035d00866a680c3046d0036001804f0132000c02782a90652010c0108095001a023c001804f00420254011859701660ca45a783b50056172c02184e9072608d400691eb0472170432880ed03de18c4183873700b6198ca1a8be70d720b8c0bc84448057209c4148ecf0f0a3afc76081b102da016a010c04f0086) (ReplayFast.packedGroup 6 0x274277801914ee1c0c000893b0b86078c4c1846500e2059c4c6400189de13b400982eb036a06ac39a873724fa172400086d70da6160c40a8813109221b437c85d10ce20c9410a4019802a0014008809d09de13b409e8019131a01944c1401980260bac4ac83251e423c24403928f0fb61b5c36986670de622343f78b750e75004600983f3000a005409082a90536032419583830b96209c9fb8010802f0184002c015002e02bc0098003060a008c090800528a6529c37b89ee800b00640098003060a0aa41f889ed0462001200cc0230026000c182816b13de004600982a907e2048411883f30656514c6de8683013200649de828f052200441d683b9181900160c983c11baa00140664017815e0054115802300260224175932b002e36f4a5394570b96006c30b86ef01f6209c7678ebf037e153c2cd865b0d12214c19d82a70f9d005e00b80232656026a00dc02300260bac03185ca802f000c009832b00460aa41f993f7104e005c027401986560aa41f982c901320a44243867505c1005603388ab0462004c0018023060a005400c88c91d8a2ec446586f728a6529a00cc0130006008c00a82a907e20104995801b0176027c603801711f60cac1e386e7151e2e5400c90ff07ae0d0496a8ba48037008c99580130462000c00a801b1d8a2ec448280531211006e0228ed312061cdc39a857500a602f200ac01300060c14011816b002a005c46580130006008c1a4801507e2065415482eb008a3b4c10a87370e6a0c7433186cf04820b8200bc00307e2027c06a8595032a16f400982a907e601b4219802d06564d8200ac023027a2382009c0150102004c00b803d00360ef46d487dd0fc21e1476987d91e0e2d1c4e2825b0b9615cc2c084e903bd006e00a808103e6005c01a801b09ee00cc01a801b002a020400b8ba1079a00bc0f980130042009c63083e3033a02440554035802a005c01e8da90fc21f645a380810026144c01a8065158900d60098ad08037005c01e8015077a0204009801b04b6160403288f2805f005400b8075007900860108015802600544b48023800600342374015802625a40118015002e0094009803d005e00d401b83090b9628f427482d3158900de00989c2806b004c00b803d116a0c242e586eb09d20b4c479402f802600bc1ca81a8805f004c47b4023802a005c009803d018600fc5684015802600540598968802b004c00a8ad08037004c00b803d166e23e200ac15f002d004e00d80130102005c01e8015057e008c28985c90ae636a43ee87851da63c1c02389da802b006c0098081002e00f41198035005e15cc2bd8a770b8636a419187db111a1ce4376804d00ca021c7b08f09095a1b3c00a4035803604840098081002e00f4017857b0afe16042378b030ca20ef4279939703ea1a0c3318330805f004c010c01700aa00f200dc0130102005c01e801b004213dc0118da90fba1e147698f0700920152011c2bf168e4fcc4f140218036004c00b803d27e622fa00dc013010207cc00b8021003600840098081002e00f415f85c90b0201944864021802602040f98017007a101c0128ba117ae31841e682bf168e17242c08b0d1606067401a80aa8027008400b803d0026008c494832300fa02fc71a8e3923f2261c4ad857309de05b4035867d005e260a011c1210112000c23783231f7a1f743f08ed30fb22e9c51e94c9004638e44f189e1015a276a009c021002e00f4028804b00b617242b980131156009401b89290452263c4ad8505258e0b3c4bd4037802e00f41a484e68027008400b803d00a2012c1a4801309ce00da009c021002e00f40288013113200fc4564051802e00f4001800d08de014409e89170b2a22fc18486eb0b9613a403b890c80a30034001846f117e08a402885c90b964dac39c80b11225012e02188a91132080c02b822900960bbc38a835316c101461148827105220bc3c287e31d820ffc06583fc8043008400b803d00a202bc1918fbd0fba3b4c93e898d0e6a1cdc71c86cf0cc613a4277829d13050146010812100be0e0c028405f8242002c53b80b305ce013e5d3805e8043005c01e8021001a010c76284f7006e00ce0b28032806f26340b4895a8043005c01e8013027a245c05988aa802711bc00988aa8037059427b8032802f006c00b800d0106286401b8021003636a43ee8b73133900de00d8017001a020c50c80170086038401b8021003601540fa85810cc645bc51340378042006c00b800d01061242010c017009e006e00b80430042079404a8c53006e01bc0ba801b15a616040928ac480df00844e180170086008401b85bb012a0794070806f1b521cf405a406f802e008401b809518a602dc0f24037812a079459b8ad0804f079459b8ad48043005c01081f7001a020c021897327ea26342dd8025131e1c443ee82368043005c00680830086008427b8027006e2ffc6a68049896e00e62c089da806f005c00680830042009c6298043006e2bac00e8d4d0b022b7201bc0170086038400680830042009c27b80370a0a35346d481f50ae61f6c331923d184d00de6298043010a06b46a64027804e272c59b89e2804f314c02180e10b7e009c574857f1a99009e59b8b0d165a02d43818af6804300340418043125225cc07085bf17fe353439a873724fa15cc27b80250d9e198c4c6898f1daa))) (q (ReplayFast.packedGroup 5 0xcac002802307da4cac0228f01134d0016001800f0062004a001ca59000a000c003800b27e6010c2b982670b76004c19680110a0a1b1c448878d01a600340098d4b1275004601280168017002c9f980068017001c9fa802b0005001e0028003000e16042bf8573000200844ed804309ea2ccc0684007800e000e00280030016004400d801908de29dc00e85bb024a1c4441485cb09de02fc54e401da7ea4fcc4c64019a7ea15cc2bd8579131a00644c1401b8022000c9f988aa803301dc2dd841100b100460058003000a000400c801b08de29dc00e8039000224942778010803b15cc00984f3003a15fc010841127164aa437186dd00764f32010c00113c5006e000808a8017000c00285730102002c53b85790036009c03e89810ca202040104027800600142b9800b010222bc32880218706494a00dc08100022264493892509da069a001c0210036004c00182a9065619f49fc936b06121ce434185cb0dda2f8c27484511c32191c326871907ce4fa42f083cd05c60d1c5d2401b8042009c03e80230026000c154832b02d609e49fc936b06121ce434185cb0dda0e8c1fb8099062e2bc4147801a804f001401080230af2009c485830900b9009e0018013065600140108229004615cc175865127f2494c9b587390d0613a430b85450d72198c39b888110fe0f2c2cd80a70051008600280230af215cc010802d000601040008013004e276a016c003008200040ae402788220cac039865109e6023470c8ddf0931008600280230af2006400089a90ae600040d24017801a263a00ac0011339001e006801c800b005c0028007002900760008928802b00742e4882f0fc6000400a83fc803b00742e488290f0a3b0476993d727a61cd436783530b2a023c712401d8046000409885c8800f001c00bc3090b91001e0038005002e004c00182a900020fcc1e2832b0b922f146db88270dda1a0ca0880a3285a0c5c4c8801b822201e200cc0011161005e2e48829078a16549eb8e52800b17241848007000a008a00ac3bd04d9001e000825b077a2472002c001027a26ba000c0010102001c0028017002a00642bd858100360214570401b803a2b7200ac0050002001c00a80198002005c01285c904b620a41dd80c0802f001400080070102004c14d8019002e160400d806505fe0a2c544401b80ca23f200cc001000a001c00a801780020204009829b000a001c00b8e35064a28e200bc001000a001c46b40158afe2ba2002c01300020ef41758da9272e1f6c3ee888d1da61ce430b8ef704221cd2000c017000a000400982eb12f60edc28c401180260bac13e895a8003001400a83850022) (q (ReplayFast.packedGroup 2 0x1a48da81110cc6001c44282a907da047400482de800f000400180050026003c15d82a90656007c00683f704660fb48358d251a3e0c5c8da8663000e072c2e591e11051001e0018001003e003445840058006007c011800f00260fb41958005000e002c780889100f5002e00a80078006003c00f80130002) (ReplayFast.packedGroup 1 0x130002000c007801f07da0aa4006800504660fdc8358d2506560aec68f8f05062e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41703 : (runProg 6 (evenMask 217) (s41703,get4 s41703 0) p41703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h16 h20 h39 h56 h62 h80 h84 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u32 := (R (R (R (R (R Z5365 u20 20) u39 39) u84 84) u96 96) u103 103)
  have u48 := (R (R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103) u112 112)
  have u63 := (R (R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103) u127 127)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have good : Claims4 f s41703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z579,Z5213,Z579,Z579⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z6236 u16 16) u80 80),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3874,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z936,(R (R Z5423 u39 39) u103 103),Z936,Z936⟩,⟨Z1853,Z6386,Z1853,Z1853⟩,⟨(R Z2785 u126 126),(R (R Z7472 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z317,(R (R Z4830 u39 39) u103 103),Z317,Z317⟩,⟨Z1179,Z5755,Z1179,Z1179⟩,⟨(R u45 Z2089 45),Z6554,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 Z3034 124)⟩,⟨⟨Z481,Z5012,Z481,Z481⟩,⟨Z1358,Z6080,Z1358,Z1358⟩,⟨(R u48 Z2260 48),(R (R Z6886 u16 16) u80 80),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z615,(R (R Z5250 u39 39) u103 103),Z615,Z615⟩,⟨(R Z1760 u97 97),Z6276,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2591 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4737,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1050 29),Z5467,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1869,Z6422,Z1869,Z1869⟩,⟨(R u128 (R u120 Z2875 120) 128),Z7546,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z353,Z4907,Z353,Z353⟩,⟨Z1204,(R (R Z5972 u16 16) u80 80),Z1204,Z1204⟩,⟨Z2164,Z6592,Z2164,Z2164⟩,(R u124 Z3093 124)⟩,⟨⟨Z504,(R (R Z5073 u20 20) u84 84),Z504,Z504⟩,⟨Z1395,Z6118,Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z6950,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z714,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z714,Z714⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6314 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7426 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z262,Z4761,Z262,Z262⟩,⟨Z1108,Z5526,Z1108,Z1108⟩,⟨Z1940,Z6462,Z1940,Z1940⟩,(R u49 Z2908 49)⟩,⟨⟨Z386,(R (R Z4937 u20 20) u84 84),Z386,Z386⟩,⟨(R u93 Z1287 93),Z6008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6644,Z2189,Z2189⟩,Z3319⟩,⟨⟨Z530,Z5106,Z530,Z530⟩,⟨Z1442,Z6154,Z1442,Z1442⟩,⟨(R (R Z2381 u112 112) u126 126),(R (R Z7073 u16 16) u80 80),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,(R (R Z5354 u20 20) u84 84),Z883,Z883⟩,⟨Z1831,Z6350,Z1831,Z1831⟩,⟨Z2731,(R (R Z7453 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z288,(R (R Z4792 u20 20) u84 84),Z288,Z288⟩,⟨Z1143,Z5611,Z1143,Z1143⟩,⟨Z1973,Z6508,Z1973,Z1973⟩,Z2982⟩,⟨⟨Z429,Z4966,Z429,Z429⟩,⟨Z1335,Z6048,Z1335,Z1335⟩,⟨Z2232,(R (R Z6733 u16 16) u80 80),Z2232,Z2232⟩,Z3359⟩,⟨⟨Z556,(R (R Z5157 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1494 93),Z6194,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7188 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z593,Z5222,Z593,Z593⟩,⟨(R Z1734 u33 33),Z6244,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2558 113),Z7307,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z3878,Z172,Z172⟩,⟨(R (R Z959 u17 17) u20 20),Z5433,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1857,Z6394,Z1857,Z1857⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7484 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z329,Z4842,Z329,Z329⟩,⟨Z1186,(R (R Z5790 u39 39) u103 103),Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z6562,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z489,Z5022,Z489,Z489⟩,⟨Z1363,Z6088,Z1363,Z1363⟩,⟨Z2272,(R (R Z6932 u16 16) u80 80),Z2272,Z2272⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5270,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4742,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1070 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6432,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u120 Z2879 120),Z7614,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z359,(R (R Z4913 u39 39) u103 103),Z359,Z359⟩,⟨Z1230,Z5980,Z1230,Z1230⟩,⟨Z2176,Z6606,Z2176,Z2176⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z508,(R (R Z5078 u20 20) u84 84),Z508,Z508⟩,⟨Z1407,Z6128,Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6955,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R Z721 u80 80),(R (R Z5330 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1819,(R (R Z6322 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u120 Z2660 120),(R (R Z7430 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z268,Z4771,Z268,Z268⟩,⟨(R Z1117 u30 30),Z5545,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1956,Z6470,Z1956,Z1956⟩,(R u113 Z2928 113)⟩,⟨⟨Z395,(R (R Z4942 u20 20) u84 84),Z395,Z395⟩,⟨Z1307,Z6018,Z1307,Z1307⟩,⟨Z2197,Z6660,Z2197,Z2197⟩,Z3324⟩,⟨⟨Z541,Z5117,Z541,Z541⟩,⟨(R (R Z1460 u84 84) u96 96),Z6170,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1835,Z6358,Z1835,Z1835⟩,⟨Z2744,(R (R Z7457 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z292,Z4803,Z292,Z292⟩,⟨Z1147,(R (R Z5625 u39 39) u103 103),Z1147,Z1147⟩,⟨Z2030,Z6520,Z2030,Z2030⟩,Z2992⟩,⟨⟨(R u65 Z447 65),(R (R Z4971 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z6056,Z1344,Z1344⟩,⟨Z2237,(R (R Z6783 u16 16) u80 80),Z2237,Z2237⟩,Z3378⟩,⟨⟨Z560,(R (R Z5193 u20 20) u84 84),Z560,Z560⟩,⟨(R u93 Z1498 93),Z6202,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z600,Z5228,Z600,Z600⟩,⟨Z1749,Z6256,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z7313,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z180,Z3882,Z180,Z180⟩,⟨Z980,Z5444,Z980,Z980⟩,⟨Z1861,Z6404,Z1861,Z1861⟩,⟨(R u120 Z2867 120),Z7516,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z340,Z4862,Z340,Z340⟩,⟨Z1195,Z5954,Z1195,Z1195⟩,⟨Z2136,Z6574,Z2136,Z2136⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z496,(R (R Z5057 u20 20) u84 84),Z496,Z496⟩,⟨Z1370,Z6096,Z1370,Z1370⟩,⟨(R u124 Z2282 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5285 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1789 u33 33),(R (R Z6298 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2615 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4752 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5511,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7741,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z366,Z4922,Z366,Z366⟩,⟨(R (R Z1248 u84 84) u96 96),Z5990,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2180,Z6616,Z2180,Z2180⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z512,(R (R Z5082 u20 20) u84 84),Z512,Z512⟩,⟨Z1411,Z6136,Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z7009,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z5334 u20 20) u84 84),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1823,(R (R Z6330 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7436 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z276,Z4777,Z276,Z276⟩,⟨Z1128,(R (R Z5559 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1963,Z6480,Z1963,Z1963⟩,(R u62 Z2952 62)⟩,⟨⟨Z402,(R (R Z4946 u20 20) u84 84),Z402,Z402⟩,⟨Z1315,Z6030,Z1315,Z1315⟩,⟨Z2209,Z6680,Z2209,Z2209⟩,Z3328⟩,⟨⟨Z545,Z5129,Z545,Z545⟩,⟨(R u93 Z1486 93),Z6178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z7086,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3853,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z927,(R (R Z5383 u20 20) u84 84),Z927,Z927⟩,⟨Z1845,Z6366,Z1845,Z1845⟩,⟨(R Z2757 u56 56),(R (R Z7462 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z296,Z4814,Z296,Z296⟩,⟨Z1154,(R (R Z5672 u39 39) u103 103),Z1154,Z1154⟩,⟨(R (R Z2053 u39 39) u56 56),Z6536,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u63 Z3012 63)⟩,⟨⟨Z465,Z4982,Z465,Z465⟩,⟨Z1349,Z6064,Z1349,Z1349⟩,⟨Z2241,(R (R Z6787 u16 16) u80 80),Z2241,Z2241⟩,Z3395⟩,⟨⟨Z564,(R (R Z5198 u20 20) u84 84),Z564,Z564⟩,⟨(R u93 Z1534 93),Z6210,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),Z7204,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z611,(R (R Z5239 u39 39) u103 103),Z611,Z611⟩,⟨Z1753,Z6264,Z1753,Z1753⟩,⟨(R u49 Z2587 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z189,Z4733,Z189,Z189⟩,⟨(R (R Z985 u81 81) u84 84),Z5448,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1865,Z6414,Z1865,Z1865⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7525,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4877 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1199,Z5962,Z1199,Z1199⟩,⟨Z2151,Z6584,Z2151,Z2151⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z500,Z5063,Z500,Z500⟩,⟨(R Z1383 u31 31),(R (R Z6110 u16 16) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2290 u112 112),(R (R Z6942 u16 16) u80 80),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z671,(R (R Z5314 u20 20) u84 84),Z671,Z671⟩,⟨Z1801,(R (R Z6306 u16 16) u80 80),Z1801,Z1801⟩,⟨Z2628,(R (R Z7419 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z249,Z4756,Z249,Z249⟩,⟨Z1099,Z5522,Z1099,Z1099⟩,⟨Z1930,Z6454,Z1930,Z1930⟩,⟨(R u120 Z2889 120),Z7776,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z380,Z4928,Z380,Z380⟩,⟨(R u29 Z1261 29),Z5998,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2185,Z6632,Z2185,Z2185⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z519,Z5095,Z519,Z519⟩,⟨Z1416,Z6144,Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z7054,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z772 u80 80),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1827,(R (R Z6340 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2688 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z284,(R (R Z4787 u20 20) u84 84),Z284,Z284⟩,⟨Z1137,(R (R Z5590 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1969,Z6496,Z1969,Z1969⟩,(R u62 Z2965 62)⟩,⟨⟨Z406,Z4957,Z406,Z406⟩,⟨Z1323,Z6040,Z1323,Z1323⟩,⟨Z2224,Z6704,Z2224,Z2224⟩,Z3351⟩,⟨⟨Z550,Z5148,Z550,Z550⟩,⟨(R u93 Z1490 93),Z6186,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z7093,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩⟩,⟨⟨⟨Z148,Z3861,Z148,Z148⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5397 u20 20) u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1849,Z6378,Z1849,Z1849⟩,⟨(R u120 Z2772 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z300,Z4819,Z300,Z300⟩,⟨Z1167,(R (R Z5681 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u120 Z2075 120),Z6544,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R Z3023 u60 60)⟩,⟨⟨Z475,Z4993,Z475,Z475⟩,⟨Z1354,Z6072,Z1354,Z1354⟩,⟨(R u48 Z2247 48),Z6841,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3420⟩,⟨⟨Z569,(R (R Z5202 u20 20) u84 84),Z569,Z569⟩,⟨(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),Z6220,(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32)⟩,⟨(R u113 Z2550 113),Z7213,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z580,(R (R Z5214 u39 39) u103 103),Z580,Z580⟩,⟨Z1712,Z6238,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3875,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z953,Z5424,Z953,Z953⟩,⟨Z1854,Z6388,Z1854,Z1854⟩,⟨Z2787,(R (R Z7475 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z322 u39 39),Z4831,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1180,(R (R Z5761 u39 39) u103 103),Z1180,Z1180⟩,⟨(R Z2107 u33 33),Z6556,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u124 Z3035 124)⟩,⟨⟨Z483,(R (R Z5013 u39 39) u103 103),Z483,Z483⟩,⟨Z1359,Z6082,Z1359,Z1359⟩,⟨(R Z2266 u60 60),Z6887,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z616 u80 80),Z5251,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1761 u97 97),Z6278,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2602 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z4738,Z194,Z194⟩,⟨(R u29 Z1051 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1870,Z6424,Z1870,Z1870⟩,⟨(R u120 Z2876 120),Z7550,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z354,Z4909,Z354,Z354⟩,⟨(R u32 Z1209 32),Z5974,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2170,Z6596,Z2170,Z2170⟩,(R u124 Z3094 124)⟩,⟨⟨Z505,(R (R Z5074 u20 20) u84 84),Z505,Z505⟩,⟨Z1400,Z6120,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z6951,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z718 u80 80),(R (R Z5320 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1815 u97 97),(R (R Z6316 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7427 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z263,(R (R Z4768 u20 20) u84 84),Z263,Z263⟩,⟨Z1111,Z5542,Z1111,Z1111⟩,⟨Z1943,Z6464,Z1943,Z1943⟩,(R Z2916 u61 61)⟩,⟨⟨Z389,(R (R Z4938 u20 20) u84 84),Z389,Z389⟩,⟨(R u93 Z1292 93),Z6012,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2191,Z6648,Z2191,Z2191⟩,Z3320⟩,⟨⟨Z531,(R (R Z5107 u39 39) u103 103),Z531,Z531⟩,⟨(R u124 Z1443 124),Z6156,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2421 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z900,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z900,Z900⟩,⟨Z1832,Z6352,Z1832,Z1832⟩,⟨Z2734,(R (R Z7454 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z289,(R (R Z4793 u20 20) u84 84),Z289,Z289⟩,⟨Z1144,(R (R Z5617 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1974,Z6512,Z1974,Z1974⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z434 65),Z4967,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z6050,Z1336,Z1336⟩,⟨Z2233,Z6741,Z2233,Z2233⟩,Z3372⟩,⟨⟨Z557,(R (R Z5165 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1495 93),Z6196,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R (R Z7190 u16 16) u80 80),Z2522,Z2522⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z594,Z5223,Z594,Z594⟩,⟨(R Z1735 u33 33),Z6246,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2574,Z7309,Z2574,Z2574⟩⟩,⟨⟨Z174,Z3879,Z174,Z174⟩,⟨(R (R Z960 u17 17) u20 20),Z5434,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1858,Z6396,Z1858,Z1858⟩,⟨(R u120 Z2817 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z331,Z4859,Z331,Z331⟩,⟨Z1190,Z5796,Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6564,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3081 124)⟩,⟨⟨Z491,Z5023,Z491,Z491⟩,⟨Z1364,Z6090,Z1364,Z1364⟩,⟨(R u124 Z2276 124),(R (R Z6934 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5277 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6288,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4743 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7660,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z360,Z4914,Z360,Z360⟩,⟨(R u120 Z1231 120),Z5984,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2177,Z6608,Z2177,Z2177⟩,(R u124 Z3098 124)⟩,⟨⟨Z509,(R (R Z5079 u20 20) u84 84),Z509,Z509⟩,⟨Z1408,Z6130,Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6975,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z722,(R (R Z5331 u20 20) u84 84),Z722,Z722⟩,⟨Z1820,(R (R Z6324 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u124 Z2662 124),(R (R Z7431 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z269,Z4772,Z269,Z269⟩,⟨(R Z1119 u30 30),(R (R Z5551 u39 39) u103 103),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1957,Z6472,Z1957,Z1957⟩,(R u113 Z2933 113)⟩,⟨⟨Z398,(R (R Z4943 u20 20) u84 84),Z398,Z398⟩,⟨Z1309,Z6020,Z1309,Z1309⟩,⟨Z2198,Z6664,Z2198,Z2198⟩,Z3325⟩,⟨⟨Z542,(R (R Z5119 u39 39) u103 103),Z542,Z542⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),Z6172,(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,⟨(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),Z7082,(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5375 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1836,Z6360,Z1836,Z1836⟩,⟨(R u62 Z2751 62),(R (R Z7458 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z293,Z4804,Z293,Z293⟩,⟨Z1148,(R (R Z5626 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u48 Z2041 48),Z6524,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2997 u126 126)⟩,⟨⟨Z455,Z4972,Z455,Z455⟩,⟨Z1345,Z6058,Z1345,Z1345⟩,⟨Z2238,(R (R Z6784 u16 16) u80 80),Z2238,Z2238⟩,Z3382⟩,⟨⟨Z561,(R (R Z5194 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1499 93),Z6204,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z605,Z5229,Z605,Z605⟩,⟨Z1750,Z6258,Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z7314,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z3883,Z182,Z182⟩,⟨Z981,Z5445,Z981,Z981⟩,⟨Z1862,Z6408,Z1862,Z1862⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7520,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z343,(R (R Z4868 u39 39) u103 103),Z343,Z343⟩,⟨Z1196,Z5956,Z1196,Z1196⟩,⟨Z2138,Z6576,Z2138,Z2138⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z497,Z5058,Z497,Z497⟩,⟨Z1376,Z6102,Z1376,Z1376⟩,⟨Z2283,(R (R Z6939 u16 16) u80 80),Z2283,Z2283⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5286 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z6300 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4753,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5512,Z1095,Z1095⟩,⟨Z1925,Z6442,Z1925,Z1925⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7748,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨Z369,Z4923,Z369,Z369⟩,⟨Z1254,Z5992,Z1254,Z1254⟩,⟨Z2182,Z6620,Z2182,Z2182⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z513,Z5088,Z513,Z513⟩,⟨Z1412,Z6138,Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z7017,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z767,(R (R Z5340 u20 20) u84 84),Z767,Z767⟩,⟨Z1824,(R (R Z6332 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2681,(R (R Z7437 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z277,(R (R Z4784 u20 20) u84 84),Z277,Z277⟩,⟨Z1132,(R (R Z5560 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1966,Z6484,Z1966,Z1966⟩,(R u62 Z2953 62)⟩,⟨⟨(R Z403 u80 80),Z4952,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1317,Z6034,Z1317,Z1317⟩,⟨Z2217,Z6692,Z2217,Z2217⟩,Z3331⟩,⟨⟨Z546,(R (R Z5130 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1487 93),Z6180,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),Z7088,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3594⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z928,(R (R Z5384 u20 20) u84 84),Z928,Z928⟩,⟨Z1846,Z6368,Z1846,Z1846⟩,⟨(R u120 Z2763 120),(R (R Z7463 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z297,Z4816,Z297,Z297⟩,⟨Z1155,Z5673,Z1155,Z1155⟩,⟨(R u120 Z2068 120),Z6538,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u63 Z3016 63)⟩,⟨⟨Z466,(R (R Z4983 u39 39) u103 103),Z466,Z466⟩,⟨Z1350,Z6066,Z1350,Z1350⟩,⟨Z2242,(R (R Z6791 u16 16) u80 80),Z2242,Z2242⟩,Z3408⟩,⟨⟨Z565,(R (R Z5199 u20 20) u84 84),Z565,Z565⟩,⟨(R u93 Z1590 93),Z6212,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z7205,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3730,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z612 u80 80),Z5240,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1755,Z6268,Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4734,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z986 u81 81) u84 84),Z5464,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1866,Z6416,Z1866,Z1866⟩,⟨(R u120 Z2872 120),Z7529,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4904,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1200,Z5964,Z1200,Z1200⟩,⟨Z2152,Z6586,Z2152,Z2152⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z501,Z5064,Z501,Z501⟩,⟨Z1388,(R (R Z6112 u16 16) u80 80),Z1388,Z1388⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R Z6944 u16 16) u80 80),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z5315 u20 20) u84 84),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1811,(R (R Z6308 u16 16) u80 80),Z1811,Z1811⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7421 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z255,Z4758,Z255,Z255⟩,⟨Z1102,Z5523,Z1102,Z1102⟩,⟨Z1934,Z6456,Z1934,Z1934⟩,⟨(R u49 Z2895 49),Z7797,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z382,(R (R Z4929 u39 39) u103 103),Z382,Z382⟩,⟨(R Z1278 u17 17),Z6000,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2186,Z6636,Z2186,Z2186⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z522,Z5096,Z522,Z522⟩,⟨(R u32 Z1419 32),Z6146,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 Z2360 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z773 u80 80),(R (R Z5345 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1828,(R (R Z6341 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2693 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z285,(R (R Z4789 u20 20) u84 84),Z285,Z285⟩,⟨Z1139,Z5608,Z1139,Z1139⟩,⟨Z1970,Z6498,Z1970,Z1970⟩,(R Z2970 u60 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z4958 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z6042 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2225,(R (R Z6716 u16 16) u80 80),Z2225,Z2225⟩,Z3352⟩,⟨⟨Z551,(R (R Z5149 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1491 93),Z6188,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z7111,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨(R (R Z932 u81 81) u84 84),Z5419,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1850,Z6380,Z1850,Z1850⟩,⟨(R u120 Z2773 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z302,Z4826,Z302,Z302⟩,⟨(R Z1169 u31 31),Z5687,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6546,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u124 Z3028 124)⟩,⟨⟨Z476,(R (R Z4994 u39 39) u103 103),Z476,Z476⟩,⟨Z1355,Z6074,Z1355,Z1355⟩,⟨(R u48 Z2249 48),Z6849,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3422⟩,⟨⟨Z573,Z5208,Z573,Z573⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z6224,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z581,Z5215,Z581,Z581⟩,⟨Z1723,Z6240,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3876,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z954,Z5425,Z954,Z954⟩,⟨Z1855,Z6390,Z1855,Z1855⟩,⟨(R u63 Z2802 63),(R (R Z7477 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z323 u39 39),Z4840,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1181,(R (R Z5762 u39 39) u103 103),Z1181,Z1181⟩,⟨(R u109 Z2110 109),Z6558,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨Z1360,Z6084,Z1360,Z1360⟩,⟨Z2270,Z6894,Z2270,Z2270⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z617 u80 80),Z5268,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1762 u97 97),Z6280,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2603 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),Z5474,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1879 45),Z6426,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7555,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z356,Z4911,Z356,Z356⟩,⟨(R u32 Z1215 32),Z5976,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2171,Z6602,Z2171,Z2171⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z506,(R (R Z5075 u20 20) u84 84),Z506,Z506⟩,⟨Z1403,Z6122,Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z6952,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z719 u80 80),(R (R Z5327 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6318 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7428 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z264,Z4769,Z264,Z264⟩,⟨Z1114,(R (R Z5543 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1951,Z6466,Z1951,Z1951⟩,(R u113 Z2921 113)⟩,⟨⟨Z391,(R (R Z4939 u20 20) u84 84),Z391,Z391⟩,⟨(R u93 Z1293 93),Z6014,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2192,Z6656,Z2192,Z2192⟩,Z3321⟩,⟨⟨Z536,Z5108,Z536,Z536⟩,⟨(R u124 Z1449 124),Z6162,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5357 u20 20) u84 84),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1833,Z6354,Z1833,Z1833⟩,⟨(R u62 Z2742 62),(R (R Z7455 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z290,Z4800,Z290,Z290⟩,⟨Z1145,Z5618,Z1145,Z1145⟩,⟨Z1975,Z6516,Z1975,Z1975⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z440 65),Z4969,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z6052,Z1341,Z1341⟩,⟨Z2235,(R (R Z6764 u16 16) u80 80),Z2235,Z2235⟩,Z3373⟩,⟨⟨Z558,(R (R Z5166 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1496 93),Z6198,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3691,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z595,Z5226,Z595,Z595⟩,⟨(R Z1736 u33 33),Z6248,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2575,Z7310,Z2575,Z2575⟩⟩,⟨⟨Z176,Z3880,Z176,Z176⟩,⟨(R Z962 u17 17),(R (R Z5435 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1859,Z6401,Z1859,Z1859⟩,⟨(R u120 Z2820 120),Z7512,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z332,(R (R Z4860 u39 39) u103 103),Z332,Z332⟩,⟨Z1191,(R (R Z5817 u39 39) u103 103),Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6570,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3082 124)⟩,⟨⟨Z492,(R (R Z5029 u39 39) u103 103),Z492,Z492⟩,⟨Z1368,Z6092,Z1368,Z1368⟩,⟨Z2277,(R (R Z6935 u16 16) u80 80),Z2277,Z2277⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5278,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6294 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4744,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5488,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6436,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7705,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z363,Z4915,Z363,Z363⟩,⟨(R u120 Z1237 120),Z5986,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2178,Z6612,Z2178,Z2178⟩,(R u124 Z3102 124)⟩,⟨⟨Z510,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z510,Z510⟩,⟨Z1409,Z6132,Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6982,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z724,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z724,Z724⟩,⟨Z1821,(R (R Z6326 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7432 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z270,Z4775,Z270,Z270⟩,⟨Z1122,Z5552,Z1122,Z1122⟩,⟨Z1961,Z6476,Z1961,Z1961⟩,Z2942⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1310,Z6022,Z1310,Z1310⟩,⟨Z2199,Z6668,Z2199,Z2199⟩,Z3326⟩,⟨⟨Z543,Z5120,Z543,Z543⟩,⟨(R u93 Z1484 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64),Z7084,(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z908 u17 17),(R (R Z5376 u20 20) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1837,Z6362,Z1837,Z1837⟩,⟨(R u62 Z2752 62),(R (R Z7459 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z294,(R (R Z4805 u39 39) u103 103),Z294,Z294⟩,⟨Z1151,Z5663,Z1151,Z1151⟩,⟨(R u48 Z2045 48),Z6528,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2999⟩,⟨⟨Z459,Z4973,Z459,Z459⟩,⟨Z1347,Z6060,Z1347,Z1347⟩,⟨Z2239,(R (R Z6785 u16 16) u80 80),Z2239,Z2239⟩,Z3385⟩,⟨⟨Z562,(R (R Z5195 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1531 93),Z6206,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z606,Z5237,Z606,Z606⟩,⟨Z1751,Z6260,Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z7318,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z185,Z3885,Z185,Z185⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5446 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1863,Z6410,Z1863,Z1863⟩,⟨(R u120 Z2869 120),Z7522,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z347,Z4869,Z347,Z347⟩,⟨Z1197,Z5958,Z1197,Z1197⟩,⟨Z2139,Z6578,Z2139,Z2139⟩,(R u124 Z3086 124)⟩,⟨⟨Z498,Z5059,Z498,Z498⟩,⟨Z1380,Z6106,Z1380,Z1380⟩,⟨(R u124 Z2284 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5292,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1799,(R (R Z6302 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4754,Z244,Z244⟩,⟨Z1096,(R (R Z5513 u39 39) u103 103),Z1096,Z1096⟩,⟨Z1927,Z6444,Z1927,Z1927⟩,⟨(R u120 Z2885 120),Z7749,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z372,Z4925,Z372,Z372⟩,⟨(R u29 Z1255 29),Z5994,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,Z6624,Z2183,Z2183⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z515,Z5090,Z515,Z515⟩,⟨Z1413,Z6140,Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z7039,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z768,(R (R Z5342 u20 20) u84 84),Z768,Z768⟩,⟨Z1825,(R (R Z6334 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,(R (R Z4785 u20 20) u84 84),Z281,Z281⟩,⟨Z1133,Z5566,Z1133,Z1133⟩,⟨Z1967,Z6488,Z1967,Z1967⟩,(R u62 Z2963 62)⟩,⟨⟨(R Z404 u80 80),Z4954,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,Z6036,Z1321,Z1321⟩,⟨Z2220,Z6694,Z2220,Z2220⟩,Z3337⟩,⟨⟨Z547,Z5131,Z547,Z547⟩,⟨(R u93 Z1488 93),Z6182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2499 49),Z7089,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3855,Z141,Z141⟩,⟨Z929,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z929,Z929⟩,⟨Z1847,Z6374,Z1847,Z1847⟩,⟨(R u120 Z2764 120),(R (R Z7464 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z298,Z4817,Z298,Z298⟩,⟨Z1158,Z5674,Z1158,Z1158⟩,⟨Z2069,Z6540,Z2069,Z2069⟩,(R u63 Z3017 63)⟩,⟨⟨Z471,Z4984,Z471,Z471⟩,⟨Z1352,Z6068,Z1352,Z1352⟩,⟨(R u48 Z2243 48),Z6822,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3413⟩,⟨⟨Z567,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z567,Z567⟩,⟨(R u93 Z1591 93),Z6216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z7208,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨(R Z613 u80 80),Z5248,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1756,Z6270,Z1756,Z1756⟩,⟨(R u49 Z2589 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4735 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z988 u81 81),(R (R Z5465 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1867,Z6418,Z1867,Z1867⟩,⟨(R u120 Z2873 120),Z7532,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4905 u20 20) u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1201,Z5968,Z1201,Z1201⟩,⟨Z2156,Z6588,Z2156,Z2156⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z502,(R (R Z5065 u39 39) u103 103),Z502,Z502⟩,⟨Z1391,Z6114,Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6946,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R Z5317 u20 20) u84 84),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6310 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7424 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z256,Z4759,Z256,Z256⟩,⟨Z1105,(R (R Z5524 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1936,Z6458,Z1936,Z1936⟩,⟨(R u49 Z2902 49),Z7798,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z383,Z4930,Z383,Z383⟩,⟨(R u93 Z1281 93),Z6004,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z6638,Z2187,Z2187⟩,Z3317⟩,⟨⟨Z524,Z5103,Z524,Z524⟩,⟨(R u32 Z1425 32),Z6148,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2362 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z774 u80 80),(R (R Z5346 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1829,(R (R Z6342 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R (R Z4790 u20 20) u84 84),Z286,Z286⟩,⟨Z1140,(R (R Z5609 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1971,Z6500,Z1971,Z1971⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z414 1),Z4959,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1328 u30 30),(R (R Z6044 u16 16) u80 80),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2229,Z6724,Z2229,Z2229⟩,Z3353⟩,⟨⟨Z554,Z5150,Z554,Z554⟩,⟨(R u93 Z1492 93),Z6190,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z7145,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z933 u81 81) u84 84),Z5421,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1851,Z6382,Z1851,Z1851⟩,⟨(R u120 Z2776 120),(R (R Z7469 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z308,Z4828,Z308,Z308⟩,⟨(R Z1172 u31 31),(R (R Z5753 u39 39) u103 103),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,(R u124 Z3029 124)⟩,⟨⟨Z477,Z4995,Z477,Z477⟩,⟨Z1356,Z6076,Z1356,Z1356⟩,⟨(R u48 Z2253 48),Z6856,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3424⟩,⟨⟨Z574,Z5209,Z574,Z574⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z6228,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z585,Z5216,Z585,Z585⟩,⟨(R Z1733 u33 33),Z6242,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2557 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3877,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z957 u17 17) u20 20),Z5431,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1856,Z6392,Z1856,Z1856⟩,⟨(R u63 Z2805 63),(R (R Z7481 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z328,(R (R Z4841 u39 39) u103 103),Z328,Z328⟩,⟨Z1184,(R (R Z5789 u39 39) u103 103),Z1184,Z1184⟩,⟨(R u109 Z2115 109),Z6560,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z488,(R (R Z5021 u39 39) u103 103),Z488,Z488⟩,⟨Z1362,Z6086,Z1362,Z1362⟩,⟨(R u124 Z2271 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z618,(R (R Z5269 u39 39) u103 103),Z618,Z618⟩,⟨(R Z1763 u97 97),Z6282,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4741,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1065 u17 17),Z5475,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u45 Z1880 45),Z6428,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2878 120),Z7605,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z357,Z4912,Z357,Z357⟩,⟨(R (R Z1224 u20 20) u56 56),Z5978,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2173,Z6604,Z2173,Z2173⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z507,(R (R Z5076 u20 20) u84 84),Z507,Z507⟩,⟨Z1406,Z6124,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6953,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨(R Z720 u80 80),(R (R Z5328 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1818,(R (R Z6320 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7429 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z267,Z4770,Z267,Z267⟩,⟨(R Z1116 u30 30),Z5544,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1954,Z6468,Z1954,Z1954⟩,(R u113 Z2927 113)⟩,⟨⟨Z392,(R (R Z4940 u20 20) u84 84),Z392,Z392⟩,⟨(R u93 Z1299 93),Z6016,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2193,Z6658,Z2193,Z2193⟩,Z3323⟩,⟨⟨Z539,Z5109,Z539,Z539⟩,⟨(R u124 Z1455 124),Z6164,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),(R (R Z7078 u16 16) u80 80),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5373 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1834,Z6356,Z1834,Z1834⟩,⟨(R u62 Z2743 62),(R (R Z7456 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z291,Z4801,Z291,Z291⟩,⟨Z1146,Z5619,Z1146,Z1146⟩,⟨Z1976,Z6518,Z1976,Z1976⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z446 65),Z4970,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z6054,Z1342,Z1342⟩,⟨Z2236,(R (R Z6781 u16 16) u80 80),Z2236,Z2236⟩,Z3375⟩,⟨⟨Z559,Z5172,Z559,Z559⟩,⟨(R u93 Z1497 93),Z6200,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z599,(R (R Z5227 u39 39) u103 103),Z599,Z599⟩,⟨(R Z1737 u33 33),Z6254,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2576 49),Z7311,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,⟨Z979,Z5436,Z979,Z979⟩,⟨Z1860,Z6402,Z1860,Z1860⟩,⟨(R (R Z2839 u103 103) u127 127),Z7515,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z334,Z4861,Z334,Z334⟩,⟨Z1193,Z5902,Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z6572,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z495,(R (R Z5030 u39 39) u103 103),Z495,Z495⟩,⟨Z1369,Z6094,Z1369,Z1369⟩,⟨(R u124 Z2278 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z5279,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6296 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4745,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z5509,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6438,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2882 120),Z7734,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z365,(R (R Z4921 u20 20) u84 84),Z365,Z365⟩,⟨(R u120 Z1243 120),Z5988,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2179,Z6614,Z2179,Z2179⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z511,(R (R Z5081 u20 20) u84 84),Z511,Z511⟩,⟨Z1410,Z6134,Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6994,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z5333 u20 20) u84 84),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1822,(R (R Z6328 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u120 Z2666 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z275,(R (R Z4776 u39 39) u103 103),Z275,Z275⟩,⟨Z1127,Z5553,Z1127,Z1127⟩,⟨Z1962,Z6478,Z1962,Z1962⟩,Z2946⟩,⟨⟨(R Z401 u80 80),(R (R Z4945 u20 20) u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1311,Z6024,Z1311,Z1311⟩,⟨Z2205,Z6676,Z2205,Z2205⟩,Z3327⟩,⟨⟨Z544,Z5121,Z544,Z544⟩,⟨(R u93 Z1485 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z7085,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3852,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z926,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z926,Z926⟩,⟨Z1838,Z6364,Z1838,Z1838⟩,⟨(R u62 Z2754 62),(R (R Z7461 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z295,Z4806,Z295,Z295⟩,⟨Z1152,(R (R Z5664 u39 39) u103 103),Z1152,Z1152⟩,⟨(R u48 Z2048 48),Z6534,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u63 Z3011 63)⟩,⟨⟨Z460,Z4981,Z460,Z460⟩,⟨Z1348,Z6062,Z1348,Z1348⟩,⟨Z2240,(R (R Z6786 u16 16) u80 80),Z2240,Z2240⟩,Z3390⟩,⟨⟨Z563,(R (R Z5196 u20 20) u84 84),Z563,Z563⟩,⟨(R u93 Z1532 93),Z6208,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z607,Z5238,Z607,Z607⟩,⟨Z1752,Z6262,Z1752,Z1752⟩,⟨(R u49 Z2586 49),Z7370,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3886,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z984 u81 81) u84 84),Z5447,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1864,Z6412,Z1864,Z1864⟩,⟨(R u120 Z2870 120),Z7524,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4876 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1198,Z5960,Z1198,Z1198⟩,⟨Z2150,Z6580,Z2150,Z2150⟩,(R u124 Z3088 124)⟩,⟨⟨Z499,Z5060,Z499,Z499⟩,⟨(R Z1382 u31 31),Z6108,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u124 Z2288 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5313 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1800,(R (R Z6304 u16 16) u80 80),Z1800,Z1800⟩,⟨Z2626,(R (R Z7418 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z247,Z4755,Z247,Z247⟩,⟨Z1098,Z5514,Z1098,Z1098⟩,⟨Z1928,Z6452,Z1928,Z1928⟩,⟨(R u128 (R u120 Z2886 120) 128),Z7769,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R Z374 u16 16),Z4927,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1260 29),Z5996,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2184,Z6630,Z2184,Z2184⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z518,(R (R Z5094 u39 39) u103 103),Z518,Z518⟩,⟨(R u32 Z1414 32),Z6142,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2326 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3822,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z771 u80 80),(R (R Z5343 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1826,(R (R Z6336 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2687 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z282,(R (R Z4786 u20 20) u84 84),Z282,Z282⟩,⟨Z1134,Z5589,Z1134,Z1134⟩,⟨Z1968,Z6494,Z1968,Z1968⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z405 u80 80),Z4956,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,Z6038,Z1322,Z1322⟩,⟨Z2223,Z6696,Z2223,Z2223⟩,Z3339⟩,⟨⟨Z548,Z5132,Z548,Z548⟩,⟨(R u93 Z1489 93),Z6184,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7092,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3596⟩⟩,⟨⟨⟨Z146,Z3857,Z146,Z146⟩,⟨(R (R Z930 u81 81) u84 84),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1848,Z6376,Z1848,Z1848⟩,⟨Z2770,(R (R Z7465 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z299,(R (R Z4818 u39 39) u103 103),Z299,Z299⟩,⟨Z1160,(R (R Z5680 u39 39) u103 103),Z1160,Z1160⟩,⟨(R u120 Z2072 120),Z6542,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u63 Z3018 63)⟩,⟨⟨Z472,Z4992,Z472,Z472⟩,⟨Z1353,Z6070,Z1353,Z1353⟩,⟨Z2246,Z6823,Z2246,Z2246⟩,Z3417⟩,⟨⟨Z568,(R (R Z5201 u20 20) u84 84),Z568,Z568⟩,⟨(R u93 Z1593 93),Z6218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z7209,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z614 u80 80),Z5249,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1759 u97 97),Z6272,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2590 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4736,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1044 29),Z5466,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,Z6420,Z1868,Z1868⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7533,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R Z352 u103 103),Z4906,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u32 Z1203 32),(R (R Z5970 u16 16) u80 80),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2159 u46 46),Z6590,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3092 124)⟩,⟨⟨Z503,Z5066,Z503,Z503⟩,⟨Z1394,Z6116,Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z6949,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z696 u30 30) u46 46),(R (R Z5318 u20 20) u84 84),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6312 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7425 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z261,(R (R Z4760 u39 39) u103 103),Z261,Z261⟩,⟨Z1107,Z5525,Z1107,Z1107⟩,⟨Z1937,Z6460,Z1937,Z1937⟩,(R u49 Z2907 49)⟩,⟨⟨Z385,Z4931,Z385,Z385⟩,⟨(R u93 Z1286 93),Z6006,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,Z6640,Z2188,Z2188⟩,Z3318⟩,⟨⟨Z525,Z5105,Z525,Z525⟩,⟨(R (R Z1437 u20 20) u60 60),Z6152,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2364 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z776,(R (R Z5353 u20 20) u84 84),Z776,Z776⟩,⟨Z1830,(R (R Z6344 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z287,(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103),Z287,Z287⟩,⟨Z1142,Z5610,Z1142,Z1142⟩,⟨Z1972,Z6504,Z1972,Z1972⟩,(R u124 Z2976 124)⟩,⟨⟨(R u1 Z420 1),Z4960,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1330 u30 30),Z6046,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2230,Z6729,Z2230,Z2230⟩,Z3357⟩,⟨⟨Z555,Z5151,Z555,Z555⟩,⟨(R u93 Z1493 93),Z6192,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z7174,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨(R Z934 u81 81),Z5422,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1852,Z6384,Z1852,Z1852⟩,⟨Z2779,(R (R Z7470 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z314,Z4829,Z314,Z314⟩,⟨Z1175,Z5754,Z1175,Z1175⟩,⟨(R u45 Z2084 45),Z6552,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z478,Z4996,Z478,Z478⟩,⟨Z1357,Z6078,Z1357,Z1357⟩,⟨(R u48 Z2255 48),Z6863,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427⟩,⟨⟨Z575,Z5210,Z575,Z575⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z6234 u16 16) u80 80),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41703 ok41703)
